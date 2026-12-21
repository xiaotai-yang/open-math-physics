import JointAreaLaws.Code.Pass

/-! One pass with small state, one input item at a time, and a variable-length output word for each item. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I J A B : Type} [Format A] [Format B]
    {r n : I → ℕ} {L : I → List A}

def Items (r : I → ℕ) (L : I → List A) :=
  ∃ q : ℕ,∀ i,∀ x ∈ L i,(bits x).length ≤ (r i+2)^q

theorem Items.size (h : Items r L) {x : I → A} (hx : ∀ i,x i ∈ L i) : Size r x :=
  let ⟨q,hq⟩ := h;⟨q,fun i => hq i _ (hx i)⟩

theorem Items.reindex (h : Items r L) (f : J → I) :
    Items (fun j => r (f j)) (fun j => L (f j)) :=
  let ⟨q,hq⟩ := h;⟨q,fun _ => hq _⟩

theorem Items.of_mem (h : Items r L) {T : I → List A}
    (ht : ∀ i,∀ x ∈ T i,x ∈ L i) : Items r T :=
  let ⟨q,hq⟩ := h;⟨q,fun i x g => hq i x (ht i x g)⟩

theorem Items.room (h : Items r L) (hl : Linear r n fun i => (L i).length) :
    Room r n fun i => bits (L i) := by
  obtain ⟨q,hq⟩ := h
  have hb : Small r (fun i => (r i+2)^q) := ⟨q,fun _ => le_rfl⟩
  exact ((hl.times (hb.add_right 1)).add_right 1).mono fun i => length_le _ (hq i)

theorem Size.items (h : Size r L) : Items r L :=
  let ⟨q,hq⟩ := h;⟨q,fun i _ g => (item_length g).trans (hq i)⟩

theorem Sized.atStep {S : I → ℕ → B} (h : Sized r n S) (f : J → I) {k : J → ℕ}
    (hk : ∀ j,k j ≤ n (f j)) : Size (fun j => r (f j)) (fun j => S (f j) (k j)) :=
  Size.reindex h (fun j => (⟨(f j,k j),hk j⟩ : Time n))

theorem swap_bit {x : I → B} (hx : Size r x) (b : I → Bool) (T : I → Word) :
    Executes r (fun i => bits (x i) ++ b i :: T i) (fun i => b i :: (bits (x i) ++ T i)) := by
  have h := (Executes.swap (scanner x) (scanner b) hx (Size.bool r b)).suffix T
  simp only [bit_bool,List.append_assoc,List.singleton_append] at h
  exact h

/-- Raw unread payload after the list's leading bit has already been inspected. -/
def tailWord (L : List A) (k : ℕ) := (bits (L.drop k)).tail

theorem peek_word (L : List A) (k : ℕ) :
    token k L.length :: tailWord L k = bits (L.drop k) := by
  by_cases hk : k < L.length
  · rw [token,decide_eq_true hk,tailWord,List.drop_eq_getElem_cons hk,bit_cons,List.cons_append]
    rfl
  simp [token,hk,tailWord,List.drop_eq_nil_of_le (le_of_not_gt hk)]

theorem payload (L : List A) (k : ℕ) (hk : k < L.length) :
    tailWord L k = bits (L[k]) ++ token (k+1) L.length :: tailWord L (k+1) := by
  rw [peek_word,tailWord,List.drop_eq_getElem_cons hk,bit_cons]
  rfl

theorem Streams.scan (hl : Linear r n fun i => (L i).length) (hi : Items r L)
    (S : I → ℕ → B) (U : I → ℕ → Word)
    (hs : Sized r (fun i => (L i).length) S)
    (body : ∀ (J : Type) (D : Context J) (f : J → I) (k : ∀ j,Fin (L (f j)).length),
      Small D.r (fun j => r (f j)) → Calc D (fun j => S (f j) (k j).val) →
      Calc D (fun j => (L (f j)).get (k j)) →
      Calc D (fun j => (U (f j) (k j).val,S (f j) ((k j).val+1)))) :
    Streams r n (fun i => bits (S i 0) ++ bits (L i)) (fun i => bits (S i (L i).length))
      (fun i => (List.range (L i).length).flatMap (U i)) := by
  let m i := (L i).length
  let W i k := bits (S i k) ++ tailWord (L i) k
  have h : Streams r n (fun i => token 0 (m i) :: W i 0) (fun i => W i (m i))
      (fun i => (List.range (m i)).flatMap (U i)) := by
    apply Streams.loop (S := W) (U := U) hl
    let J := Tick m
    let g (j : J) := j.1
    let k (j : J) := j.2.val
    let b (j : J) := token (k j+1) (m (g j))
    let t (j : J) := tailWord (L (g j)) (k j+1)
    have hn (j : J) : k j < (L (g j)).length := j.2.isLt
    have hi' := hs.atStep g (k := k) fun j => (hn j).le
    have hj : Size (fun j => r (g j)) (fun j => (L (g j)).get j.2) :=
      (hi.reindex g).size fun _ => List.get_mem _ _
    have hc := hi'.prod hj
    let D := Context.encoded _ _ hc
    have he := body J D g Sigma.snd (Small.bound _) (Calc.input hc).fst (Calc.input hc).snd
    have hu := (Writes.of_exec (U := fun j => U (g j) (k j))
      (Y := fun j => bits (S (g j) (k j+1))) he hc).suffix (fun j => b j :: t j)
    have hv := swap_bit (hs.atStep g (k := fun j => k j+1) hn) b t
    have eq : (fun j : J => bits (S (g j) (k j),(L (g j)).get j.2) ++ b j :: t j) =
        (fun j => W j.1 j.2.val) := by
      funext j
      rw [bit_pair,List.append_assoc]
      unfold W
      rw [payload _ _ j.2.isLt]
      rfl
    erw [eq] at hu
    exact hu.after hv
  have h₀ := swap_bit (hs.atStep id (k := fun _ => 0) fun _ => Nat.zero_le _)
    (fun i => token 0 (L i).length) (fun i => tailWord (L i) 0)
  simp only [peek_word,List.drop_zero,id] at h₀
  have hh := h.before h₀
  have eq : (fun i => W i (m i)) = (fun i => bits (S i (L i).length)) := by
    funext i;simp [W,m,tailWord]
  rw [eq] at hh
  exact hh


end JointAreaLaws.Code
