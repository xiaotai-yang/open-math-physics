import JointAreaLaws.Code.Supply

/-! Scanning an array of arbitrary length with one output item per input item. A binary counter is optional. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I J A B E : Type} [Format A] [Format B] [Format E] {C : Context I} {D : Context J}
    {T : Tape I} {r n : I → ℕ} {X : ∀ i,Fin (n i) → A} {f : J → I}

def cellOut {A : Type} {n : ℕ} (F : Fin n → A) (k : ℕ) :=
  if h : k < n then [F ⟨k,h⟩] else []

omit [Format A] in
theorem cell_range {n : ℕ} (F : Fin n → A) :
    (List.range n).flatMap (cellOut F) = List.ofFn F := by
  have he : (List.range n).map (cellOut F) = (List.ofFn F).map (fun x => [x]) := by
    apply List.ext_getElem
    · simp
    intro i hi hg
    have ht : i < n := by simpa using hi
    simp [cellOut,ht]
  rw [List.flatMap_def,he,← List.flatMap_def]
  induction List.ofFn F <;> simp_all

theorem Items.ofFn (h : Size (fun j : Tick n => r j.1) (fun j => X j.1 j.2)) :
    Items r (fun i => List.ofFn (X i)) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩;intro i a ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
  exact hk ⟨i,j⟩

theorem Supply.traverse (h : Supply C T)
    (X : ∀ i,Fin (n i) → A) (Y : ∀ i,Fin (n i) → E) (S : I → ℕ → B)
    (hl : Reads T fun i => List.ofFn (X i)) (hi : Items C.r fun i => List.ofFn (X i))
    (h₀ : Reads T (fun i => S i 0)) (hs : Sized C.r n S)
    (body : ∀ (J : Type) (D : Context J) (f : J → I) (k : ∀ j,Fin (n (f j))),
      Extension C D f → Calc D (fun j => S (f j) (k j).val) → Calc D (fun j => X (f j) (k j)) →
      Calc D (fun j => (Y (f j) (k j),S (f j) ((k j).val+1)))) :
    Reads T (fun i => (List.ofFn (Y i),S i (n i))) := by
  rw [h.size] at hi hs
  have hv : Sized T.r (fun i => (List.ofFn (X i)).length) S := by simpa
  apply (h.scan hl hi S (fun i => cellOut (Y i)) h₀ hv ?_).congr
    fun i => by simp only [List.length_ofFn,cell_range]
  intro J D f k he hu hx
  let l (j : J) : Fin (n (f j)) := ⟨(k j).val,by simpa using (k j).isLt⟩
  have ha := body J D f l he hu (hx.congr (fun _ => List.getElem_ofFn _))
  exact ((ha.fst.cons (Calc.const D [])).pair ha.snd).congr fun j => by
    simp only [cellOut,dif_pos (show (k j).val < n (f j) from (l j).isLt)];rfl

theorem Supply.indexed (h : Supply C T)
    (X : ∀ i,Fin (n i) → A) (Y : ∀ i,Fin (n i) → E) (S : I → ℕ → B)
    (hl : Reads T fun i => List.ofFn (X i)) (hi : Items C.r fun i => List.ofFn (X i))
    (hn : Size C.r n)
    (h₀ : Reads T (fun i => S i 0)) (hs : Sized C.r n S)
    (body : ∀ (J : Type) (D : Context J) (f : J → I) (k : ∀ j,Fin (n (f j))),
      Extension C D f → Calc D (fun j => (k j).val) → Calc D (fun j => S (f j) (k j).val) →
      Calc D (fun j => X (f j) (k j)) → Calc D (fun j => (Y (f j) (k j),S (f j) ((k j).val+1)))) :
    Reads T (fun i => (List.ofFn (Y i),S i (n i))) := by
  have hb : Sized C.r n (fun _ k => k) := Sized.bounded hn fun _ _ hk => hk
  have he := h.traverse X Y (fun i k => (k,S i k)) hl hi
    ((Reads.const T 0).pair h₀) (hb.pair hs)
    fun J D f k hr hu hx =>
      let a := body J D f k hr hu.fst hu.snd hx
      a.fst.pair (hu.fst.succ.pair a.snd)
  exact he.fst.pair he.snd.snd


end JointAreaLaws.Code
