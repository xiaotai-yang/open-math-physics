import JointAreaLaws.Code.Lists

/-! Polynomial recursion on a bounded chain of arguments. The descent stores a list of earlier arguments and the return pass computes the results. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I A B : Type} [Format A] [Format B] {C : Context I}
    {n : I → ℕ} {S : I → ℕ → A}

def trail (S : I → ℕ → A) (i : I) : ℕ → List A
  | 0 => []
  | k+1 => S i k :: trail S i k

omit [Format A] in
theorem trail_length (S : I → ℕ → A) (i : I) (k) : (trail S i k).length = k := by
  induction k <;> simp_all [trail]

theorem Sized.le {r : I → ℕ} (h : Sized r n S) :
    ∃ q : ℕ,∀ i k,k ≤ n i → (bits (S i k)).length ≤ (r i+2)^q := by
  obtain ⟨q,hq⟩ := h
  exact ⟨q,fun i k hk => hq ⟨(i,k),hk⟩⟩

theorem Sized.trail {r : I → ℕ} (h : Sized r n S) (hn : Small r n) :
    Sized r n (Code.trail S) := by
  obtain ⟨q,hq⟩ := h.le
  let b i := (r i+2)^q
  have hb : Small r b := ⟨q,fun _ => le_rfl⟩
  apply Sized.of_bound ((hn.mul (hb.add_right 1)).add_right 1)
  intro i k hk
  have he : ∀ x ∈ Code.trail S i k,(bits x).length ≤ b i := by
    induction k with
    | zero => simp [Code.trail]
    | succ k ih =>
      intro x hx;rw [Code.trail,List.mem_cons] at hx
      rcases hx with rfl|hx
      · exact hq _ _ (by omega)
      exact ih (by omega) _ hx
  have ht := length_le _ he
  rw [trail_length] at ht
  exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _)

theorem Sized.reverse {r : I → ℕ} (h : Sized r n S) :
    Sized r n (fun i k => S i (n i-k)) := by
  obtain ⟨q,hq⟩ := h.le
  exact Sized.of_bound (a := fun i => (r i+2)^q) ⟨q,fun _ => le_rfl⟩
    fun _ _ _ => hq _ _ (Nat.sub_le _ _)

omit [Format A] in
theorem ahead_trail (S : I → ℕ → A) (i : I) (k : ℕ) :
    ahead (trail S i (n i-k)) = token k (n i) := by
  apply Bool.eq_iff_iff.mpr
  simp [ahead,token,← List.length_eq_zero_iff,trail_length]
  omega

theorem Calc.recursive (hn : Small C.r n) (S : I → ℕ → A) (V : I → ℕ → B)
    (h0 : Calc C (fun i => S i 0)) (hs : Sized C.r n S) (hv : Sized C.r n V)
    (test : ∀ (J : Type) (D : Context J) (f : J → I) (k : J → ℕ),Extension C D f →
      (∀ j,k j ≤ n (f j)) → Calc D (fun j => S (f j) (k j)) →
      Calc D (fun j => token (k j) (n (f j))))
    (step : ∀ (J : Type) (D : Context J) (f : J → I) (k : J → ℕ),Extension C D f →
      (∀ j,k j < n (f j)) → Calc D (fun j => S (f j) (k j)) →
      Calc D (fun j => S (f j) (k j+1)))
    (base : Calc C (fun i => S i (n i)) → Calc C (fun i => V i (n i)))
    (back : ∀ (J : Type) (D : Context J) (f : J → I) (k : J → ℕ),Extension C D f →
      (∀ j,k j < n (f j)) → Calc D (fun j => S (f j) (k j)) →
      Calc D (fun j => V (f j) (k j+1)) → Calc D (fun j => V (f j) (k j))) :
    Calc C (fun i => V i 0) := by
  have ht := hs.trail hn
  have hl := Calc.while hn (fun i k => (S i k,trail S i k))
    (h0.pair (const C [])) (hs.pair ht)
    (fun J D f k he hk h => test J D f k he hk h.fst)
    (fun J D f k he hk h => (step J D f k he hk h.fst).pair (h.fst.cons h.snd))
  let R i k := (trail S i (n i-k),V i (n i-k))
  have hh : Calc C (fun i => R i (n i)) := by
    apply Calc.while hn R (hl.snd.pair (base hl.fst)) (ht.reverse.pair hv.reverse)
    · intro J D f k he hk h
      exact h.fst.full.congr fun j => ahead_trail S _ _
    intro J D f k he hk h
    let u j := n (f j) - (k j+1)
    have hu (j) : u j < n (f j) := by unfold u;have := hk j;omega
    have hv' : Calc D (fun j => (S (f j) (u j)::trail S (f j) (u j),V (f j) (u j+1))) := by
      apply h.congr
      intro j
      have ht' : n (f j)-k j = u j+1 := by unfold u;have := hk j;omega
      simp only [R,ht',trail]
    have ha := hv'.fst.uncons
    exact ha.snd.pair (back J D f u he hu ha.fst hv'.snd)
  simpa only [R,Nat.sub_self] using hh.snd


end JointAreaLaws.Code
