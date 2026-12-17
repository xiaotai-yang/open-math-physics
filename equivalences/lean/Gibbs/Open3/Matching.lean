import Gibbs.Open3.Connected

/-!
# Comparing two gases which differ near a set of sites

This estimate is independent of the volume of the tube. In the application,
X is the path itself, and the two gases agree if none of the selected
sheets or defect representatives reaches X.
-/
noncomputable section
open Finset Real Gibbs.Dilute Gibbs.Polymer
open scoped Classical
namespace Gibbs.Open3.Gas
variable {α : Type} [DecidableEq α] {d R L : ℕ} {loc : α → Site d}
  {S : Finset α} {P : Finset (Finset α)} {X : Region d} {g : Parameters d R L}
  {v w : Finset α → ℂ}

def Valid (loc : α → Site d) (g : Parameters d R L) (S : Finset α)
    (w : Finset α → ℂ) : Prop :=
  Splits loc R L S w ∧ Bound S g.activity w ∧ w ∅ = 1

def AgreesAway (loc : α → Site d) (R L : ℕ) (S : Finset α) (v w : Finset α → ℂ)
    (X : Region d) : Prop :=
  ∀ U ⊆ S, Avoids loc R L U X → v U = w U

lemma AgreesAway.term_eq (h : AgreesAway loc R L S v w X)
    (i : P ∈ clusters loc R L S) (n : ¬Reaches (hits loc L X) P) :
    term loc R v P = term loc R w P := by
  apply coeff_congr
  intro T j
  have k := j.trans (mem_chunks.mp i).1
  by_cases t : Packed (grid loc R) T
  · rw [gas_of _ t,gas_of _ t]
    apply h _ (flat_sub k)
    rw [Avoids,t.parts_flat k]
    exact fun u => n (u.mono j)
  rw [gas_off _ t,gas_off _ t]

def pressure (loc : α → Site d) (R : ℕ) (S : Finset α) (w : Finset α → ℂ) :=
  logZ (gas (grid loc R) w) (chunks (grid loc R) S)

lemma Valid.safe (a : Valid loc g S w) (h : Sparse loc S) :
    Safe (link loc L) (chunks (grid loc R) S) (weight g.c.q) (weight g.c.s) size
      (gas (grid loc R) w) :=
  g.safe h a.1 a.2.1 a.2.2

lemma Valid.exp (a : Valid loc g S w) (h : Sparse loc S) :
    Complex.exp (pressure loc R S w) = Z w S := by
  rw [pressure,(a.safe h).exp,Z_gas]

lemma Valid.terms (a : Valid loc g S w) (h : Sparse loc S) :
    pressure loc R S w = ∑ P ∈ clusters loc R L S, term loc R w P :=
  (a.safe h).sum

lemma real_gas (G : Graph α) (v : ∀ T ⊆ S, (w T).im = 0) :
    ∀ P ⊆ chunks G S, (gas G w P).im = 0 := by
  intro P i
  by_cases b : Packed G P
  · rw [gas_of _ b]
    exact v _ (flat_sub i)
  rw [gas_off _ b,Complex.zero_im]

lemma Valid.real (a : Valid loc g S w) (h : Sparse loc S)
    (v : ∀ T ⊆ S, (w T).im = 0) : (pressure loc R S w).im = 0 :=
  (a.safe h).real_log (real_gas _ v)

lemma Valid.positive (a : Valid loc g S w) (h : Sparse loc S)
    (v : ∀ T ⊆ S, (w T).im = 0) : 0 < (Z w S).re := by
  rw [← Z_gas (grid loc R)]
  exact (a.safe h).positive (real_gas _ v)

lemma Valid.bound (a : Valid loc g S w) (h : Sparse loc S)
    (i : P ∈ clusters loc R L S) :
    ‖term loc R w P‖ ≤ g.majorant P :=
  g.coeff_bound h a.1 a.2.1 a.2.2 (mem_chunks.mp i).1

theorem compare (a : Valid loc g S v) (b : Valid loc g S w)
    (h : Sparse loc S) (u : AgreesAway loc R L S v w X) :
    ‖pressure loc R S v - pressure loc R S w‖ ≤ 2 * (g.η * X.card) := by
  let A := clusters loc R L S
  let B := A.filter (Reaches (hits loc L X))
  let f := fun P => term loc R v P - term loc R w P
  have e : ∑ P ∈ B, f P = ∑ P ∈ A, f P := by
    apply sum_subset (filter_subset _ _)
    intro P i j
    exact sub_eq_zero.mpr (u.term_eq i (fun k => j (mem_filter.mpr ⟨i,k⟩)))
  rw [a.terms h,b.terms h,← sum_sub_distrib,← e]
  apply (norm_sum_le ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (g.incident h X) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun P j => ?_
  have i := (mem_filter.mp j).1
  apply (norm_sub_le ..).trans
  rw [two_mul]
  have t := le_mul_of_one_le_right (g.majorant_nonneg P)
    (one_le_exp (mul_nonneg g.decay (Nat.cast_nonneg (count P))))
  exact add_le_add ((a.bound h i).trans t) ((b.bound h i).trans t)

end Gibbs.Open3.Gas
