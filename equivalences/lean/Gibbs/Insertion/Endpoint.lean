import Gibbs.Insertion.Interior

/-! # A real derivative bound at the edge of the strip -/
noncomputable section
open Real Finset
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
variable {f : ℂ → ℂ} {ρ β l₀ τ : ℝ}

def derivative (M β K L u : ℝ) := (K/2)*exp (height M β u*L)*(β*M*L/(1+M*u))

lemma front_deriv (b : 0 < M) (i : 0 ≤ u) (K β L : ℝ) :
    HasDerivAt (fun t => (K/2)*exp (height M β t*L)) (derivative M β K L u) u := by
  have y : HasDerivAt (fun x => 1+M*x) M u := by
    simpa using (((hasDerivAt_id' u).const_mul M).const_add 1)
  have z := (((y.log (by positivity)).const_mul β).const_add 1).mul_const L
  unfold derivative
  convert z.exp.const_mul (K/2) using 1
  unfold height
  ring

lemma derivative_large (b : 0 < M) (p : 0 < β) (m : 0 ≤ K) (l : 0 ≤ L)
    (i : 0 ≤ u) (j : u ≤ M⁻¹) :
    K*exp (height M β u*L)*(β*M*L/4) ≤ derivative M β K L u := by
  have x : M*u ≤ 1 := (mul_le_mul_of_nonneg_left j b.le).trans (mul_inv_cancel₀ b.ne').le
  have y : β*M*L/2 ≤ β*M*L/(1+M*u) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  unfold derivative
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left y (show 0 ≤ K/2*exp (height M β u*L) by positivity))

def Slope (f : ℝ → ℂ) (M β K L : ℝ) := ∀ x ∈ band, ∃ y : ℂ,
    HasDerivAt f y x ∧ ‖y‖ ≤ K*exp (height M β (rim x)*L)*(β*M*L/4)

lemma Slope.reflect {g : ℝ → ℂ} (h : Slope g M β K L) :
    Slope (fun t => g (1/2-t)) M β K L := by
  intro x t
  obtain ⟨y,v,z⟩ := h (1/2-x) ⟨sub_nonneg.mpr t.2,sub_le_self _ t.1⟩
  refine ⟨_,v.scomp x ((hasDerivAt_id' x).const_sub _),?_⟩
  rw [rim_neg] at z
  simpa using z

end Gibbs.Insertion

