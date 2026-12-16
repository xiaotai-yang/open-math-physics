import Gibbs.Deflection.Aligned

/-! # Adding physical observables without repeatedly doubling the cost -/
noncomputable section
open Matrix Finset Real Filter MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Deflection
open CkgGap CKG Rows
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] 
  {D K : Energy μ} {X Y P A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u : ℝ}
variable {Z U V : Op H.Space} {τ ω : State H.Space} {a b' x y : ℝ}

def total (H : Sample d) (σ : State H.Space) :=
  Rows.patch H.energy H.sites (σ.eval sqrt)

lemma total_nn (H : Sample d) (σ : State H.Space) : 0 ≤ total H σ := patch_nonneg _ _ _

def Budget (H : Sample d) (σ : State H.Space) (A : Op H.Space) (C : ℝ) :=
  ∃ f : Site d → ℝ,
    (∀ i : H.sites, ∀ j : Axis, Gradient H.energy (onsite H.sites (i,j)) A (σ.eval sqrt)
      (f i.val)) ∧ (∑ i ∈ H.sites, (f i)^2) ≤ C

lemma Budget.mono (h : Budget H τ U x) (e : x ≤ y) : Budget H τ U y := by
  obtain ⟨f,h,k⟩ := h
  exact ⟨f,h,k.trans e⟩

lemma Budget.nn (h : Budget H τ U x) : 0 ≤ x := by
  obtain ⟨f,_,k⟩ := h
  exact (sum_nonneg (fun _ _ => sq_nonneg _)).trans k

lemma Gradient.add (h : Gradient D P A Y a) (k : Gradient D P B Y b) :
    Gradient D P (A+B) Y (a+b) := by
  intro t
  have e : brack (A+B) (D.rotate t P) = brack A (D.rotate t P) + brack B (D.rotate t P) := by
    rw [brack_apply,brack_apply,brack_apply,Matrix.add_mul,Matrix.mul_add,add_sub_add_comm]
  rw [e,Matrix.add_mul,add_mul]
  exact (Ordered.hs_add _ _).trans (add_le_add (h t) (k t))

lemma scalar (p : 0 < a) (q : 0 < b) (x y : ℝ) :
    (x+y)^2 ≤ (a+b)*(x^2/a+y^2/b) := by
  field_simp
  linarith only [sq_nonneg (b*x-a*y)]

lemma Budget.combine (p : 0 < a) (q : 0 < b)
    (h : Budget H τ U (a*x)) (k : Budget H τ V (b*y)) :
    Budget H τ (U+V) ((a+b)*(x+y)) := by
  obtain ⟨f,f₁,f₂⟩ := h
  obtain ⟨g,g₁,g₂⟩ := k
  refine ⟨fun i => f i + g i, fun i j => (f₁ i j).add (g₁ i j),?_⟩
  apply (sum_le_sum (s:=H.sites) (fun i _ => scalar p q (f i) (g i))).trans
  rw [←Finset.mul_sum,sum_add_distrib,←Finset.sum_div,←Finset.sum_div]
  exact mul_le_mul_of_nonneg_left (add_le_add ((div_le_iff₀' p).mpr f₂)
    ((div_le_iff₀' q).mpr g₂)) (by positivity)

end Gibbs.Deflection
