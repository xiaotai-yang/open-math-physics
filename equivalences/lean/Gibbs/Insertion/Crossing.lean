import Gibbs.Insertion.EndpointTests

/-! # Comparing the two Gibbs endpoints with a commutator on a specified region -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}

variable {G : Energy (Bits Λ)} {ρ β : ℝ}


lemma Insertions.cross (z : Insertions H n) (h : Ends F H n a)
    (i : X ⊆ Λ)
    (p : ∀ u ∈ band, Supported X (brack (H-B) (run B (1/2-(u:ℂ)) A)))
    (l : ∀ u ∈ band, ‖brack (H-B) (run B (1/2-(u:ℂ)) A)‖ ≤ M) :
    ‖F (A * halfGibbs H - halfGibbs H * run B (1/2) A)‖ ≤
      2*a * exp (2 * size Λ X (n^4)) * M := by
  have k (u : ℝ) := path_deriv H B A (start F H) (1/2) 1 u
  simp only [one_mul,one_smul] at k
  have t := norm_image_sub_le_of_norm_deriv_le_segment'
    (C := 4*a * exp (2 * size Λ X (n^4)) * M)
    (a := 0) (b := 1/2) (fun u _ => (k u).hasDerivWithinAt)
    (fun u e => by
      have m : u ∈ band := ⟨e.1,e.2.le⟩
      apply (z F a h u m X i _ (p u m)).trans
      exact mul_le_mul_of_nonneg_left (l u m)
        (mul_nonneg (mul_nonneg (by norm_num) h.1) (exp_pos _).le))
    (1/2) (by constructor <;> norm_num)
  rw [map_sub]
  simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,sub_self,
    run_zero,Complex.ofReal_zero,sub_zero,start_apply,exchange] at t
  convert t using 1
  ring

end Gibbs.Insertion

