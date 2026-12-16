import Gibbs.Cross.Integrated
import Gibbs.Parent.Sum

/-! # An unnormalized estimate for the exact CKG parent on a patch -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Cross
open Insertion CKG CkgGap Double Rows Parent Alignment Register Purity
variable {d R n m s k : ℕ} {Λ X Y S T B : Region d} {M : Sample d}
  {a b c u v x y t r J K L δ ε : ℝ} {V : Interaction d}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A P : Op μ} {H : Energy κ} {Q : Op κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
variable {W : Interaction d} {Z : Region d}
variable {z : Site d} {σ : Axis}
variable {I : Region d} {φ : Op (Bits M.sites) →L[ℂ] ℂ}
variable {ω : Op (Bits S × Bits S) →L[ℂ] ℂ}

def price (Λ Z I : Region d) (R n s : ℕ) (J K ε : ℝ) :=
  I.card * (3 * (charge Λ Z R n s J K ε * moment (width d R J)))

lemma Window.price_nonneg (q : Window M W T S Z R n s J K ε) (I : Region d) :
    0 ≤ price M.sites Z I R n s J K ε := by
  have := charge_nonneg M.sites Z R n s q.nonneg q.pos q.eps
  unfold price
  exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (mul_nonneg this (moment_nonneg _)))

lemma Window.seed_bound (q : Window M W T S Z R n s J K ε)
    (o : Tests q.localSet W n ω a)
    (x : S) (σ : Axis) (c : hood M.sites {x.val} (s+R+R) ⊆ T) :
    ‖ω (seed (M.piece q.localSet) (onsite S (x,σ)))‖ ≤
      a * charge M.sites Z R n s J K ε * moment (width d R J) :=
  integrated ω (mul_nonneg o.1 (charge_nonneg _ _ _ _ _ q.nonneg q.pos q.eps))
    (width_pos _ _ q.nonneg) (q.square o x σ c)

theorem Window.patch (q : Window M W T S Z R n s J K ε)
    (o : Tests q.localSet W n ω a) (c : hood M.sites I (s+R+R) ⊆ T) :
    ‖ω (region (M.piece q.localSet) I)‖ ≤ a * price M.sites Z I R n s J K ε := by
  let L := a * charge M.sites Z R n s J K ε * moment (width d R J)
  have b : 0 ≤ L := mul_nonneg
    (mul_nonneg o.1 (charge_nonneg _ _ _ _ _ q.nonneg q.pos q.eps)) (moment_nonneg _)
  rw [region_eq,map_sum]
  apply (norm_sum_le _ _).trans
  have z (x : S) (j : x ∈ terms S I) : ‖ω (termAt (M.piece q.localSet) x)‖ ≤ 3*L := by
    have k := (seed_cover (⟨x.val,q.localSet x.property⟩ : M.sites)
      (mem_filter.mp j).2 (s+R+R)).trans c
    rw [termAt,map_sum]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun σ _ =>
      q.seed_bound o x σ k).trans_eq ?_)
    simp [Axis,L]
  refine (sum_le_sum z).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (terms_card S I))
    (show 0 ≤ 3*L by positivity)).trans_eq ?_
  unfold L price
  ring

end Gibbs.Cross
