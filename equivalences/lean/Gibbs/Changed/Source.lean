import Gibbs.Changed.Compression

/-! # Only the original Hamiltonian needs frequency decay -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Changed
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Detector Parent
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {f : Op μ →⋆ₐ[ℂ] Op κ}
  {ρ σ : State μ} {A B P : Op μ} {Q : Op κ} {D : Energy μ} {H : Energy κ}
  {a b c C L u v r T : ℝ}
  {d R s n m : ℕ} {Λ I W S : Region d} {Z : Sample d} {J : ℝ} {F : Family d}

structure Source (f : Op μ →⋆ₐ[ℂ] Op κ) (D : Energy μ) (P : Op μ) (H : Energy κ)
    (r b : ℝ) : Prop where
  real : RealForm f
  herm : P.IsHermitian
  tail : Decay D P r
  pos : 0 < r
  nonneg : 0 ≤ b
  close : Orbit f D P H (f P) b

variable [Nonempty κ]

lemma Source.block_bound (a : Source f D P H r b) (t u : ℝ) :
    ‖both f (block D.freq (channel D P) t u) * (purification H.gibbs).mat‖ ≤
      2*(2*Parent.multiplier*b*exp |t|) * envelopeR r u := by
  rw [block,map_mul,embed_star]
  exact one_sided (proj (pure_purification H.gibbs)) (row_zero H (f P) t u)
    ((embed_norm _ _).trans (a.tail.row_bound a.pos a.herm t u))
    (a.close.row_close a.nonneg a.herm (embed_hermitian f a.herm) a.real t u)

lemma Source.bulk_bound (a : Source f D P H r b) (t : ℝ) :
    ‖both f (bulk D.freq (channel D P) t) * (purification H.gibbs).mat‖ ≤
      bulkCost r * b * exp |t| := by
  refine (right_integral (both f) _ (block_int _ _ t) (envelopeR_int a.pos)
    (a.block_bound t)).trans_eq ?_
  unfold bulkCost
  ring

lemma Source.weighted_bound (a : Source f D P H r b) (t : ℝ) :
    ‖both f (weighted D.freq (channel D P) t) * (purification H.gibbs).mat‖ ≤
      bulkCost r * b * envelopeT t := by
  rw [Parent.weighted,map_smul,Matrix.smul_mul,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (Rows.density_pos t).le]
  apply (mul_le_mul_of_nonneg_left (a.bulk_bound t) (Rows.density_pos t).le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (density_le t) (mul_nonneg (bulkCost_nonneg _) a.nonneg)

theorem Source.energy [Nonempty μ] (a : Source f D P H r b) :
    amp (doubled H.gibbs f) (seed D P) ≤ comparisonCost r * b := by
  apply (restricted a.real H.gibbs _).trans
  refine (right_integral (both f) _ (weighted_int _ _) envelopeT_int
    a.weighted_bound).trans_eq ?_
  unfold comparisonCost
  ring

end Gibbs.Changed
