import Gibbs.Padding.Full

/-! # On the exposed square the compensators disappear and the penalties remain -/
noncomputable section
open Matrix Finset Gibbs.Physical Gibbs.Terminals Gibbs.Noisy
open scoped Matrix.Norms.L2Operator Classical
namespace Gibbs.Padding
variable {k : ℕ} {Λ : Region 2} {x : Site 2} {K δ t : ℝ}
  {r : Bits (ends k)} {A : Finset ↥(ends k)} {v w : ↥(ends k) → ℂ}
def bulk (k : ℕ) (K : ℝ) (s : Bits (square k)) := ((K*((model k).read s).card : ℝ) : ℂ)

lemma exp_bulk (k : ℕ) (K : ℝ) (s : Bits (square k)) :
    Complex.exp (-bulk k K s) = (weights k K s:ℂ) := by
  rw [bulk,weights,Decode.price,← Real.exp_nat_mul,Complex.ofReal_exp,← Complex.ofReal_neg]
  congr 2
  ring

lemma uncovered (K : ℝ) (r : Bits (ends k)) (A : Finset ↥(ends k)) (t : ℝ) :
    (exposed K r A t).energy.mat = diagonal fun s =>
      bulk k K s + Fields.charge (mismatch r) s (Fields.common A t) := by
  rw [Sample.energy_mat]
  change total (square k) (table k (circuit k) K + balanced r (Fields.common A t)) = _
  rw [total_add,Physical.energy (inner k),cut_total,diagonal_add]
  rfl

theorem partition_value (K : ℝ) (r : Bits (ends k)) (A : Finset ↥(ends k)) (t : ℝ)
    (v : ↥(ends k) → ℂ) :
    partition ((show Op (Bits (square k)) from (exposed K r A t).energy.mat) +
      total (square k) (direct r v)) =
      Fields.value (weights k K) (mismatch r) (Fields.common A t + v) := by
  rw [uncovered,field_total,diagonal_add,partition_diagonal,Fields.value]
  apply sum_congr rfl
  intro s _
  rw [add_assoc,neg_add,Complex.exp_add,exp_bulk,Fields.charge_add]

end Gibbs.Padding
