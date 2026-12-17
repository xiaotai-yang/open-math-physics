import Magnets.Barrier.Form

/-! # A local diagonal filter for the satisfied edges of a cut -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a p q : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable [Nonempty Λ] {c : Cells Λ Q} {K ε : ℝ} {h R : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {s₀ t₀ : Bits Λ}

namespace Cells
open AxisOrder


def agrees (c : Cells Λ Q) (e : Edge d) (s : Bits Λ) : ℝ :=
  if c.readout s e.1 = c.readout s e.2 then 1 else 0

def tally (c : Cells Λ Q) (W : Finset (Edge d)) (s : Bits Λ) :=
  ∑ e ∈ W, c.agrees e s

lemma tally_bound (c : Cells Λ Q) (W : Finset (Edge d)) (s : Bits Λ) :
    c.tally W s ∈ Set.Icc (0:ℝ) W.card := by
  refine ⟨sum_nonneg (fun _ _ => by dsimp only [agrees];split <;> simp),?_⟩
  simpa using sum_le_card_nsmul W (fun e => c.agrees e s) 1
    (fun _ _ => by dsimp only [agrees];split <;> simp)

lemma tally_zero (c : Cells Λ Q) (s : Bits Λ)
    (p : W ⊆ Contour.walls Q (c.readout s)) : c.tally W s = 0 :=
  sum_eq_zero fun _ m => if_neg (Contour.mem_walls.mp (p m)).2

def gate (c : Cells Λ Q) (W : Finset (Edge d)) (b : ℝ) : Op (Bits Λ) :=
  diagonal fun s => (↑(exp (-b*c.tally W s)):ℂ)

lemma herm (c : Cells Λ Q) (W : Finset (Edge d)) (b : ℝ) : (c.gate W b).IsHermitian := by
  rw [gate,Matrix.IsHermitian,diagonal_conjTranspose]
  congr 1;ext1; simp only [Pi.star_apply,Complex.star_def,Complex.conj_ofReal]

lemma gate_inv (c : Cells Λ Q) (W : Finset (Edge d)) (b : ℝ) :
    c.gate W b * c.gate W (-b) = 1 := by
  rw [gate,gate,diagonal_mul_diagonal,←diagonal_one]
  congr 1
  funext s
  rw [←Complex.ofReal_mul,←exp_add];simp

lemma contract (c : Cells Λ Q) (W : Finset (Edge d)) (p : 0 ≤ b) :
    ‖c.gate W b‖ ≤ 1 := by
  rw [gate,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
  intro s
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p)
    (c.tally_bound W s).1)

lemma reverse_bound (c : Cells Λ Q) (p : 0 ≤ b) (m : (W.card:ℝ) ≤ a) :
    ‖c.gate W (-b)‖ ≤ exp (b*a) := by
  rw [gate,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (exp_nonneg _)]
  intro s
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),neg_neg,exp_le_exp]
  exact mul_le_mul_of_nonneg_left ((c.tally_bound W s).2.trans m) p

lemma pair_diag (c : Cells Λ Q) (e : Edge d) :
    c.pair e = diagonal fun s => (↑(2 * c.agrees e s - 1):ℂ) := by
  rw [pair,marker,marker,Z,Z,onsite_z,onsite_z,diagonal_mul_diagonal]
  congr 1
  funext s
  unfold agrees readout spin
  cases s (pt Λ (c.key e.1)) <;> cases s (pt Λ (c.key e.2)) <;> norm_num

end Cells
end Chiral
end Magnets
