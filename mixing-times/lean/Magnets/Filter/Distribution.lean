import Magnets.Filter.Parity

/-! # The law of the simultaneously measured signs -/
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

open AxisOrder

def prob {μ : Type} [Fintype μ] [DecidableEq μ] (ω : State μ) (s : μ) := (ω.mat s s).re

lemma prob_pos {μ : Type} [Fintype μ] [DecidableEq μ] (ω : State μ) (s : μ) :
    0 ≤ prob ω s := (Complex.nonneg_iff.mp ω.psd.diag_nonneg).1

lemma prob_sum {μ : Type} [Fintype μ] [DecidableEq μ] (ω : State μ) :
    ∑ s, prob ω s = 1 := by
  unfold prob
  rw [←Complex.re_sum,show ∑ s, ω.mat s s = trace ω.mat from rfl,State.trace_mat,Complex.one_re]

lemma avg_diag {μ : Type} [Fintype μ] [DecidableEq μ]
    (ω : State μ) (f : μ → ℝ) :
    avg ω (diagonal (fun s => (↑(f s):ℂ))) = ∑ s, prob ω s*f s := by
  rw [avg,State.mean,trace,Complex.re_sum]
  exact sum_congr rfl fun s _ => by rw [diag_apply,mul_diagonal,Complex.re_mul_ofReal];rfl

def satisfied (ω : State (Bits Λ)) (c : Cells Λ Q) (W : Finset (Edge d)) :=
  ∑ s, prob ω s * c.tally W s

lemma pairs_avg (ω : State (Bits Λ)) (c : Cells Λ Q) (W : Finset (Edge d)) :
    ∑ e ∈ W, avg ω (c.pair e) = 2*satisfied ω c W-W.card := by
  simp only [Cells.pair_diag,avg_diag]
  rw [sum_comm]
  have l : (W.card:ℝ) = ∑ s, prob ω s*W.card := by rw [←sum_mul,prob_sum,one_mul]
  conv_rhs => rhs;rw [l]
  rw [satisfied,Finset.mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [←Finset.mul_sum,sum_sub_distrib,←Finset.mul_sum,sum_const,nsmul_eq_mul,mul_one,
    Cells.tally]
  ring

def normalizer (ρ : State (Bits Λ)) (c : Cells Λ Q) (W : Finset (Edge d)) (b : ℝ) :=
  avg ρ (c.gate W b*c.gate W b)

lemma to_tilt (p : 0 < normalizer ρ c W b) :
    ∃ ω, Tilt ρ (c.gate W b) (normalizer ρ c W b) ω := by
  apply filter_state ρ (c.herm _ _) p
  have k := posSemidef_conjTranspose_mul_self (c.gate W b)
  rw [(c.herm W b).eq] at k
  exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr
    (Complex.nonneg_iff.mp (ρ.mean_nonneg k)).2.symm)).symm

lemma wall_prob (ρ : State (Bits Λ)) (c : Cells Λ Q) (W : Finset (Edge d)) (b : ℝ) :
    (∑ s, if W ⊆ Contour.walls Q (c.readout s) then prob ρ s else 0) ≤
    normalizer ρ c W b := by
  unfold normalizer Cells.gate
  rw [diagonal_mul_diagonal]
  simp only [←Complex.ofReal_mul,avg_diag]
  refine sum_le_sum fun s _ => ?_
  split
  · rename_i h
    simp [c.tally_zero s h]
  exact mul_nonneg (prob_pos _ _) (by positivity)

end Chiral
end Magnets
