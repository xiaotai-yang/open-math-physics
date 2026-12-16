import Gibbs.Recovery.LogState

/-! # The scalar function on the strip and its two states -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs

variable {μ α κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype α]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
namespace Recovery

variable {ρ : State μ} {σ : State κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
  {L : Energy κ}
  {V : Op (κ × α)} {X Y : Col μ α}

def readout (ρ : State μ) (f : Op κ →⋆ₐ[ℂ] Op μ) (L : Energy κ)
    (V : Op (κ × α)) (X : Col μ α) (z : ℂ) :=
  ∑ j, ∑ i, ρ.mean (f (L.move (z-1/2) (blockMap j i V)) *
    ρ.spectrumLog.move z ((X i)ᴴ * X j))

lemma readout_diff : Differentiable ℂ (readout ρ f L V X) := by
  refine Differentiable.fun_sum fun j _ => Differentiable.fun_sum fun i _ => ?_
  have a := (embedding f).differentiable.comp
    ((L.move_diff (blockMap j i V)).comp (differentiable_id.sub_const (1/2 : ℂ)))
  exact ρ.meanMap.differentiable.comp (a.mul (ρ.spectrumLog.move_diff ((X i)ᴴ * X j)))

lemma readout_bounded :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, z.re ∈ Set.Icc (0:ℝ) 1 → ‖readout ρ f L V X z‖ ≤ M := by
  refine ⟨∑ j, ∑ i, L.moveCost (blockMap j i V) *
    ρ.spectrumLog.moveCost ((X i)ᴴ * X j),?_,fun z hz => ?_⟩
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (L.moveCost_pos _) (ρ.spectrumLog.moveCost_pos _)
  have a : |(z-1/2).re| ≤ 1 := by
    rw [abs_le,Complex.sub_re,show ((1:ℂ)/2).re = (1:ℝ)/2 by norm_num]
    constructor <;> linarith [hz.1,hz.2]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun j _ => (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  apply (ρ.mean_bound _).trans
  apply (norm_mul_le _ _).trans
  exact mul_le_mul ((embed_norm _ _).trans (L.move_bound a _))
    (ρ.spectrumLog.move_bound (by rw [abs_of_nonneg hz.1];exact hz.2) _)
    (norm_nonneg _) (L.moveCost_pos _)

lemma readout_zero : readout ρ f L V X 0 = edge ρ f L V X X := by
  have p (A) : ρ.spectrumLog.move 0 A = A := by
    simpa [Energy.slide] using ρ.spectrumLog.move_at 0 A
  have e : (0:ℂ)-1/2 = ((-(1/2):ℝ):ℂ) := by push_cast;ring
  simp only [readout,edge,e, L.move_at,p]

lemma readout_mid [DecidableEq α] (h : ρ.Faithful) :
    readout ρ f L V X (1/2) =
      trace (reduced (ρ.eval Real.sqrt) X * levels α f V) := by
  rw [readout,reduced_expect (State.log_star h)]
  have p (A) : L.move 0 A = A := by simpa [Energy.slide] using L.move_at 0 A
  have u (A) : ρ.spectrumLog.move (1/2) A = ρ.spectrumLog.slide (1/2) A := by
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
      using ρ.spectrumLog.move_at (1/2) A
  simp only [sub_self,p,u,block_levels,State.log_expect h]

lemma readout_start (p : Reduction ρ f σ L) (Z : Col κ α) :
    readout ρ f L V (fun i => f (Z i)) 0 = trace (reduced (L.power (1/2)) Z * V) := by
  rw [readout_zero,p.local_edge]

end Recovery
end Gibbs
