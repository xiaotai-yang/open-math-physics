import Gibbs.Recovery.Function

/-! # Boundary values read at real time -/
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

variable [DecidableEq α]

def testTurn (L : Energy κ) (V : Op (κ × α)) (t : ℝ) :=
  let U := leftOp κ α (L.rotor t)
  U * V * Uᴴ

lemma testTurn_hermitian (h : V.IsHermitian) (L : Energy κ) (t : ℝ) :
    (testTurn L V t).IsHermitian := by
  simp only [testTurn,Matrix.IsHermitian,conjTranspose_mul,conjTranspose_conjTranspose,
    h.eq,Matrix.mul_assoc]

lemma testTurn_norm (h : ‖V‖ ≤ 1) (L : Energy κ) (t : ℝ) : ‖testTurn L V t‖ ≤ 1 := by
  let U := leftOp κ α (L.rotor t)
  have k : U ∈ unitary (Op (κ × α)) := by
    constructor
    · rw [star_eq_conjTranspose]
      change (leftOp κ α (L.rotor t))ᴴ * leftOp κ α (L.rotor t) = _
      rw [← embed_star,← map_mul, show (L.rotor t)ᴴ * L.rotor t = 1 from (L.rotor_unit t).1,
        map_one]
    · rw [star_eq_conjTranspose]
      change leftOp κ α (L.rotor t) * (leftOp κ α (L.rotor t))ᴴ = _
      rw [← embed_star,← map_mul, show L.rotor t * (L.rotor t)ᴴ = 1 from (L.rotor_unit t).2,
        map_one]
  change ‖U*V*Uᴴ‖ ≤ 1
  rw [CStarRing.norm_mul_mem_unitary _ (show Uᴴ ∈ unitary _ from Unitary.star_mem k),
    CStarRing.norm_mem_unitary_mul _ k]
  exact h

lemma readout_left (t : ℝ) :
    readout ρ f L V X (t*Complex.I) =
      edge ρ f L (testTurn L V t) (turn α (ρ.spectrumLog.rotor t) X)
        (turn α (ρ.spectrumLog.rotor t) X) := by
  have k : (t:ℂ)*Complex.I - 1/2 = ((-(1/2):ℝ):ℂ) + t*Complex.I := by push_cast;ring
  simp only [readout,edge,k,L.move_formula,Energy.move_imag,Energy.rotate_mult]
  simp only [Energy.rotor_action,turn_apply,testTurn,pushed]

omit [DecidableEq α] in
lemma readout_right (h : ρ.Faithful) (v : V.IsHermitian) (t : ℝ) :
    readout ρ f L V X (1+t*Complex.I) = star (readout ρ f L V X (t*Complex.I)) := by
  have m : 1+(t:ℂ)*Complex.I-1/2 = ((1/2:ℝ):ℂ)+t*Complex.I := by push_cast;ring
  have k : (t:ℂ)*Complex.I - 1/2 = ((-(1/2):ℝ):ℂ) + t*Complex.I := by push_cast;ring
  have p (Y) : ρ.spectrumLog.move (1+t*Complex.I) Y =
      ρ.spectrumLog.slide 1 (ρ.spectrumLog.rotate t Y) := by
    simpa only [Complex.ofReal_one] using ρ.spectrumLog.move_formula 1 t Y
  rw [readout,readout, Finset.sum_comm]
  simp only [star_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [p, State.log_shift h,← State.mean_star,conjTranspose_mul,← embed_star,m,k,
    L.move_formula,L.move_formula,Energy.slide_star,neg_neg,Energy.move_imag,
    Energy.rotate_mult,Energy.rotate_mult,conjTranspose_mul,conjTranspose_conjTranspose]
  have a : (L.rotate t (blockMap i j V))ᴴ = L.rotate t (blockMap j i V) := by
    rw [Energy.rotor_action,Energy.rotor_action,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose, block_star, v.eq, Matrix.mul_assoc]
  rw [a]

lemma gibbs_left [Nonempty μ] (D : Energy μ) (t : ℝ) :
    readout D.gibbs f L V X (t*Complex.I) =
      edge D.gibbs f L (testTurn L V t) (turn α (D.rotor (-t)) X)
        (turn α (D.rotor (-t)) X) := by
  rw [readout_left]
  have e : turn α (D.gibbs.spectrumLog.rotor t) X = turn α (D.rotor (-t)) X := by
    funext i
    rw [turn_apply,turn_apply,← Energy.rotor_action,← Energy.rotor_action,D.log_rotation]
  rw [e]

end Recovery
end Gibbs
