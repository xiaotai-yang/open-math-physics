import Magnets.Filter.Diagonal

/-! # Reversal of the measured signs on Gibbs diagonals -/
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

def EvenLaw (ω : State (Bits Λ)) :=
  ∀ s, ω.mat (invert Λ s) (invert Λ s) = ω.mat s s

omit [Nonempty Λ] in
lemma EvenLaw.zero (v : EvenLaw ω) (f : Bits Λ → ℂ)
    (e : ∀ s, f (invert Λ s) = -f s) : ω.mean (diagonal f) = 0 := by
  rw [State.mean,trace]
  simp only [diag_apply,mul_diagonal]
  have m := Equiv.sum_comp (invert Λ) (fun s => ω.mat s s * f s)
  simp only [v _,e _,mul_neg,sum_neg_distrib] at m
  exact neg_eq_self.mp m

lemma EvenLaw.sign (v : EvenLaw ω) (c : Cells Λ Q) (x : Site d) :
    ω.mean (c.marker x) = 0 := by
  rw [Cells.marker,Z,onsite_z]
  apply v.zero
  intro s
  change (if !s (pt Λ (c.key x)) then (-1:ℂ) else 1) = _
  cases s (pt Λ (c.key x)) <;> simp

lemma EvenLaw.majority (v : EvenLaw ω) (I : Region d) :
    ω.mean (AxisOrder.majority Λ I) = 0 := by
  rw [AxisOrder.majority]
  exact v.zero _ (fun s => by rw [vote_invert])

lemma Cells.tally_invert (c : Cells Λ Q) (W : Finset (Edge d)) (s : Bits Λ) :
    c.tally W (invert Λ s) = c.tally W s := by
  refine sum_congr rfl fun e _ => ?_
  have l (x : Site d) : c.readout (invert Λ s) x = !(c.readout s x) := rfl
  simp [agrees,l]

lemma gate_diag (k : Tilt ρ (c.gate W b) z ω) (s : Bits Λ) :
    (z:ℂ)*ω.mat s s = ρ.mat s s * ↑(exp (-2*b*c.tally W s)) := by
  have t := congrArg (fun M => M s s) k.mat
  simp only [Matrix.smul_apply,smul_eq_mul,Cells.gate,diagonal_mul,mul_diagonal] at t
  rw [t,mul_assoc,mul_left_comm,←Complex.ofReal_mul,←exp_add]
  ring_nf

lemma EvenLaw.tilt (p : EvenLaw ρ) (k : Tilt ρ (c.gate W b) z ω) : EvenLaw ω := by
  intro s
  apply mul_left_cancel₀ (show (z:ℂ) ≠ 0 by exact_mod_cast k.pos.ne')
  rw [gate_diag k,gate_diag k,p s,Cells.tally_invert]

end Chiral
end Magnets
