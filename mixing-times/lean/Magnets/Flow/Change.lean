import Magnets.Flow.Affine

/-!
# The square root of the Rayleigh difference after a pulse

The third direction K is arbitrary. No commutation is needed in this estimate.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {ι : Type} [DecidableEq ι] {Λ S T U : Finset ι}
  {i j k x y : Λ} {A B G H P Q K M : Op (Bits Λ)} {s : ι → ℝ}
  {p q : Direction} {ρ : State (Bits Λ)}

def mixed (A K P Q : Op (Bits Λ)) :=
  gap A K (P*Q) - gap A K P * obs A Q - gap A K Q * obs A P

lemma expansion (A K P Q : Op (Bits Λ)) (t : ℝ) :
    shifted A K t P * shifted A K t Q - ratio A K t * shifted A K t (P*Q) =
      (ratio A K t)^2 * gap A P Q + ratio A K t*t*mixed A K P Q +
        t^2 * (gap A K P * gap A K Q) := by
  rw [shifted,shifted,shifted,mixed,gap.eq_def A P Q]
  ring

lemma mixed_bound (a : Network s A) (h : 0 < value A)
    (p : Point s i P) (q : Point s j Q) (v : Point s k K) :
    |mixed A K P Q| ≤ 2*√(gap A P Q)*√(gap A K P)*√(gap A K Q) :=
  cross_size (m:=obs A K) (gap_pos a p q) (gap_pos a v p) (gap_pos a v q)
    (fun t => (shift_pos a h p q v t).trans_eq (expansion _ _ _ _ _))

theorem change (a : Network s A) (h : 0 < value A) (u : 0 < ratio A K t)
    (p : Point s i P) (q : Point s j Q) (v : Point s k K) :
    √(gap (A*tilt K t) P Q) ≤ √(gap A P Q) +
      (|t| / ratio A K t)*√(gap A K P)*√(gap A K Q) := by
  apply cross_step u (gap_pos a p q) (gap_pos a v p) (gap_pos a v q) (mixed_bound a h p q v)
  rw [← expansion,shifted_obs h u,shifted_obs h u,shifted_obs h u,gap.eq_def (A*tilt K t)]
  ring

end Magnets.Lee.Flow
