import Gibbs.Bicolor.Partition

/-! # Positive columns for a Hermitian change -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Parity
open scoped Classical
namespace Gibbs.Bicolor
variable {d R k L : ℕ} {Λ X Y A B C T : Region d} {b : Bool}
variable {U V P Q : Flags d} {x y : Site d}
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {Z : Code Λ} {p q c : ℝ} {H J E : Op (Bits Λ)} {F : Region d → Op (Bits Λ)}
open Marked Mask
variable {D W : Interaction d} {g : ℝ}

def amplitude (H P : Op (Bits Λ)) := move H (-(1/2)) (Mask.root P)
def shadow (H A : Op (Bits Λ)) := time (-(1/2)) H * A * time (-(1/2)) H

lemma prepare (H : Op (Bits Λ)) (P : Op (Bits Λ)) :
    amplitude H P * time (-(1/2)) H = time (-(1/2)) H * Mask.root P := by
  rw [amplitude,move,Matrix.mul_assoc,cancel,Matrix.mul_one]

lemma square (H : Op (Bits Λ)) :
    time (-(1/2)) H * time (-(1/2)) H = NormedSpace.exp (-H) := by
  rw [time_pair,show -(1/2:ℝ) + -(1/2) = -1 by norm_num,time_neg]

lemma column_trace (h : H.IsHermitian) (a : 0 ≤ J) (Q : Op (Bits Λ)) :
    trace (NormedSpace.exp (-H) * ((amplitude H J)ᴴ * Q * amplitude H J)) =
    trace (shadow H Q * J) := by
  let B := amplitude H J
  let N := time (-(1/2)) H
  have q : B * NormedSpace.exp (-H) * Bᴴ = N * J * N := by
    have u := prepare H J
    have v : (time (-(1/2)) H) * (amplitude H J)ᴴ = Mask.root J * time (-(1/2)) H := by
      simpa only [conjTranspose_mul,(time_herm h _).eq,(root_herm _).eq] using
        congrArg Matrix.conjTranspose u
    dsimp only [B,N]
    rw [← square,← Matrix.mul_assoc,u,Matrix.mul_assoc _ (time _ H),v,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (Mask.root J) (Mask.root J),root_mul a]
  change trace (_ * (Bᴴ * Q * B)) = trace (N * Q * N * J)
  rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,q,Matrix.mul_assoc (N * J),trace_mul_comm (N * J),← Matrix.mul_assoc]

lemma recover (H J Q : Op (Bits Λ)) :
    trace (shadow H Q * relative H J) = trace (NormedSpace.exp (-(H+J)) * Q) := by
  rw [shadow,relative,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (time (-(1/2)) H),
    cancel,Matrix.mul_one,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,opposite,Matrix.one_mul,
    trace_mul_comm]


end Gibbs.Bicolor
