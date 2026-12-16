import Gibbs.Recovery.Recover
import Gibbs.Recovery.Bath

/-!
# Arbitrary-temperature recovery through a full buffer

The recovery is a channel acting on the complement of the kept region I.
Both end systems may carry additional degrees of freedom. All decay
constants depend only on dimension, range and incident strength.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Recovery
variable {d R : ℕ} {Λ I Q X : Region d} {J : ℝ} {H : Interaction d}
  {S : Finset (Region d)}
variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
  {g : Op (Bits Λ) →⋆ₐ[ℂ] Op μ}
  {u : I ⊆ Λ} {z : Q ⊆ Λ} (a : Frame u g (f.comp j)) (b : Frame z g f)
variable [Nonempty ι] [Nonempty κ] [Nonempty μ] {D : Energy μ} {r : ℕ}

def recoveryError (d R : ℕ) (J M : ℝ) (r : ℕ) :=
  2 * sqrt (windowConstant d R J * (1 + M) * exp (-windowRate d R J * r))

include a b in
theorem lattice_recovery (h : I.Nonempty) (k : hood Λ I r ⊆ Q)
    (t : HermitianOn Λ H) (m : RangeOn Λ H R) (y : 0 ≤ J) (w : Incident Λ H J)
    {A : Op ι} {V : Op μ} (e : A.IsHermitian) (c : V.IsHermitian)
    (o : ∀ Y, Commute V (f Y)) (v : D.mat = g (total Λ H) + f (j A) + V) :
    ∃ P : Channel j f, CkgGap.trNorm (D.gibbs.mat - (P.send (D.gibbs.onAlgebra f)).mat) ≤
      recoveryError d R J (cutMass Λ I H) r := by
  obtain ⟨P,p⟩ := recover D.gibbs D.faithful j f
  exact ⟨P,p.trans (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (lattice_window a b h k t m y w e c o v)) (by norm_num))⟩

end Gibbs.Recovery

open Gibbs.Recovery
namespace Gibbs
variable {d R r : ℕ} {F : Family d} {S : Sample d} {I Q : Region d} {J : ℝ}

theorem Bounds.bath_recovery (b : Bounds F R J) (m : S ∈ F)
    (i : I ⊆ Q) (q : Q ⊆ S.sites) (h : I.Nonempty) (k : hood S.sites I r ⊆ Q)
    (E : Exterior S.sites Q) :
    let f := (leftOp S.Space (Bath E.m)).comp (localOp q)
    let ρ := (E.energy S.energy).gibbs
    ∃ P : Channel (localOp i) f, CkgGap.trNorm (ρ.mat - (P.send (ρ.onAlgebra f)).mat) ≤
      recoveryError d R J (cutMass S.sites I S.D) r := by
  intro f ρ
  obtain ⟨P,p⟩ := recover ρ (E.energy S.energy).faithful (localOp i) f
  exact ⟨P,p.trans (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (b.bath_window m i q h k E)) (by norm_num))⟩

end Gibbs
