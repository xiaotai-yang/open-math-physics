import Gibbs.Screen.Physical

/-! # A common replacement marginal for the two initial states -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Screen
open Recovery Separation Remote Contraction Response
variable {d R r s m n b ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T M V P Y Z : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C K u v ε δ t : ℝ}
lemma close_margin (j : U ⊆ H.sites) (i : I ⊆ U)
    {E : Exterior H.sites S} (f : Close H E Q δ) (m : I ⊆ Q) :
    CkgGap.trNorm ((reduce (i.trans j) H.target).mat -
      ((Marginals.sub (changed H E) j).onAlgebra (localOp i)).mat) ≤ δ := by
  apply (State.tests_iff _ _).mp
  intro X
  rw [norm_sub_rev,reduce_mean,State.onAlgebra_mean,Marginals.sub_test,localOp_trans,changed_mean]
  exact f m (i.trans j) X

lemma Decays.isolate (k : Decays H C c) (p : 0 < C) (a : Gibbs.Bounds F R J) (v : H ∈ F)
    (j : U ⊆ H.sites) (i : I ⊆ U) (y : Y ⊆ U) (o : Disjoint (hood H.sites I s) Y)
    (n : I.Nonempty) (q : hood H.sites I (2*s) ⊆ S) (w : S ⊆ H.sites)
    {E B : Exterior H.sites S} {ρ : State H.Space} (r : Extends H B j ρ)
    (f : Close H E (hood H.sites I (2*s)) δ) (l : Close H B (hood H.sites I (2*s)) δ)
    (z : 0 ≤ δ) (t : 6*δ ≤ ε)
    (b : corr I (belt H.sites I s) s C c ≤ δ)
    (e : recoveryError d R J (cutMass H.sites (hood H.sites I s) H.D) s ≤ δ) :
    Pieces.Isolated (Marginals.sub ρ j) (Marginals.sub (changed H E) j) i Y ε := by
  have g := (k.distant p a v (i.trans j) n q w l z e).relax
    (show _ ≤ 5*δ by linarith only [b])
  have h := close_margin j i f (sub_hood (i.trans j))
  refine ⟨by linarith only [z,t],fun A u m => ?_⟩
  exact ((physical_test j i y o r g (by positivity) u m).change u h).relax
    (by linarith only [t])

end Gibbs.Screen
