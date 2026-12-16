import Gibbs.Screen.Patch

/-! # Recovering the entire exterior from a collar around one piece -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Screen
open Recovery Separation Remote Contraction Response
variable {d R r s m n b ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T M V P Y Z : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C K u v ε δ t : ℝ}
lemma Decays.layer (k : Decays H C c) (p : 0 < C) (a : Gibbs.Bounds F R J) (v : H ∈ F)
    (i : I ⊆ M) (u : M ⊆ Q) (q : Q ⊆ S) (w : S ⊆ H.sites) (n : I.Nonempty)
    (y : hood H.sites M s ⊆ Q) (g : Apart s I (Q \ M))
    {E : Exterior H.sites S} (f : Close H E Q δ) (z : 0 ≤ δ)
    (e : recoveryError d R J (cutMass H.sites M H.D) s ≤ t) :
    DistantProduct H E (((i.trans u).trans q).trans w) M (corr I (Q \ M) s C c + 2*δ + 2*t) := by
  obtain ⟨P,l⟩ := a.bath_recovery v u (q.trans w) (n.mono i) y (E.shrink q w)
  have b : 0 ≤ corr I (Q \ M) s C c + 2*δ := by unfold corr bound; positivity
  have l' := l.trans e
  refine from_local i u (q.trans w) b E P l' ?_
  intro A _
  exact k.transfer p _ n g _ f (union_subset (i.trans u) sdiff_subset) z

def belt (Λ I : Region d) (s : ℕ) :=
  hood Λ I (2*s) \ hood Λ I s

lemma Decays.distant (k : Decays H C c) (p : 0 < C) (a : Gibbs.Bounds F R J) (v : H ∈ F)
    (i : I ⊆ H.sites) (n : I.Nonempty) (q : hood H.sites I (2*s) ⊆ S) (w : S ⊆ H.sites)
    {E : Exterior H.sites S} (f : Close H E (hood H.sites I (2*s)) δ) (z : 0 ≤ δ)
    (e : recoveryError d R J (cutMass H.sites (hood H.sites I s) H.D) s ≤ t) :
    DistantProduct H E i (hood H.sites I s) (corr I (belt H.sites I s) s C c + 2*δ + 2*t) :=
  k.layer p a v (sub_hood i) (hood_mono (by omega)) q w n (double_hood (by omega))
    (full_gap hood_sub _ _) f z e

end Gibbs.Screen
