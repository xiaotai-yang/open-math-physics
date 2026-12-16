import Gibbs.Patch.Realization

/-!
# Filling a hole with an incomplete layer

The operation is a unitary on the patch and a fresh auxiliary copy,
followed by discarding the auxiliary. For arbitrary input error, the
transfer estimate below uses only the available part of the layer.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
namespace Patch
variable {d R r s a k : ℕ} {Λ I S Q T U A B C W X Y : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}
variable {V : Op (Two H)} {ρ τ : State (Block H)}
  {o : I ⊆ H.sites} {u : U ⊆ H.sites} {y : Y ⊆ H.sites}

def Good (H : Sample d) (A C T : Region d) (o : I ⊆ H.sites) (ε : ℝ) :=
  ∃ (V : Op (Two H)) (m : Fills H A C T V),
    Accurate (applyGate (reference H) m.unit (reference H)) (reference H) o ε

lemma Good.relax (m : Good H A C T o δ) (h : δ ≤ ε) : Good H A C T o ε := by
  obtain ⟨V,k,w⟩ := m
  exact ⟨V,k,Within.relax w h⟩

lemma transfer (m : Fills H A C T V) (a : A ⊆ H.sites) (c : C ⊆ H.sites)
    (t : T ⊆ H.sites) (g : Disjoint Y T) (l : H.sites \ U ⊆ (A \ Y) ∪ C ∪ T)
    (j : Y ⊆ I) (k : Accurate ρ (reference H) u δ)
    (h : Accurate τ (reference H) (sdiff_subset : H.sites \ A ⊆ H.sites) 0)
    (q : Accurate (applyGate (reference H) m.unit (reference H)) (reference H) o ε) :
    Accurate (applyGate τ m.unit ρ) (reference H) y (δ+ε) := by
  have x := m.channel a c t g l k (reference H) (y := y)
  have z := (m.auxiliary a h ρ).restrict (sites y)
  exact Within.relax ((z.trans x).trans (q.subset j)) (by linarith)

theorem good (b : Bounds F R J) (w : Ready F a k s δ)
    (p : 0 ≤ δ) (e : 6 ≤ k) (m : R ≤ s) (v : H ∈ F)
    (o : A ∪ B ∪ C ⊆ H.sites) (l : A ∪ T ∪ C ⊆ H.sites)
    (y : Small (H.sites \ A) (a*s)) (g : Apart (40*s) A C) (f : Apart (40*s) B T) :
    Good H A C T o (gateLoss (pairError δ)) := by
  obtain ⟨V,r,x,z⟩ := align_patch b w p e m v o l y g f
  exact ⟨_,makes_gate l g r x,read_output z⟩

lemma loss_rate {u : ℕ → ℝ → ℝ} (k : DecayAt 8 u) :
    DecayAt 4 (fun s b => gateLoss (u s b)) := by
  have t : DecayAt (2*4) u := k
  exact (t.root.scale zero_lt_two).add (k.weaken (by norm_num))

end Patch
end Gibbs
