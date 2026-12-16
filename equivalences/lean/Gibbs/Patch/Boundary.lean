import Gibbs.Patch.Theorem

/-! # A fourth power of a single boundary test controls a patch -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CompactChange Patch
variable {d R : ℕ} {F : Family d} {J : ℝ}

def Patches (F : Family d) (a s : ℕ) (δ : ℝ) :=
  ∀ H ∈ F, ∀ {A B C T : Region d} (o : A ∪ B ∪ C ⊆ H.sites),
    A ∪ T ∪ C ⊆ H.sites → Small (H.sites \ A) (a*s) →
    Apart (40*s) A C → Apart (40*s) B T → Good H A C T o δ

lemma Bounds.patches (b : Bounds F R J) {s a k : ℕ} {δ : ℝ} (w : Ready F a k s δ)
    (p : 0 ≤ δ) (e : 6 ≤ k) (m : R ≤ s) :
    Patches F a s (gateLoss (pairError δ)) :=
  fun _ v _ _ _ _ o l y g f => good b w p e m v o l y g f

theorem Bounds.fill (b : Bounds F R J) (a : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ G ⊆ F, ∀ s : ℕ, R ≤ s → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      BoundaryAt G ((a+18)*128+256) s δ →
      Patches G a (128*s) (C*(δ^4 + exp (-c*s))) := by
  obtain ⟨K,r,p,q,h⟩ := b.grid_input a 6
  have u : DecayAt 16 (fun s δ => K*(δ^16 + exp (-r*(s:ℝ)))) :=
    ⟨K,r,p,q,fun _ _ _ _ => le_rfl⟩
  obtain ⟨C,c,x,y,w⟩ := loss_rate (pair_decay u)
  refine ⟨C,c,x,y,fun G sub s g δ l j t H v A B P T o i m k f => ?_⟩
  exact ((b.weaken sub).patches (h G sub s g δ l j t) (by positivity) le_rfl (by omega) H v o i m k f).relax
    (w s δ l j)

end Gibbs
