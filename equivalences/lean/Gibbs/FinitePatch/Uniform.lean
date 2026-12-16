import Gibbs.FinitePatch.Certificate

/-! # Uniform finite replacement in the exact preparation problem -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FinitePatch
open Parent Rows Binning Register Purity Alignment Double Remote Direct Sandwich CompactChange

variable {d R n m s k p : ℕ} {J K c C ε δ t r b : ℝ} {F : Family d} {H : Sample d}
  {Λ I S : Region d} {x y : Site d} {V : Interaction d} {G : Layout d}
  {w : Vacuum ((Layout.data d).pair G)} {W : Op (Block H × G.V H.sites)}
  {T : State (G.V H.sites)} {M : Op (Block H)}
variable {B : Bins r ε} {a u z : ℝ}
variable {E : Aug H G} {η : ℝ}


/-- One mesh, one patch size and one coefficient bound suffice for every
sample in a regular family. The error kills the target and has any prescribed
polynomial moment as small as desired. The finite rows satisfy Binning.complete. -/
theorem uniform (h : Qualitative F) (l : Regular F) (q : 0 < C) (j : 0 < c)
    (p : ℕ) (v : 0 < a) :
    ∃ (s : ℕ) (r ε b : ℝ) (B : Bins r ε), 0 < b ∧ Works F B C c p s b a := by
  obtain ⟨s,t,y,k⟩ := JumpPatch.uniform h l q j p (half_pos v)
  obtain ⟨r,ε,K,B,f⟩ := choose l p (tol_pos d s p y)
  have e := le_quota s p f.pos y v
  refine ⟨s,r,ε,_,B,f.pos.trans_le e,?_⟩
  intro H i
  refine ⟨fun y j u => Moment.mono (f.finish i y j u) e,?_⟩
  intro G w W T o x m
  exact ⟨_,_,gives (k i o x m) f i y v⟩

end Gibbs.FinitePatch
