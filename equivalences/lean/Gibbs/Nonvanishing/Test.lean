import Gibbs.Nonvanishing.Window

/-! # No zero survives the local tests -/
noncomputable section
open Real Finset Filter
namespace Gibbs.Nonvanishing
open Remote Direct
variable {d R n m k s t : ℕ} {Λ Z B : Region d} {z : Site d} {F : Family d}
  {a b c C A ε J L δ γ x : ℝ}
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Refinement
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
variable {M : Sample d} {V₀ : Interaction d} {α : ℝ}

theorem Parameters.nonzero (b₀ : Bounds F R J) (i : M ∈ F)
    (p : Parameters d R m n J L α C c) (h : 0 < L) (w : Parent.Movement d R J L)
    (q : DoubleAt F 2 6 m α) (y : 0 ≤ α) (a : 0 < C) (u : Prepares M C c)
    (r : RangeOn M.sites V₀ R) (v : Incident M.sites V₀ (Insertion.radius J n)) :
    partition (M.energy.mat + total M.sites V₀) ≠ 0 := by
  obtain ⟨W,t,l⟩ := u
  obtain ⟨τ,j,o⟩ := t.prepares
  have f : Frame (origin d) W (reference M) τ C c := ⟨t.unit,o,j,l,a⟩
  obtain ⟨U,g,e⟩ := l (n^4)
  rw [M.energy_mat]
  refine Probe.conclude (origin d) g (toll_pos d n) (toll_le _ _) ?_
  intro K est z mem
  have size := large d p.sizes M.sites z
  have left := p.window b₀ i h w r v z
  have right := p.window b₀ i h w (Probe.mirrored_range r) (Probe.mirrored_incident v) z
  refine ⟨hood M.sites {z} (4*n^4),?_⟩
  exact Probe.at_site b₀ i q y p.minimum left right f e g est (toll_pos _ _).le
    (toll_small d n) mem (toll_card M.sites z n) (double_hood (by omega))
    (Subset.refl _) (core p.sizes M.sites z) (cutoff_pos n) (p.prices _ _ _ size)
    (p.errors _ size)

end Gibbs.Nonvanishing
