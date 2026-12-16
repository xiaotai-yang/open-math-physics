import Gibbs.Binning.Cover

/-! # A single finite partition for every system in the family -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Binning
open CKG Rows Parent Double Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {F : Op μ →⋆ₐ[ℂ] Op κ} {r u v t a b c ε : ℝ}


lemma covers_cell {s : Finset ℝ} (k : t ∈ ⋃ u ∈ s, zone r ε u) :
    ∃ u ∈ s, t ∈ cellAt r ε s u := by
  classical
  let q := s.filter fun u => t ∈ zone r ε u
  have p : q.Nonempty := by
    obtain ⟨u,h,a⟩ := Set.mem_iUnion₂.mp k
    exact ⟨u,mem_filter.mpr ⟨h,a⟩⟩
  obtain ⟨u,h,m⟩ := exists_min_image q id p
  refine ⟨u,(mem_filter.mp h).1,(mem_filter.mp h).2,?_⟩
  intro e
  obtain ⟨v,w,g⟩ := Set.mem_iUnion₂.mp e
  exact (mem_filter.mp w).2.not_ge (m v (mem_filter.mpr ⟨(mem_filter.mp w).1,g⟩))

theorem select (p : 0 < r) (e : 0 < ε) : Nonempty (Bins r ε) := by
  obtain ⟨T,t⟩ := retreats p e
  have q : Set.Icc (-T) T ⊆ ⋃ u, zone r ε u := by
    intro v _
    exact Set.mem_iUnion.mpr ⟨v,by
      norm_num,
      by rwa [gap_self],by linarith [env_pos r v]⟩
  obtain ⟨s,a⟩ := isCompact_Icc.elim_finite_subcover _ (open_zone r ε) q
  refine ⟨s,cellAt r ε s,measurable_cell r ε s,?_,?_,?_,?_,?_⟩
  · exact fun h => h.1.1.le
  · exact fun h => h.1.2.1.le
  · exact fun h => h.1.2.2.le
  · exact fun p₁ p₂ h g => le_antisymm (minimal p₂ h g.1) (minimal p₁ g h.1)
  intro v y
  apply t v
  intro l
  obtain ⟨u,w,h⟩ := covers_cell (a l)
  exact y u w h

end Gibbs.Binning
