import Gibbs.Nonvanishing.Test

/-! # Boundary insensitivity implies weak zero-freeness in every dimension -/
noncomputable section
namespace Gibbs
open Direct Nonvanishing
variable {d R : ℕ} {F : Family d}

lemma RangeOn.enlarge {Λ : Region d} {V : Interaction d} {r : ℕ}
    (h : RangeOn Λ V r) (l : r ≤ R) : RangeOn Λ V R :=
  fun X i v x a y b => (h X i v x a y b).mono l

/-- Every finite-range complex perturbation with sufficiently small incident norm
has nonzero partition function, uniformly over the original family. -/
theorem Qualitative.zeroFree (q : Qualitative F) (h : Regular F) : ZeroFree F := by
  intro r
  obtain ⟨S,J,b⟩ := h
  let R := max S r
  have y : Bounds F R J :=
    ⟨b.nonneg,fun M i => (b.range M i).enlarge (le_max_left _ _),b.incident⟩
  have g : Regular F := ⟨R,J,y⟩
  obtain ⟨A,a,p,v,t⟩ := double_profile y (q.stretched g)
  obtain ⟨C,c,u,w,e⟩ := q.exact_preparation g
  obtain ⟨L,l,k⟩ := Parent.movement d R y.nonneg
  obtain ⟨m,z,f⟩ := (t.and (available_all d R y.nonneg l p v u w)).exists
  refine ⟨Insertion.radius J (m^degree d),Insertion.radius_pos y.nonneg _,?_⟩
  intro M i V o x
  exact f.nonzero y i l k z (profile_pos d p _ _).le u (e M i) (o.enlarge (le_max_right _ _)) x

theorem Boundary.zeroFree (q : Boundary F) (h : Regular F) : ZeroFree F :=
  q.qualitative.zeroFree h

theorem local_boundary_zeroFree (h : Regular F) (p : Boundary (localize F)) :
    ZeroFree (localize F) := p.zeroFree h.localize

theorem MLSI.zeroFree (p : MLSI F) (h : Regular F) : ZeroFree F :=
  (p.boundary h).zeroFree h

theorem local_rapid_zeroFree (h : Regular F) (m : Rapid (localize F)) :
    ZeroFree (localize F) := local_boundary_zeroFree h (local_rapid_boundary h m)

end Gibbs
