import Gibbs.Open3.Cubes
import Gibbs.Open3.Multiplicity

/-!
# Table 1, row 11 in dimensions at least three

The two statements in the table follow directly from Gibbs.robust_not_zeroFree.
Verified.open_three records both failures together with intrinsic
noncommutativity and skew-adjoint onsite witnesses on the original cubes.

See Gibbs.Open3.intrinsic_counterexamples for the version with the original
real couplings. Gibbs.Open3.multiplicities also covers the almost-everywhere
fixed real side coefficient.
-/

namespace Gibbs

open Open3

namespace Open3.Construction

open Slab Filter
variable {d : ℕ} (s : Construction d)

/-- A common family containing the three choices of real centers. The fixed
transverse field is present for the entire square of onsite coefficients. -/
def realCenters : Family d :=
  {Y | ∃ n b r, (pitch s.g.e.T:ℝ) ≤ height n ∧ |b| ≤ s.ε/2 ∧ |r| ≤ s.ε/2 ∧
    Y = s.center n b r}

/-- The range, incident bound and robust clustering constants can be chosen
before the real side and path coefficients are selected. -/
theorem uniform :
    (∃ J, Bounds (localize s.realCenters) 2 J) ∧ Robust (localize s.realCenters) ∧
      Intrinsic s.realCenters ∧ s.imaginaryFamily ⊆ s.realCenters ∧
      ∀ b : ℝ, |b| ≤ s.ε/2 → s.fixedFamily b ⊆ s.realCenters := by
  have a : s.realCenters ⊆ centers s.g s.ε := by
    rintro _ ⟨n,b,r,v,i,j,rfl⟩
    exact s.physical v i j
  have z : |(0:ℝ)| ≤ s.ε/2 := by rw [abs_zero];exact (half_pos s.ready.pos).le
  refine ⟨⟨_,((centers_bounds s.ready.pos).weaken a).localize⟩,
    (protected_family s.ready a).2,s.intrinsic a ?_ ?_,?_,?_⟩
  · rintro _ ⟨n,b,r,_,_,_,rfl⟩
    exact ⟨n,b,r,rfl⟩
  · filter_upwards [s.pitch_eventually] with n u
    exact ⟨0,0,n,0,0,u,z,z,rfl⟩
  · rintro _ ⟨n,b,x,_,h,rfl⟩
    exact ⟨n,b,_,h.fits,h.side,h.small,rfl⟩
  rintro b i _ ⟨n,v,rfl⟩
  exact ⟨n,b,0,v,i,z,rfl⟩

end Open3.Construction

/-- One regular family refutes both implications. Every member of the family
has a common purely imaginary field zero, and the family has no presentation
by commuting terms of uniformly bounded range. -/
theorem Verified.open_three {d : ℕ} (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ (Robust F ∧ ¬ZeroFree F) ∧
      (Robust (localize F) ∧ ¬ZeroFree (localize F)) ∧
      Intrinsic F ∧ LogImaginaryZeros F ∧ ImaginaryZeros F := by
  obtain ⟨s⟩ := construct hd
  obtain ⟨u,r⟩ := s.imaginary_protected
  obtain ⟨g,l⟩ := two_columns r s.imaginary.common.onsite
  exact ⟨_,u,g,l,s.imaginary_intrinsic,s.imaginary_sizes,s.imaginary⟩

end Gibbs
