import Gibbs.Open3.Horizontal
import Gibbs.Open3.Imaginary

/-! # Intrinsic noncommutativity of both counterexample families -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Gibbs.Open3
open Slab
variable {d n : ℕ} {ε b r M L A Q Γ : ℝ} {z w : ℂ} {Φ : ℂ → ℂ}

def Noncommuting (S : Sample d) : Prop :=
  ∃ X ∈ supports S.sites, ∃ Y ∈ supports S.sites,
    ¬ Commute (term S.sites S.D X) (term S.sites S.D Y)

/-- Two different statements about noncommutation. The given interactions
already fail to commute on each sample. Changing their decomposition cannot
make all the terms commute while retaining a uniform finite range. -/
structure Intrinsic (F : Family d) : Prop where
  each : ∀ S ∈ F, Noncommuting S
  unbounded : ¬ UniformCommuting F

lemma noncommuting_of_range {S : Sample d} {R : ℕ} (k : RangeOn S.sites S.D R)
    (h : ¬CommutingPresentation S.energy.mat R) : Noncommuting S := by
  by_contra e
  unfold Noncommuting at e
  push Not at e
  rw [Sample.energy_mat] at h
  exact h (table_presentation k e)

namespace Construction
variable (s : Construction d) {R : ℕ} {F : Family d}

lemma large_width (n : ℕ) : 2 * height n ≤ (s.box n).w :=
  Nat.mul_le_mul_left 2 (tall s.g.large n)

lemma no_commuting (h : R < height n) (b r : ℝ) :
    ¬ CommutingPresentation (s.center n b r).energy.mat R :=
  Propagation.no_presentation (s.arrangement n) rfl s.g s.ready.pos b r
    ((Nat.mul_le_mul_left 2 h).trans (s.large_width n))

lemma original_eq (n : ℕ) : s.original n = s.center n 0 0 :=
  (Propagation.no_change_fields ..).symm

lemma intrinsic (a : F ⊆ centers s.g s.ε)
    (k : ∀ Y ∈ F, ∃ n b r, Y = s.center n b r)
    (l : ∀ᶠ n in atTop, ∃ b r, s.center n b r ∈ F) : Intrinsic F := by
  constructor
  · intro Y i
    apply noncommuting_of_range ((centers_bounds s.ready.pos).range Y (a i))
    obtain ⟨n,b,r,rfl⟩ := k Y i
    exact s.no_commuting (by unfold height;omega) b r
  rintro ⟨R,u⟩
  obtain ⟨n,i,b,r,j⟩ := ((eventually_ge_atTop R).and l).exists
  exact s.no_commuting (by unfold height;omega) b r (u _ j)

lemma imaginary_intrinsic : Intrinsic s.imaginaryFamily := by
  apply s.intrinsic
  · rintro _ ⟨n,b,z,_,h,rfl⟩
    exact s.physical h.fits h.side h.small
  · rintro _ ⟨n,b,z,_,h,rfl⟩
    exact ⟨n,b,_,rfl⟩
  filter_upwards [s.imaginary_rate] with n k
  obtain ⟨b,r,w,u,_⟩ := k
  exact ⟨b,r,u⟩

/-- A single sequence with the three original nonzero couplings fixed. -/
def fixedFamily (b : ℝ) : Family d :=
  {Y | ∃ n : ℕ, (pitch s.g.e.T:ℝ) ≤ height n ∧ Y = s.center n b 0}

lemma fixed_centers (i : |b| ≤ s.ε/2) : s.fixedFamily b ⊆ centers s.g s.ε := by
  rintro _ ⟨n,v,rfl⟩
  exact s.physical v i (by rw [abs_zero];exact (half_pos s.ready.pos).le)

theorem fixed_protected (i : |b| ≤ s.ε/2) :
    Regular (s.fixedFamily b) ∧ Robust (localize (s.fixedFamily b)) ∧ Intrinsic (s.fixedFamily b) := by
  have u := s.fixed_centers i
  obtain ⟨j,k⟩ := protected_family s.ready u
  refine ⟨j,k,s.intrinsic u ?_ ?_⟩
  · rintro _ ⟨n,_,rfl⟩
    exact ⟨n,b,0,rfl⟩
  filter_upwards [s.pitch_eventually] with n h
  exact ⟨b,0,n,h,rfl⟩

theorem original_zeros : OnsiteZeros (s.fixedFamily 0) := by
  intro δ i
  obtain ⟨n,v,h,k⟩ := (s.pitch_eventually.and (s.original_rate.and (s.weak_constant i))).exists
  obtain ⟨V,r,l,_,u,w⟩ := h
  exact ⟨s.original n,⟨n,v,s.original_eq n⟩,V,r,fun x j => (l x j).trans k,u,w⟩

end Construction

theorem intrinsic_counterexamples (hd : 3 ≤ d) :
    (∃ F : Family d, Regular F ∧ Robust (localize F) ∧ Intrinsic F ∧ OnsiteZeros F) ∧
    (∃ F : Family d, Regular F ∧ Robust (localize F) ∧ Intrinsic F ∧ ImaginaryZeros F) := by
  obtain ⟨s⟩ := construct hd
  obtain ⟨u,h,i⟩ := s.fixed_protected (b := 0) (by rw [abs_zero];exact (half_pos s.ready.pos).le)
  exact ⟨⟨_,u,h,i,s.original_zeros⟩,⟨_,s.imaginary_protected.1,s.imaginary_protected.2,
    s.imaginary_intrinsic,s.imaginary⟩⟩

end Gibbs.Open3
