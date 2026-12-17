import Gibbs.Open3.Generic

/-! # One real side coefficient shared by every cube of the family -/
noncomputable section
open Real Metric Filter MeasureTheory
open scoped ENNReal Classical
namespace Gibbs.Open3
variable {d n : ℕ} {K A L Γ B m c b ρ : ℝ} {E : Set ℝ} {F : ℂ → ℂ → ℂ}

open Interpolation Slab
namespace Construction
variable (s : Construction d)


/-- The field is common to all marked paths in a given cube. The constants
in the two rate estimates are independent even of the side coefficient. -/
def FixedRate (b : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ w : ℂ, Witness (s.center n b 0) (s.wires n).paths w ∧
    s.rate n ‖w‖ ∧ s.rate n |w.im|

lemma fixed_rate (h : ∀ᶠ n in atTop, ∃ z : ℂ, s.Hit n b z) : s.FixedRate b := by
  filter_upwards [h] with n i
  obtain ⟨z,j⟩ := i
  exact ⟨_,j.fixed,j.norm_rate,j.im_rate⟩

lemma fixed_common (h : s.FixedRate b) : CommonZeros (s.fixedFamily b) := by
  intro δ i
  obtain ⟨n,v,j,k⟩ := (s.pitch_eventually.and (h.and (s.weak_constant i))).exists
  obtain ⟨w,u,p,_⟩ := j
  exact ⟨_,⟨n,v,rfl⟩,_,w,u,p.2.trans k⟩

def radius := min (1/4) (s.ε/2)

lemma radius_pos : 0 < s.radius := lt_min (by norm_num) (half_pos s.ready.pos)

structure FixedSide (s : Construction d) (b : ℝ) : Prop where
  regular : Regular (s.fixedFamily b)
  robust : Robust (localize (s.fixedFamily b))
  intrinsic : Intrinsic (s.fixedFamily b)
  zeros : CommonZeros (s.fixedFamily b)
  bounds : s.FixedRate b

theorem generic : ∀ᵐ b : ℝ, |b| ≤ s.radius → s.FixedSide b := by
  have k : s.radius ≤ s.ε/2 := min_le_right _ _
  filter_upwards [s.generic_hits (min_le_left _ _) k] with b t
  intro i
  obtain ⟨r,u,n⟩ := s.fixed_protected (i.trans k)
  have v := s.fixed_rate (t i)
  exact ⟨r,u,n,s.fixed_common v,v⟩

theorem positive_fixed : ∃ b ∈ Set.Ioo 0 s.radius, s.FixedSide b := by
  by_contra! h
  have q : Set.Ioo 0 s.radius ⊆ {b : ℝ | ¬ (|b| ≤ s.radius → s.FixedSide b)} := by
    intro b i j
    exact h b i (j (by rw [abs_of_pos i.1];exact i.2.le))
  have a := measure_mono_null q (ae_iff.mp s.generic)
  rw [Real.volume_Ioo,sub_zero] at a
  exact (ENNReal.ofReal_pos.mpr s.radius_pos).ne' a

end Construction

theorem generic_counterexamples (hd : 3 ≤ d) :
    ∃ s : Construction d, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᵐ b : ℝ, |b| ≤ ρ → s.FixedSide b := by
  obtain ⟨s⟩ := construct hd
  exact ⟨s,s.radius,s.radius_pos,s.generic⟩

theorem fixed_counterexample (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ Robust (localize F) ∧ Intrinsic F ∧ CommonZeros F := by
  obtain ⟨s⟩ := construct hd
  obtain ⟨b,_,i⟩ := s.positive_fixed
  exact ⟨_,i.regular,i.robust,i.intrinsic,i.zeros⟩

end Gibbs.Open3
