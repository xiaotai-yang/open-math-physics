import Gibbs.Open3.LogScale

/-! # A purely imaginary onsite zero on the vertical paths alone -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Gibbs.Open3
open Slab
variable {d n : ℕ} {ε b r M L A Q Γ : ℝ} {z w : ℂ} {Φ : ℂ → ℂ}

namespace Construction
variable (s : Construction d)

/-- All centers obtained by absorbing the real parts of the certified zeros. -/
def imaginaryFamily : Family d :=
  {Y | ∃ (n : ℕ) (b : ℝ) (z : ℂ), |b| ≤ 1/height n ∧ s.Hit n b z ∧
    Y = s.center n b (pathChange s.g.t (height n) z).re}

lemma imaginary_protected :
    Regular s.imaginaryFamily ∧ Robust (localize s.imaginaryFamily) := by
  apply protected_family s.ready
  rintro _ ⟨n,b,z,_,h,rfl⟩
  exact s.physical h.fits h.side h.small

theorem imaginary_rate :
    ∀ᶠ n in atTop, ∃ (b r : ℝ) (w : ℂ),
      s.center n b r ∈ s.imaginaryFamily ∧
      |b| ≤ 1/height n ∧ |r| ≤ s.high/height n ∧
      Witness (s.center n b r) (s.wires n).paths w ∧ w.re = 0 ∧ s.rate n ‖w‖ := by
  filter_upwards [s.zeros] with n j
  obtain ⟨b,z,i,h⟩ := j
  let u := pathChange s.g.t (height n) z
  refine ⟨b,u.re,u.im*Complex.I,⟨n,b,z,i,h,rfl⟩,i,(Complex.abs_re_le_norm _).trans h.upper,
    h.pure,by simp,?_⟩
  rw [norm_imag]
  exact h.im_rate

theorem imaginary : ImaginaryZeros s.imaginaryFamily := by
  intro δ i
  obtain ⟨n,j,h⟩ := (s.imaginary_rate.and (s.weak_constant i)).exists
  obtain ⟨b,r,w,u,_,_,v,t,k⟩ := j
  exact ⟨_,u,_,w,v,k.2.trans h,t⟩

theorem original_rate :
    ∀ᶠ n in atTop, ∃ V : Interaction d,
      RangeOn (s.original n).sites V 0 ∧
      Incident (s.original n).sites V (s.rateConstant / log (s.halfWidth n)) ∧
      (∀ J, Incident (s.original n).sites V J → s.low / log (s.halfWidth n) ≤ J) ∧
      partition ((s.original n).energy.mat + total (s.original n).sites V) = 0 ∧
      ¬ Commute (s.original n).energy.mat (total (s.original n).sites V) := by
  filter_upwards [s.zeros] with n j
  obtain ⟨b,z,i,h⟩ := j
  let P := s.wires n
  let V := P.W s.g.t (height n) z b
  have u := (s.arrangement n).trans (c := s.g) s.ready.pos
  refine ⟨V,field_range,?_,?_,h.zero,u.at_zero h.zero⟩
  · have t := (s.rate_of (n := n) (M := (1+s.high)/height n) h.fits
      (h.lower.trans ((Complex.abs_im_le_norm _).trans (h.upper.trans
        (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))))) le_rfl).2
    apply Paths.W_incident
    · rw [Complex.norm_real,Real.norm_eq_abs]
      exact i.trans ((div_le_div_of_nonneg_right (by linarith [s.high_pos])
        (Nat.cast_nonneg _)).trans t)
    simpa only [pathChange,norm_neg] using h.norm_rate.2
  intro J k
  obtain ⟨x,i⟩ := h.fixed.active
  have p := field_lower k (P.paths_sub i) (s.witness_sites n i)
  rw [Paths.change,if_neg (disjoint_right.mp P.disjoint i),if_pos i] at p
  exact h.norm_rate.1.trans p

end Construction

theorem imaginary_counterexample (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ Robust (localize F) ∧ ImaginaryZeros F := by
  obtain ⟨s⟩ := construct hd
  exact ⟨s.imaginaryFamily,s.imaginary_protected.1,s.imaginary_protected.2,s.imaginary⟩

end Gibbs.Open3
