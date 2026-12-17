import Gibbs.Open3.Sequence

/-! # Uniform constants for the inverse-logarithmic size of the zero -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Gibbs.Open3
open Slab
variable {d n : ℕ} {ε b r M L A Q Γ : ℝ} {z w : ℂ} {Φ : ℂ → ℂ}

namespace Construction
variable (s : Construction d)

def low := slope s.g.t/2
def high := 6*slope s.g.t
def rateConstant := (1+s.high)*(s.g.α+5)

lemma low_pos : 0 < s.low := half_pos (slope_pos s.g.t_pos s.g.t_lt)
lemma high_pos : 0 < s.high := mul_pos (by norm_num) (slope_pos s.g.t_pos s.g.t_lt)
lemma rate_pos : 0 < s.rateConstant := by
  unfold rateConstant
  exact mul_pos (by linarith [s.high_pos]) (by linarith [s.g.large])

lemma log_pos (n : ℕ) : 0 < log (s.halfWidth n) :=
  (zero_lt_one.trans_le (height_one n)).trans_le (s.width_lower n)

/-- The width of the cube is twice halfWidth. -/
def rate (n : ℕ) (y : ℝ) :=
  s.low / log (s.halfWidth n) ≤ y ∧ y ≤ s.rateConstant / log (s.halfWidth n)

lemma rate_of (v : (pitch s.g.e.T:ℝ) ≤ height n)
    (l : s.low / height n ≤ M) (h : M ≤ (1+s.high) / height n) : s.rate n M := by
  have t := zero_lt_one.trans_le (height_one n)
  refine ⟨(div_le_div_of_nonneg_left s.low_pos.le t (s.width_lower n)).trans l,h.trans ?_⟩
  rw [div_le_div_iff₀ t (s.log_pos n),rateConstant,mul_assoc]
  exact mul_le_mul_of_nonneg_left (s.width_upper v) (by linarith [s.high_pos])

lemma weak_constant (p : 0 < M) : ∀ᶠ n in atTop, s.rateConstant / log (s.halfWidth n) ≤ M := by
  filter_upwards [eventually_small s.rateConstant p] with n k
  exact (div_le_div_of_nonneg_left s.rate_pos.le
    (zero_lt_one.trans_le (height_one n)) (s.width_lower n)).trans k

lemma linear (n : ℕ) (z : ℂ) (h : ‖z‖ < 5) :
    DifferentiableAt ℂ (strength s.g.t) (z / (height n:ℝ)) := by
  have v : 6 ≤ height n := by unfold height;omega
  rw [Complex.ofReal_natCast]
  exact s.g.diff (Tube.scaled v h.le).le

/-- A zero in the chosen chart with controlled side and path fields. -/
structure Hit (s : Construction d) (n : ℕ) (b : ℝ) (z : ℂ) : Prop where
  fits : (pitch s.g.e.T:ℝ) ≤ height n
  side : |b| ≤ s.ε/2
  disk : ‖z‖ < 5
  off : 1 < |z.im|
  zero : s.partitionAt n z b = 0
  lower : s.low / height n ≤ |(pathChange s.g.t (height n) z).im|
  upper : ‖pathChange s.g.t (height n) z‖ ≤ s.high / height n
  weak : s.high / (height n:ℝ) ≤ s.ε/2

lemma hits : ∀ᶠ n in atTop, ∀ b : ℝ, |b| ≤ s.ε/2 → ∀ z : ℂ, ‖z‖ < 5 →
    s.partitionAt n z b = 0 → Hit s n b z := by
  obtain ⟨N,_,a⟩ := coefficient_bounds s.g.t_pos s.g.t_lt
  filter_upwards [s.pitch_eventually,height_grows.eventually (eventually_ge_atTop N),
    eventually_small s.high (half_pos s.ready.pos)] with n u k l
  intro b i z j h
  have y := s.away u (i.trans (by linarith [s.ready.pos])) j.le h
  obtain ⟨p,q⟩ := a _ k _ j.le y
  exact ⟨u,i,j,y,h,p,q,l⟩

lemma zeros : ∀ᶠ n in atTop, ∃ (b : ℝ) (z : ℂ), |b| ≤ 1/height n ∧ s.Hit n b z := by
  filter_upwards [s.pitch_eventually,s.wins (cost s.g.e.K growth),
    eventually_small 1 (half_pos s.ready.pos),s.hits] with n i j k l
  obtain ⟨L,A,Γ,Φ,p,v⟩ := s.compare i j
  obtain ⟨b,z,a,f,y,_⟩ := v.zero s.g.e.Kpos growth_ge (height_one n) p (s.linear n)
  exact ⟨b,z,a,l b (a.trans k) z f y⟩

namespace Hit
variable {s : Construction d} (h : s.Hit n b z)
include h

lemma norm_rate : s.rate n ‖pathChange s.g.t (height n) z‖ :=
  s.rate_of h.fits (h.lower.trans (Complex.abs_im_le_norm _))
    (h.upper.trans (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))

lemma im_rate : s.rate n |(pathChange s.g.t (height n) z).im| :=
  ⟨(div_le_div_of_nonneg_left s.low_pos.le (zero_lt_one.trans_le (height_one n))
    (s.width_lower n)).trans h.lower,(Complex.abs_im_le_norm _).trans h.norm_rate.2⟩

lemma small : |(pathChange s.g.t (height n) z).re| ≤ s.ε/2 :=
  (Complex.abs_re_le_norm _).trans (h.upper.trans h.weak)

lemma pure :
    let w := pathChange s.g.t (height n) z
    Witness (s.center n b w.re) (s.wires n).paths (w.im*Complex.I) :=
  (s.valid h.fits).pure s.ready.pos h.zero

lemma fixed :
    Witness (s.center n b 0) (s.wires n).paths (pathChange s.g.t (height n) z) :=
  (s.valid h.fits).fixed s.ready.pos h.zero

end Hit
end Construction
end Gibbs.Open3
