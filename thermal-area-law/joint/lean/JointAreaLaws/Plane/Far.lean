import JointAreaLaws.Plane.Straight

/-! A nearest-neighbor square example at every distance. When the
distance exceeds a fixed multiple of b log b, its exponential lower
bound also absorbs the full area prefactor of Theorem 3(ii). -/
noncomputable section
namespace JointAreaLaws

open Gibbs Real Finset

namespace Box
variable {D d : ℕ} {Λ : Box D d} {ρ σ : State Λ.Config}

theorem cmi_congr (he : ρ.mat = σ.mat) (A C : Λ.Region) : Λ.cmi ρ A C = Λ.cmi σ A C := by
  have h (P : Λ.Region) : Λ.regionEntropy ρ P = Λ.regionEntropy σ P := by
    apply S_congr
    simp only [onCut,left_mat,State.relabel_mat,he]
  rw [cmi,cmi,h,h,h,S_congr he]

theorem Gap.disjoint {A C : Λ.Region} {r : ℕ} (h : Λ.Gap A C r) (hr : 1 ≤ r) :
    Disjoint A C := by
  apply disjoint_left.mpr
  intro z hz ht
  have he := h.2 z hz z ht
  simp [distance,Nat.dist] at he
  omega

end Box

namespace Plane

def constant := exp (-(18*π)) / 8388608

theorem constant_pos : 0 < constant := by unfold constant;positivity

theorem lead_rate {t : ℝ} (ht : 0 < t) {r : ℕ} (hr : 1 ≤ r) :
    constant * exp (-(30*π)*r/t) ≤ signal (4*r+1) t ^ 6 / 8388608 := by
  rw [constant,signal,div_mul_eq_mul_div,← exp_add,← exp_nat_mul]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [exp_le_exp]
  push_cast
  field_simp
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  nlinarith [pi_pos]

theorem single_square {b : ℝ} (hb : 1 ≤ b) {r : ℕ} (hr : 1 ≤ r) :
    ∃ (Λ : Box 2 2) (H : Λ.Local 1 b) (A Z : Λ.Region),
      Λ.Square A ∧ √b ≤ Λ.boundary A ∧ (Λ.boundary A : ℝ) ≤ 6*√b ∧
      Disjoint A Z ∧ Λ.Gap A Z r ∧ constant * exp (-(30*π)*r/b) ≤ Λ.cmi H.σ A Z := by
  let s := ⌊√b⌋₊+1
  let m := 4*r
  have hs : 1 ≤ s := Nat.succ_pos _
  have hm : r ≤ m+1 := by unfold m;omega
  have ht := tower_gap hs hm
  have hd := ht.disjoint hr
  let L := straight s m
  let A := base s m
  let Z := target s m r hm
  have hw : s < L.box.side 0 := Nat.lt_succ_self _
  have hh : s < L.box.side 1 := by change s < s+m+1;omega
  have hc : L.box.boundary A = 2*(s+1) := Box.corner_boundary hw hh
  obtain ⟨H,hH⟩ := embed_lead L (track_inj _ _) (track_step s m) hb
  refine ⟨L.box,H,A,Z,Box.corner_square hw hh,?_,?_,hd,ht,?_⟩
  · rw [hc]
    have he : √b < (s:ℝ) := by unfold s;push_cast; exact Nat.lt_floor_add_one _
    push_cast;linarith [sqrt_nonneg b]
  · rw [hc]
    have he : (s:ℝ) ≤ √b + 1 := by
      unfold s;push_cast; exact add_le_add_left (Nat.floor_le (sqrt_nonneg _)) _
    push_cast;linarith [one_le_sqrt.mpr hb]
  · have hM := path_matches L A Z hd (base_track _ _) (target_track _ _ _ _)
    rw [Box.cmi_congr hH,cmi_transport _ _ hM]
    exact (lead_rate (by linarith : 0 < b) hr).trans (lead_information _ (by linarith) (k := r) rfl)

theorem absorb_area {b p ζ : ℝ} {a r : ℕ} (hb : 1 ≤ b) (hp : 0 ≤ p) (hz : 0 < ζ)
    (hr : ζ*b*log b ≤ r) (ha : (a:ℝ) ≤ 6*√b) :
    planeRate b (constant/6) (30*π+1/ζ) p a r ≤ constant * exp (-(30*π)*r/b) := by
  have h₀ : 0 < b := by linarith
  have he : b*exp (-((r:ℝ)/(ζ*b))) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _),← log_le_iff_le_exp h₀,
      le_div_iff₀' (by positivity)]
    exact hr
  have hc := constant_pos
  have hlog : 1 ≤ log (2+b) := by
    have he := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (6/5:ℝ)⁻¹)
    rw [log_inv] at he
    apply le_trans _ (log_le_log (by norm_num : 0 < (6/5:ℝ)^6) (by linarith : (6/5:ℝ)^6 ≤ 2+b))
    rw [log_pow];norm_num at *;linarith
  have h₁ : constant/6*a*√b / (log (2+b))^p ≤ constant*b := by
    refine (div_le_self (by positivity) (one_le_rpow hlog hp)).trans ?_
    rw [← sq_sqrt h₀.le]
    rw [sqrt_sq (sqrt_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_left ha (mul_nonneg hc.le (sqrt_nonneg b))]
  rw [planeRate,show -(30*π+1/ζ)*r/b = -(30*π)*r/b + -(r/(ζ*b)) by field_simp;ring,
    exp_add,← mul_assoc,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans
    (by rw [mul_assoc];exact mul_le_of_le_one_right hc.le he)

theorem far_plane {b p ζ : ℝ} (hb : 1 ≤ b) (hp : 0 ≤ p) (hz : 0 < ζ)
    {r : ℕ} (hr : 1 ≤ r) (h : ζ*b*log b ≤ r) :
    PlaneExample 2 b (constant/6) (30*π+1/ζ) p 1 6 r := by
  obtain ⟨Λ,H,A,Z,hs,hl,hu,hd,hg,hi⟩ := single_square hb hr
  exact ⟨Λ,H,A,Z,hs,by simpa using hl,hu,hd,hg,(absorb_area hb hp hz h hu).trans hi⟩

end Plane
end JointAreaLaws
