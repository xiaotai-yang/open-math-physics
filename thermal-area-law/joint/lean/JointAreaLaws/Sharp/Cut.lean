import JointAreaLaws.Sharp.Rates

/-! A rank bound for a complex quarter power in the physical cut with a small projective residual. -/
noncomputable section
namespace JointAreaLaws
open Real Finset Gibbs Matrix CkgGap
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Sharp
open Box
variable {D d R u j : ℕ} {Λ : Box D d} {z : ℂ} {b x : ℝ}

def base (D d R : ℕ) :=
  100 + 2*geometryCost D R*log (max d 1:ℕ) + 2*geometryCost D R*siteCost D d R

theorem base_ge (D d R : ℕ) : 100 ≤ base D d R := by
  have hl := log_nonneg (show (1:ℝ) ≤ (max d 1 : ℕ) by exact_mod_cast le_max_right _ _)
  unfold base geometryCost siteCost
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem base_pos (D d R : ℕ) : 0 < base D d R := lt_of_lt_of_le (by norm_num) (base_ge _ _ _)

theorem base_bounds (D d R : ℕ) (hd : 1 ≤ d) :
    2*geometryCost D R*log d ≤ base D d R ∧
    2*geometryCost D R*siteCost D d R ≤ base D d R := by
  have he : 0 ≤ 2*geometryCost D R*log d :=
    mul_nonneg (by unfold geometryCost;positivity) (log_nonneg (by exact_mod_cast hd))
  have hs : 0 ≤ 2*geometryCost D R*siteCost D d R := by unfold geometryCost siteCost;positivity
  rw [base,max_eq_left hd];constructor <;> linarith

theorem sparse_cut (H : Λ.Local R b) {A : Λ.Region} (ha : Λ.boundary A ≤ 1)
    (hr : 1 ≤ R) (hb : 0 < b) (hz : z.re = 1/4) (h : Depth u j b x z) :
    ∃ r : ℕ,(r:ℝ) ≤ exp (23 * base D d R * u) ∧
      Sparse 4 (Λ.across A (cp H.σ z)) r (exp (-x)) := by
  have hu := h.u_pos
  have hp : 0 < z.re := by linarith
  have hq : z.re < 1 := by linarith
  obtain ⟨P,hl,hm⟩ := Λ.smooth_zones A (by omega : 0 < 2*u) hr
  have hc := P.layer_cost H Λ.size_pos hb.le hl (P.errors A) (P.touches A (by positivity) hl)
  rw [P.errors_card] at hc
  let C := base D d R
  have h100 : 100 ≤ C := base_ge _ _ _
  have h₁ : (P.mistakes A:ℝ) ≤ 2*geometryCost D R*u := by
    apply hm.trans
    push_cast
    have he : 0 ≤ geometryCost D R := by unfold geometryCost;positivity
    apply (mul_le_of_le_one_right (by positivity) (by exact_mod_cast ha : (Λ.boundary A:ℝ) ≤ 1)).trans_eq
    ring
  have hd : (1:ℝ) ≤ d := by exact_mod_cast Λ.size_pos
  have hd' : 0 < (d:ℝ) := by linarith
  have hlog : 0 ≤ log (d:ℝ) := log_nonneg hd
  obtain ⟨hL,hB⟩ := base_bounds D d R Λ.size_pos
  have hD : (d:ℝ)^P.mistakes A ≤ exp (C*u) := by
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    exact (mul_le_mul_of_nonneg_right h₁ hlog).trans
      ((mul_right_comm _ _ _).trans_le (mul_le_mul_of_nonneg_right hL (by positivity)))
  have hbad : (Fintype.card (P.Bad A):ℝ) ≤ exp (C*u) :=
    le_trans (by exact_mod_cast P.bad_card A) hD
  have hlayer : log (Fintype.card (Layer P.slabs)) ≤ C*u :=
    (log_le_iff_le_exp (by positivity)).mpr (le_trans (by exact_mod_cast P.layer_card A) hD)
  have hc' : 0 ≤ siteCost D d R := by unfold siteCost;positivity
  have hcost : siteCost D d R * ((P.mistakes A:ℝ)*b) ≤ C*u*b := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ hb.le) hc').trans ?_
    exact le_trans (le_of_eq (by ring : _ = (2*geometryCost D R*siteCost D d R)*u*b))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by positivity)) hb.le)
  have hf (a c : Layer P.slabs) := hc.thin h.pos h.le rfl hp hq
    (V := target u C x) (r := budget u C) (fun _ hn => h.cut hn h100 hcost hz) a c
  simp only [Energy.relabel_gibbs,cp_relabel] at hf
  refine ⟨_,budget_count h100 hu hbad,?_⟩
  rw [show (4:ℝ) = 1/z.re by rw [hz];norm_num]
  exact (P.sparse A _ hp hq.le hf).mono le_rfl (h.remainder h100 hcost hbad (by positivity) hlayer hz)

end Sharp

end JointAreaLaws
