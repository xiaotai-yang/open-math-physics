import ThermalSeparability.Repetition.Gap
import ThermalSeparability.Separable.Tests

/-!
# Conditional information controls all PPT tests

The information increase is I(UE:FV) - I(E:F). No dimension appears
in the constant. The two memories need not be initially uncorrelated.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Transfer Repetition Filter
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

def infoConstant := 1 + exp 1 + 2 * √160

theorem infoConstant_pos : 0 < infoConstant := by unfold infoConstant; positivity

theorem cube_estimate {x δ : ℝ} (hx : x ≤ 2)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → t*x ≤ δ + exp 1*t^2 + 2*t*√(160*t)) :
    0 ≤ δ ∧ x ≤ infoConstant * δ ^ (1/3 : ℝ) := by
  have hd : 0 ≤ δ := by
    let f := fun t : ℝ => t*x-(exp 1*t^2+2*t*√(160*t))
    have hc : Continuous f := by unfold f; fun_prop
    have ht : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      simpa [f] using ((hc.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht ht'
    unfold f
    linarith [h t ht ht'.le]
  refine ⟨hd,?_⟩
  have hK := infoConstant_pos
  rcases le_or_gt x 0 with he|he
  · exact he.trans (by positivity)
  let s := x/infoConstant
  have hs : 0 < s := div_pos he hK
  have h₁ : s ≤ 1 := (div_le_one hK).mpr
    (hx.trans (by unfold infoConstant;linarith [add_one_le_exp 1,sqrt_nonneg 160]))
  have h₂ := h (s^2) (by positivity) (pow_le_one₀ hs.le h₁)
  rw [sqrt_mul (by norm_num : 0 ≤ (160:ℝ)),sqrt_sq hs.le] at h₂
  have hx' : x = infoConstant*s := (mul_div_cancel₀ x hK.ne').symm
  rw [hx'] at h₂ ⊢
  have h₃ : s^3 ≤ δ := by
    have h₄ := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ infoConstant-exp 1*s-2*√160 by
      unfold infoConstant
      nlinarith [exp_pos 1,sqrt_nonneg 160]) (pow_nonneg hs.le 3)
    linarith only [h₂,h₄]
  apply mul_le_mul_of_nonneg_left _ hK.le
  rw [show (1/3 : ℝ) = (↑(3:ℕ):ℝ)⁻¹ by norm_num]
  exact (pow_rpow_inv_natCast hs.le (by decide : (3:ℕ) ≠ 0)).symm.trans_le
    (rpow_le_rpow (by positivity) h₃ (by positivity))

variable {U V E F : Type}
  [Fintype U] [Fintype V] [Fintype E] [Fintype F]
  [DecidableEq U] [DecidableEq V] [DecidableEq E] [DecidableEq F]

theorem gap_all (ρ : State ((U × E) × (V × F))) {M : Op (U × V)}
    (hm : Admissible M) {h : ℝ} (hh : productBound M h)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    t * (((left (regroup ρ)).mean M).re - h) ≤ delta ρ + exp 1*t^2 + 2*t*√(160*t) := by
  letI : Nonempty U := (nonempty_state ρ).map (fun i => i.1.1)
  letI : Nonempty V := (nonempty_state ρ).map (fun i => i.2.1)
  letI : Nonempty E := (nonempty_state ρ).map (fun i => i.1.2)
  letI : Nonempty F := (nonempty_state ρ).map (fun i => i.2.2)
  have eq (n : ℕ) : (regroup (regular ρ n)).mat = (regular (regroup ρ) n).mat :=
    regular_rename ρ _ n
  have el (n : ℕ) : (left (regroup (regular ρ n))).mat =
      (regular (left (regroup ρ)) n).mat := by
    rw [←regular_left,left_mat,eq,left_mat]
  have er (n : ℕ) : (right (regroup (regular ρ n))).mat =
      (regular (right (regroup ρ)) n).mat := by
    rw [←regular_right,right_mat,eq,right_mat]
  have hl := ((regular_mean (left (regroup ρ)) M).sub_const h).const_mul t
  have hr := (((regular_info ρ).sub (regular_info (right (regroup ρ)))).add_const
    (exp 1*t^2)).add_const (2*t*√(160*t))
  apply le_of_tendsto_of_tendsto hl hr
  apply Eventually.of_forall
  intro n
  have ha := gap_faithful (regular_faithful ρ n) hm hh ht ht'
  rw [State.mean,el,delta,mi_congr (er n)] at ha
  exact ha

theorem estimate_increase (ρ : State ((U × E) × (V × F))) :
    PPTApprox (left (regroup ρ)) (infoConstant * delta ρ ^ (1/3:ℝ)) := by
  apply upper_from_products
  intro M hm h hh
  exact (cube_estimate (upper_two hm hh) (fun _ ht ht' => gap_all ρ hm hh ht ht')).2

def orderLabs (ρ : State ((U × E) × (F × V))) :=
  ρ.relabel ((Equiv.refl (U × E)).prodCongr (Equiv.prodComm V F))

theorem order_delta (ρ : State ((U × E) × (F × V))) :
    delta (orderLabs ρ) = increase ρ := by
  have he : (regroup (orderLabs ρ)).mat = (ρ.relabel (groupPairs U E F V)).mat := by
    simp only [regroup,orderLabs,State.relabel_mat]; rfl
  have hr : (right (regroup (orderLabs ρ))).mat =
      (right (ρ.relabel (groupPairs U E F V))).mat := by rw [right_mat,he,right_mat]
  exact congrArg₂ (·-·) (onRight_info _ _) (mi_congr hr)

theorem order_outputs (ρ : State ((U × E) × (F × V))) :
    (left (regroup (orderLabs ρ))).mat =
      (left (ρ.relabel (groupPairs U E F V))).mat := by
  simp only [left_mat,regroup,orderLabs,State.relabel_mat]; rfl

/-- Lemma 4 for arbitrary extensions, with an explicit numerical constant. -/
theorem information_increase : InformationIncreaseLaw := by
  refine ⟨infoConstant,infoConstant_pos,?_⟩
  intro U E F V _ _ _ _ _ _ _ _ ρ
  have h := estimate_increase (orderLabs ρ)
  unfold PPTApprox at h
  rw [order_delta,order_outputs] at h
  exact h

end ThermalSeparability
