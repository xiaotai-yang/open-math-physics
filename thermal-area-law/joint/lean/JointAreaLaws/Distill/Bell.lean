import JointAreaLaws.Distill.Characters
import JointAreaLaws.Distill.Protocol

/-! Bell coordinates. The probability weights here include the mass of
the input branch. No dephasing or Bell measurement is part of the protocol. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Wave (I : Type) := Vec (Str I) (Str I)
def prob (v : Wave I) (e : Label I) := ‖br (bell e) v‖^2 / (size I:ℝ)
def piece (v : Wave I) (e : Label I) := (br (bell e) v / (size I:ℂ)) • bell e

theorem prob_nn (v : Wave I) (e : Label I) : 0 ≤ prob v e := by
  unfold prob; positivity

theorem reconstruct (v : Wave I) : ∑ e,piece v e = v := by
  have hd : (size I:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  funext z
  simp only [piece,sum_apply,Pi.smul_apply,smul_eq_mul,br,bell_star,
    div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul]
  rw [div_eq_iff hd,sum_comm]
  have h (w) : (∑ e,bell e w * v w * bell e z) = (if w=z then (size I:ℂ) else 0) * v w := by
    simp_rw [mul_right_comm _ (v w),← Finset.sum_mul,bell_resolve]
  simp_rw [h]
  simp [mul_comm]

theorem piece_br (v : Wave I) (e : Label I) (s : Finset (Label I)) :
    br (bell e) (∑ t ∈ s,piece v t) = if e ∈ s then br (bell e) v else 0 := by
  rw [br_sum]
  simp [piece,br_scale,bell_orth,mul_ite]

theorem prob_sum (v : Wave I) : ∑ e,prob v e = mass v := by
  have h (e) : br v (piece v e) = (prob v e:ℂ) := by
    rw [piece,br_scale,← br_star (bell e) v,div_mul_eq_mul_div,mul_comm (br _ _),
      Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
    simp [prob]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,← br_self]
  simp_rw [← h]
  rw [← br_sum,reconstruct]

theorem piece_mass (v : Wave I) (s : Finset (Label I)) :
    mass (∑ e ∈ s,piece v e) = ∑ e ∈ s,prob v e := by
  rw [← prob_sum,← sum_filter_of_ne (s := univ) (p := fun e => e ∈ s)]
  · rw [filter_mem_eq_inter,univ_inter]
    exact sum_congr rfl fun i hi => by rw [prob,piece_br,if_pos hi];rfl
  intro e _ he
  by_contra h
  exact he (by simp [prob,piece_br,h])

/-- The protocol corrects each listed Bell basis state exactly. -/
def Corrects (O : Type) [Fintype O] [DecidableEq O] (good : Label I → Prop) : Prop :=
  ∃ f : Wave I → ℝ,LOCC O f ∧ ∀ e,good e → f (bell e) = 0

theorem Corrects.mono {O : Type} [Fintype O] [DecidableEq O] {g h : Label I → Prop}
    (hc : Corrects O g) (h' : ∀ e, h e → g e) : Corrects O h := by
  obtain ⟨f,hf,he⟩ := hc
  exact ⟨f,hf,fun e p => he e (h' e p)⟩

theorem Corrects.risk {O : Type} [Fintype O] [DecidableEq O] [Nonempty O]
    {g : Label I → Prop} [DecidablePred g] (hc : Corrects O g) :
    ∃ f : Wave I → ℝ, LOCC O f ∧ ∀ v,f v ≤ ∑ e,if g e then 0 else prob v e := by
  obtain ⟨f,hf,he⟩ := hc
  refine ⟨f,hf,?_⟩
  intro v
  let s := univ.filter g
  have h : (∑ i ∈ sᶜ,piece v i) + ∑ i ∈ s,piece v i = v := by
    rw [add_comm,sum_add_sum_compl,reconstruct]
  have ha := hf.erase_sum (∑ i ∈ sᶜ,piece v i) s (piece v)
    (fun i hi => hf.scaled _ _ (he i (mem_filter.mp hi).2))
  rw [h] at ha
  rw [ha]
  refine (hf.le _).trans_eq ?_
  rw [piece_mass,show (sᶜ : Finset (Label I)) = univ.filter (fun e => ¬g e) by ext; simp [s],
    sum_filter]
  simp

end JointAreaLaws.Distill
