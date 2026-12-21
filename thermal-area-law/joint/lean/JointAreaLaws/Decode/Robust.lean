import JointAreaLaws.Decode.Continuity
import JointAreaLaws.Plane.Lead

/-! Extensive conditional information for a perturbed collection of
independent leads. Only a relative-entropy error per lead is required. -/
noncomputable section
namespace JointAreaLaws.Decode
open Matrix Gibbs Real Finset Equiv Plane Lower
variable {I A B C : Type} [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem tensor_gibbs [Nonempty A] (I : Type) [Fintype I] [DecidableEq I] (H : Energy A) :
    (tensorHeat I H).gibbs = ensemble (fun _ => H.gibbs) := by
  unfold Energy.gibbs ensemble tensorHeat
  congr 1
  funext b
  change exp (-(∑ i,H.E (b i)))/(tensorHeat I H).Z = ∏ i, exp (-H.E (b i))/H.Z
  rw [tensorHeat_Z]
  simp only [prod_div_distrib,prod_const,card_univ,← sum_neg_distrib,exp_sum]

theorem ensemble_entropy [Nonempty A] {f : I → State A} (h : ∀ i,(f i).Faithful) :
    S (ensemble f) = ∑ i, S (f i) := by
  have eh := entropy_ensemble (ensemble f) f h
  have hf (i : I) : ((row (ensemble f) i).mean ((f i).eval log)).re = -S (f i) := by
    rw [S,neg_neg,← State.log_self,State.mean,row_ensemble];rfl
  simp only [hf,sum_neg_distrib,State.entropy_self] at eh
  linarith

theorem dependence_prod [Nonempty A] {f : I → State A} (h : ∀ i,(f i).Faithful) :
    dependence (ensemble f) = 0 := by
  rw [dependence,ensemble_entropy h,sub_eq_zero]
  exact sum_congr rfl fun i _ => S_congr (row_ensemble _ _)

theorem exact_array [Nonempty A] [Nonempty B] [Nonempty C]
    {f : I → State ((A × B) × C)} (h : ∀ i,(f i).Faithful) :
    conditional ((ensemble f).relabel (array I A B C)) = ∑ i, conditional (f i) := by
  have hf := ensemble_faithful h
  have h₀ := dependence_prod h
  have h₁ := le_antisymm ((front_dep hf).trans_eq h₀) (dependence_nn (front_faithful hf))
  have h₂ := le_antisymm ((back_dep (front_faithful hf)).trans_eq h₁)
    (dependence_nn (back_faithful (front_faithful hf)))
  have ht : (orientEach (ensemble f)).Faithful := fun _ => hf _
  have he : dependence (orientEach (ensemble f)) = dependence (ensemble f) := dependence_relabel _ _
  have h₃ := le_antisymm ((back_dep ht).trans_eq (he.trans h₀)) (dependence_nn (back_faithful ht))
  rw [conditional_exact,h₁,h₂,h₃,h₀,sub_zero,sub_zero,add_zero,add_zero]
  apply sum_congr rfl
  intro i _
  have e := row_ensemble f i
  have hl : (left (row (ensemble f) i)).mat = (left (f i)).mat := by rw [left_mat,e,left_mat]
  unfold conditional
  rw [S_congr (show (right (left (row (ensemble f) i))).mat = (right (left (f i))).mat by
    rw [right_mat,hl,right_mat]),S_congr hl,S_congr e,S_congr (show (right (orient (row (ensemble f) i))).mat =
    (right (orient (f i))).mat by simp only [right_mat,orient,State.relabel_mat,e])]

theorem many_rows [Nonempty B] [Nonempty C]
    {f : I → State ((Bool × B) × C)} (hf : ∀ i,(f i).Faithful)
    {ρ : State (I → ((Bool × B) × C))} (hp : ρ.Faithful)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    (∑ i, conditional (f i)) - (Fintype.card I * (16*a) + 4*ρ.entropy (ensemble f)/a^4) ≤
      conditional (ρ.relabel (array I Bool B C)) := by
  have h := sum_le_sum (s := univ) fun i _ =>
    bit_cmi (row_faithful hp i) (hf i) ha ha'
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_div,← mul_sum] at h
  have ht : dependence ρ ≤ 4*dependence ρ / a^4 := by
    rw [le_div_iff₀ (by positivity)]
    have hu : a^4 ≤ 1 := pow_le_one₀ ha.le ha'
    nlinarith [dependence_nn hp]
  rw [entropy_split _ _ hf,mul_add,add_div]
  linarith [conditional_rows ρ hp]

theorem many_leads {m k : ℕ} {t a : ℝ}
    {ρ : State (I → Lead m)} (hp : ρ.Faithful) (hm : m = 4*k)
    (ht : 0 < t) (ha : 0 < a) (ha' : a ≤ 1) :
    (Fintype.card I:ℝ) * (signal (m+1) t ^ 6 / 8388608 - 16*a) -
      4*ρ.entropy (tensorHeat I (lead m t)).gibbs / a^4 ≤
      conditional (ρ.relabel (array I Bool (Mid m) Bool)) := by
  rw [tensor_gibbs]
  apply le_trans _ (many_rows (fun _ => (lead m t).faithful) hp ha ha')
  rw [sum_const,card_univ,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (lead_information _ ht hm) (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

end JointAreaLaws.Decode
