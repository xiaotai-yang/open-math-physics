import JointAreaLaws.Lower.ClockHeat
import JointAreaLaws.Lower.ProductForms

/-!
Zero-extension embeds the legal sector in the full product of the
decoded registers and the individual clock spaces. At fixed environment
the resulting vector is supported on precisely the allowed sector.
-/
noncomputable section
namespace JointAreaLaws.Lower
open Gibbs Real Matrix Finset

theorem form_sqrt {X : Type} [Fintype X] (M : Op X) (v : X → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    form M ((√t:ℂ) • v) = t*form M v := by
  rw [form,star_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    Complex.star_def,Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,← sq,
    Real.sq_sqrt ht,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

@[simp] theorem form_empty {X : Type} [Fintype X] (M : Op X) : form M 0 = 0 := by simp [form]

namespace Tape
variable {m n : ℕ} [NeZero m] (v : Space m n → ℂ)

abbrev Extended (m n : ℕ) := World m n × Data m n

def expand (v : Space m n → ℂ) (p : Extended m n) := if Legal p.1 then lookup v p.1 p.2 else 0

theorem expand_legal (x : World m n) (hx : Legal x) (e : Fin n) (d : Data m n) :
    (fun c => expand v (Function.update x e c,d)) =
      (√(outside x e) : ℂ) • weighted (access x e) (fiber (amplitudes v) x e) d := by
  funext c
  simp only [expand,hx.update,Pi.smul_apply,smul_eq_mul,weighted,fiber]
  split
  · rw [amplitudes_spec,wt_update,sqrt_mul (outside_pos _ _).le,
      Complex.ofReal_mul,mul_assoc]
  · rw [mul_zero]

theorem expand_zero (x : World m n) (hx : ¬Legal x) (e : Fin n) (he : x e = idle) (d : Data m n) :
    (fun c => expand v (Function.update x e c,d)) = 0 := by
  funext c
  have h : ¬Legal (Function.update x e c) := fun ht => hx (by
    have h' := ht.clear e
    rw [cleared,Function.update_idem,← he,Function.update_eq_self] at h'
    exact h')
  simp [expand,h]

theorem clock_form (e : Fin n) :
    (∑ d,form (oneFactor e (clockHeat m).mat) (fun x => expand v (x,d))) ≤
      4800*m*cube m * localEnergy (amplitudes v) action e := by
  simp_rw [factor_form _ _ idle]
  rw [sum_comm, localEnergy,mul_sum]
  have ht : frames m e ⊆ univ.filter (fun x : World m n => x e = idle) :=
    fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  apply le_trans (le_of_eq (sum_subset ht ?_).symm)
  · apply sum_le_sum
    intro x hx
    have hl := (legal_iff _).mp (mem_filter.mp hx).1
    simp only [expand_legal v x hl,form_sqrt _ _ (outside_pos _ _).le,← mul_sum]
    rw [mul_left_comm (4800*m*cube m)]
    exact mul_le_mul_of_nonneg_left (clock_cost _ _ e) (outside_pos _ _).le
  · intro x hx hn
    have he := (mem_filter.mp hx).2
    have hl : ¬Legal x := fun h => hn (mem_filter.mpr ⟨(legal_iff _).mpr h,he⟩)
    simp only [expand_zero v x hl e he,form_empty,sum_const_zero]

theorem clocks_form :
    (∑ d,form (tensorHeat (Fin n) (clockHeat m)).mat (fun x => expand v (x,d))) ≤
      57600*m*cube m * form (ham m n) v := by
  simp only [tensorHeat_mat,form_sum]
  rw [sum_comm]
  refine (sum_le_sum fun i _ => clock_form v i).trans ?_
  rw [← mul_sum]
  have he := mul_le_mul_of_nonneg_left (dirichlet_bound v)
    (show 0 ≤ 4800*m*cube m from by have := cube_pos m;positivity)
  unfold dirichlet at he
  linarith

theorem registers_form (R : Energy (Data m n)) :
    ∑ x,form R.mat (fun d => expand v (x,d)) = ∑ x ∈ legal m n,form R.mat (lookup v x) := by
  unfold legal
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : Legal x
  · simp [expand,h]
  simp only [expand,if_neg h]
  exact form_empty _

end Tape
end JointAreaLaws.Lower
