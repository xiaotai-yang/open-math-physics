import JointAreaLaws.Lower.RegisterBound

/-! Conditional averaging on the fibers of a finite map. The number of
classes bounds the trace, even when some classes are empty. -/
noncomputable section
namespace JointAreaLaws.Lower
open Matrix Gibbs Real Finset

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

def bucket (b : X → J) (t : J) := univ.filter fun x => b x = t

def avgProj (b : X → J) : Op X := Matrix.of fun x y =>
  if b y = b x then (↑(bucket b (b x)).card : ℂ)⁻¹ else 0

def residual (b : X → J) := 1 - avgProj b

variable (b : X → J)

omit [DecidableEq X] [Fintype J] in
theorem bucket_pos (x : X) : 0 < (bucket b (b x)).card :=
  card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

omit [DecidableEq X] [Fintype J] in
theorem avg_star : (avgProj b)ᴴ = avgProj b := by
  ext i j
  by_cases h : b i = b j
  · simp [avgProj,h]
  simp [avgProj,h,Ne.symm h]

omit [DecidableEq X] [Fintype J] in
theorem avg_fix (v : X → ℂ) (h : ∀ x y, b x = b y → v x = v y) : avgProj b *ᵥ v = v := by
  funext i
  have ht : (↑(bucket b (b i)).card : ℂ) ≠ 0 := by exact_mod_cast (bucket_pos b i).ne'
  simp only [mulVec,dotProduct,avgProj,of_apply,ite_mul,zero_mul,← sum_filter]
  change (∑ j ∈ bucket b (b i), (↑(bucket b (b i)).card : ℂ)⁻¹ * v j) = v i
  rw [sum_congr rfl (g := fun _ => (↑(bucket b (b i)).card : ℂ)⁻¹ * v i)
    (fun j hj => by rw [h j i (mem_filter.mp hj).2]),sum_const,nsmul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ ht,one_mul]

omit [DecidableEq X] [Fintype J] in
theorem avg_sq : avgProj b * avgProj b = avgProj b := by
  apply mulVec_injective;funext v
  rw [← mulVec_mulVec]
  apply avg_fix
  intro i j h
  simp only [mulVec,dotProduct,avgProj,of_apply,h]

omit [Fintype J] in
theorem res_star : (residual b)ᴴ = residual b := by simp [residual,avg_star]

omit [Fintype J] in
theorem res_sq : residual b * residual b = residual b := by
  rw [residual,Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,avg_sq,sub_self,sub_zero]

omit [Fintype J] in
theorem res_form (v : X → ℂ) : form (residual b) v = mass (residual b *ᵥ v) := by
  rw [← form_gram,res_star,res_sq]

omit [Fintype J] in
theorem res_le (v u : X → ℂ) (h : ∀ x y, b x = b y → u x = u y) :
    form (residual b) v ≤ mass (v-u) := by
  have he : residual b *ᵥ (v-u) = residual b *ᵥ v := by
    rw [mulVec_sub,residual,sub_mulVec,sub_mulVec,one_mulVec,one_mulVec,avg_fix b u h,sub_self,sub_zero]
  rw [res_form,← he,← res_form,residual,form_sub,form_one]
  apply sub_le_self
  rw [show avgProj b = (avgProj b)ᴴ * avgProj b by rw [avg_star,avg_sq],form_gram]
  exact sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq X] in
theorem avg_trace : (avgProj b).trace.re ≤ Fintype.card J := by
  rw [trace,Complex.re_sum,← sum_fiberwise univ b]
  apply le_trans _ (show ∑ _ : J,(1:ℝ) ≤ Fintype.card J by simp)
  apply sum_le_sum
  intro j _
  change (∑ x ∈ bucket b j, (avgProj b x x).re) ≤ 1
  by_cases hj : (bucket b j).card = 0
  · simp [card_eq_zero.mp hj]
  have hp : (↑(bucket b j).card : ℝ) ≠ 0 := by exact_mod_cast hj
  rw [sum_congr rfl (g := fun _ => (↑(bucket b j).card : ℝ)⁻¹)
    (fun x hx => by simp [avgProj,(mem_filter.mp hx).2]),sum_const,nsmul_eq_mul,mul_inv_cancel₀ hp]

end JointAreaLaws.Lower
