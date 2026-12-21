import JointAreaLaws.Process.Price

/-! Adding a fixed set of faults is injective on the disjoint branches. This controls the sum of squared errors even after conditioning on a marked site. -/
noncomputable section
namespace JointAreaLaws.Process
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {I J : Type} [DecidableEq I] [Fintype I]
    {R : Finset (Finset I)} {a μ d : ℝ}

def Upward (R : Finset (Finset I)) := ∀ F ∈ R,∀ S, F ∪ S ∈ R

theorem weighted_square (s : Finset J) (b c : J → ℝ) (hb : ∀ i ∈ s,0 ≤ b i) :
    (∑ i ∈ s,b i*c i)^2 ≤ (∑ i ∈ s,b i)*∑ i ∈ s,b i*(c i)^2 := by
  have hd := sum_mul_sq_le_sq_mul_sq s (fun i => √(b i)) (fun i => √(b i)*c i)
  simp only [mul_pow,← mul_assoc,← sq] at hd
  have he (f : J → ℝ) : ∑ i ∈ s, (√(b i))^2*f i = ∑ i ∈ s, b i*f i :=
    sum_congr rfl fun i hi => by rw [sq_sqrt (hb i hi)]
  rw [he,he,show ∑ i ∈ s,(√(b i))^2 = ∑ i ∈ s,b i from
    sum_congr rfl fun i hi => sq_sqrt (hb i hi)] at hd
  exact hd

omit [Fintype I] in
theorem disjoint_sum (hR : Upward R) (V : Finset I → ℝ) (S : Finset I) :
    ∑ F ∈ R,(if Disjoint F S then V (F ∪ S) else 0)^2 ≤ ∑ F ∈ R,(V F)^2 := by
  simp only [ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,← sum_filter]
  have hi : Set.InjOn (fun F => F ∪ S) ↑(R.filter (fun F => Disjoint F S)) := by
    intro F hF G hG he
    have hf := (mem_filter.mp hF).2
    have hg := (mem_filter.mp hG).2
    ext i
    change F ∪ S = G ∪ S at he
    constructor
    · intro h
      exact (mem_union.mp (show i ∈ G ∪ S by rw [← he];exact mem_union_left _ h)).resolve_right
        (disjoint_left.mp hf h)
    · intro h
      exact (mem_union.mp (show i ∈ F ∪ S by rw [he];exact mem_union_left _ h)).resolve_right
        (disjoint_left.mp hg h)
  rw [← sum_image (f := fun F => (V F)^2) hi]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
  intro G hG
  obtain ⟨F,hF,rfl⟩ := mem_image.mp hG
  exact hR _ (mem_filter.mp hF).1 S

theorem convolution (hR : Upward R) (b V : Finset I → ℝ) (hb : ∀ S,0 ≤ b S) :
    ∑ F ∈ R,(∑ S,b S * (if Disjoint F S then V (F ∪ S) else 0))^2 ≤
      (∑ S,b S)^2 * ∑ F ∈ R,(V F)^2 := by
  apply (sum_le_sum fun F _ => weighted_square univ b
    (fun S => if Disjoint F S then V (F ∪ S) else 0) (fun i _ => hb i)).trans
  rw [← Finset.mul_sum,sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun i _ => hb i)
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro S _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (disjoint_sum hR V S) (hb _)

theorem aggregate (hR : Upward R) (ha : 0 ≤ a) (hm : 0 ≤ μ) (hd : 0 < d)
    (V e : Finset I → ℝ) (he : ∀ F ∈ R,0 ≤ e F)
    (h : ∀ F ∈ R,e F ≤ exp μ * ∑ S ∈ Fᶜ.powerset, price a μ S * V (F ∪ S)) :
    ∑ F ∈ R,(weighted d e F)^2 ≤
      (overhead (Fintype.card I) a μ d)^2 * ∑ F ∈ R,(weighted d V F)^2 := by
  refine (sum_le_sum fun F hF => pow_le_pow_left₀ (mul_nonneg (pow_nonneg hd.le _) (he F hF))
    (weighted_residual hd F a μ V (h _ hF)) 2).trans ?_
  have hc := convolution hR (fun S => exp μ * price (a/d) μ S) (weighted d V)
    (fun S => mul_nonneg (exp_pos _).le (price_nonneg (by positivity) hm S))
  rw [← Finset.mul_sum,price_sum] at hc
  exact hc


end JointAreaLaws.Process
