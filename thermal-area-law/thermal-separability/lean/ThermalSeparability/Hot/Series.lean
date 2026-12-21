import ThermalSeparability.Hot.Generator

/-! The factorial in the exponential controls the number of possible
attachments. We push each generator into the linear test. This avoids
sums indexed by ordered words and any choices of trees. -/
noncomputable section
namespace ThermalSeparability.Hot
open Matrix Finset Gibbs JointAreaLaws
open scoped Matrix.Norms.L2Operator

variable {D d r k n : ℕ} {Λ : Box D d} {b w M : ℝ} (H : Λ.Local r b)
  {S : Λ.Region} {x : Λ.Point} {G : Op Λ.Config →ₗ[ℝ] ℝ}

def Few (k : ℕ) := ∀ Z, H.term Z ≠ 0 → Z.card ≤ k

theorem first_term (hsize : Few H k) (hw : 1 ≤ w) (hm : 0 ≤ M)
    (ht : Bound S x w M k G) :
    |G (step H S x 1)| ≤ M * w^k * b := by
  let s := univ.filter fun Z : Λ.Region => Z ⊆ S ∧ x ∈ Z
  have hc : ∑ Z ∈ s, ‖H.term Z‖ ≤ b := by
    apply le_trans _ (H.strength x)
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => norm_nonneg _)
    exact fun Z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.2⟩
  have hw' : 0 < w := zero_lt_one.trans_le hw
  rw [step_one, map_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (show 0 ≤ M*w^k by positivity))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro Z hz
  obtain ⟨hZ,hx⟩ := (mem_filter.mp hz).2
  rw [map_neg,abs_neg]
  by_cases he : H.term Z = 0
  · simp [he]
  have hk := hsize Z he
  exact (ht Z hZ hx hk _ (H.support Z)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hw hk) hm) (norm_nonneg _))

theorem apply_step (hsize : Few H k) (hw : 1 ≤ w) (hb : 0 ≤ b) (hm : 0 ≤ M)
    (ht : Bound S x w M (n+k) G) :
    Bound S x w (M * (2*n*b*w^k)) n (G.comp (step H S x).toLinearMap) := by
  intro U hus hxu hu X hX
  let s := univ.filter fun Z : Λ.Region => Z ⊆ S ∧ ¬Disjoint U Z
  have hc : ∑ Z ∈ s, ‖H.term Z‖ ≤ n*b := by
    apply (Box.sum_charge H U s ?_).trans
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hb
    · intro Z hz _
      exact not_disjoint_iff.mp (mem_filter.mp hz).2.2
  have he : step H S x X = ∑ Z ∈ s, action H x X Z := by
    rw [step_eq]
    symm
    apply sum_subset
    · exact fun Z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.1⟩
    intro Z hz hs
    exact action_disjoint H hxu hX (by
      by_contra hd
      exact hs (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2,hd⟩))
  have hw' := zero_lt_one.trans_le hw
  let C := M * w^(U.card+k) * (2 * ‖X‖)
  have hC : 0 ≤ C := by unfold C; positivity
  change |G (step H S x X)| ≤ _
  rw [he, map_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ Z ∈ s, C * ‖H.term Z‖ := by
      apply sum_le_sum
      intro Z hz
      by_cases h0 : H.term Z = 0
      · simp [action,h0]
      have hZ := (mem_filter.mp hz).2.1
      have huZ : (U ∪ Z).card ≤ U.card + k :=
        (card_union_le _ _).trans (Nat.add_le_add_left (hsize Z h0) _)
      have ht' := ht (U ∪ Z) (union_subset hus hZ) (mem_union_left _ hxu)
        (huZ.trans (Nat.add_le_add_right hu k)) _ (action_support H (x := x) hX Z)
      apply ht'.trans
      unfold C
      rw [mul_assoc (M * w^(U.card+k))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw huZ) hm)
        (action_norm H _ _ _) (norm_nonneg _) (by positivity)
    _ = C * ∑ Z ∈ s, ‖H.term Z‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (n*b) := mul_le_mul_of_nonneg_left hc hC
    _ = _ := by unfold C; rw [pow_add]; ring

theorem iter_bound (hsize : Few H k) (hk : 1 ≤ k) (hw : 1 ≤ w) (hb : 0 ≤ b)
    (hsmall : 4*k*w^k*b ≤ 1) (n : ℕ) (hm : 0 ≤ M)
    (ht : Bound S x w M ((n+1)*k) G) :
    |G ((step H S x ^ (n+1)) 1)| ≤ ((n+1).factorial : ℝ) * (1/2)^n * (M/4) := by
  have hw' := zero_lt_one.trans_le hw
  induction n generalizing G M with
  | zero =>
    simp only [zero_add,one_mul] at ht
    rw [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, pow_zero,one_mul,one_mul]
    apply (first_term H hsize hw hm ht).trans
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ w^k*b by positivity)
    have h3 : w^k*b ≤ 1/4 := by nlinarith
    rw [mul_assoc]
    nlinarith
  | succ n ih =>
    rw [Nat.succ_mul] at ht
    have g := apply_step H hsize hw hb hm ht
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    apply (ih (by positivity) g).trans
    have h1 : 2 * (↑((n+1)*k):ℝ) * b * w^k ≤ (↑(n+2):ℝ)/2 := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ (n:ℝ)+1)]
    conv_rhs => rw [Nat.factorial_succ (n+1), Nat.cast_mul, pow_succ (1/2 : ℝ)]
    calc
      _ ≤ ((n+1).factorial:ℝ) * (1/2)^n * (M*((↑(n+2):ℝ)/2)/4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 hm) (by norm_num)) (by positivity)
      _ = _ := by push_cast; ring

theorem restore_bound (hsize : Few H k) (hk : 1 ≤ k) (hw : 1 ≤ w) (hb : 0 ≤ b)
    (hsmall : 4*k*w^k*b ≤ 1) (hm : 0 ≤ M)
    (ht : ∀ m : ℕ, Bound S x w M m (G.comp (LinearMap.mulRight ℝ (E H (S.erase x))))) :
    |G (E H S) - G (E H (S.erase x))| ≤ M/2 := by
  have h := insert_sum (K H S) (K H (S.erase x)) G
  have hgeo := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right (M/4)
  rw [← Real.norm_eq_abs]
  apply le_trans _ (show (1 - (1:ℝ)/2)⁻¹ * (M/4) ≤ M/2 by linarith)
  apply h.norm_le_of_bounded hgeo
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n+1).factorial : ℝ)⁻¹)]
  apply (inv_mul_le_iff₀ (by positivity : 0 < ((n+1).factorial:ℝ))).mpr
  rw [← mul_assoc]
  exact iter_bound H hsize hk hw hb hsmall n hm (ht _)

end ThermalSeparability.Hot
