import JointAreaLaws.Replica.Pressure

/-! If disjoint copies were much more expensive than a shared end, the identity permutation would dominate the alternating trace. -/
noncomputable section
namespace JointAreaLaws.Replica
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open scoped ComplexOrder MatrixOrder
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Nonempty I] [Nonempty X]

omit [Nonempty I] in
theorem pattern_total {p : ℝ} (hp : 0 ≤ p)
    (hc : (Fintype.card I:ℝ)^2 * p ≤ 1/8) :
    ∑ σ : Perm I,pattern p σ ≤ 4/3 := by
  have hi : Function.Injective (fun σ : Perm I => (σ : I → I)) := fun _ _ h => Equiv.ext (congrFun h)
  have he (i : I) : ∑ j, (if j = i then (1:ℝ) else p) ≤ exp (Fintype.card I*p) := by
    apply le_trans _ (add_one_le_exp _)
    calc
      _ ≤ ∑ j : I,(p + if j = i then 1 else 0) := by
        apply sum_le_sum;intro j _;split <;> linarith
      _ = _ := by rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _),sum_const,nsmul_eq_mul,card_univ]
  have hh := prod_le_prod (s := univ)
    (fun i _ => (show 0 ≤ ∑ j, if j = i then (1:ℝ) else p from sum_nonneg fun _ _ =>
      by split;exact zero_le_one;exact hp)) (fun i _ => he i)
  rw [prod_const,card_univ,← exp_nat_mul,← mul_assoc,← sq,Fintype.prod_sum] at hh
  apply le_trans (b := ∑ f : I → I,pattern p f)
  · rw [← sum_image hi.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
      prod_nonneg fun _ _ => by split;exact zero_le_one;exact hp)
  apply hh.trans
  apply (exp_le_exp.mpr hc).trans
  rw [← le_log_iff_exp_le (by norm_num : (0:ℝ)<4/3)]
  have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(4/3:ℝ)⁻¹)
  rw [log_inv] at ht;linarith

omit [Nonempty I] in
theorem dominance (F : Perm I → Op (I → X)) (E : Energy X) (hE : 1 ≤ E.Z)
    {a : ℝ} (hc : (Fintype.card I:ℝ)^2*(Fintype.card X*exp (-a)) ≤ 1/8)
    (hh : ∀ σ,(F σ).IsHermitian) (he : F 1 = repeated I E.mat)
    (h : ∀ σ,base E a σ ≤ F σ) : 2/3 ≤ ‖characteristic F 1‖ := by
  let p := (Fintype.card X:ℝ)*exp (-a)
  let w := E.Z^Fintype.card I
  let s := (univ : Finset (Perm I)).erase 1
  have hs : ∑ σ ∈ s,pattern p σ ≤ 1/3 := by
    have ht := pattern_total (by positivity : 0 ≤ p) hc
    have hp : pattern p (1 : Perm I) = 1 := by simp [pattern]
    rw [← add_sum_erase _ _ (mem_univ (1 : Perm I)),hp] at ht
    unfold s;linarith
  have hz : ‖moment (F 1) 1‖ = w := by
    rw [he,repeated,← tensorHeat_mat,moment_one,tensorHeat_Z,Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ E.Z ^ Fintype.card I)]
  have h₁ : 1 ≤ w := one_le_pow₀ hE
  have ha (σ) : ‖sign σ * moment (F σ) 1‖ ≤ w * pattern p σ := by
    rw [norm_mul,sign_norm,one_mul]
    exact (moment_mono _ (hh σ) (many (freeCost E a σ)) (by rw [base_eq];exact h σ)).trans
      (base_pressure E hE a σ)
  let t := ∑ σ ∈ s,sign σ * moment (F σ) 1
  have ht : ‖t‖ ≤ w*(1/3) := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum fun i _ => ha i).trans
    rw [← Finset.mul_sum];exact mul_le_mul_of_nonneg_left hs (by linarith)
  have hid : characteristic F 1 = moment (F 1) 1 + t := by
    unfold characteristic alt;rw [← add_sum_erase _ _ (mem_univ 1),sign_identity,one_mul]
  rw [hid]
  have hn := norm_sub_le (moment (F 1) 1 + t) t
  rw [add_sub_cancel_right,hz] at hn;linarith

theorem replicas {k u : ℕ} {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    [∀ i,Nonempty (W i)] {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {H : Energy (X × Y)} {M : Op (Space X Y W)} {b a : ℝ}
    (hs : Net.LocalSum M b) (hc : ‖M‖ ≤ b) (h : 0 ≤ leftOp _ (Layer W) H.mat + M)
    (hu : 0 < u) (hk : 8*u+1 ≤ k)
    (E : Energy (Space X Y W)) (hE : 1 ≤ E.Z)
    (hh : ∀ σ : Perm I,(generator H M σ).IsHermitian)
    (hm : ∀ σ : Perm I,0 ≤ generator H M σ)
    (hi : 2*(Fintype.card (Space X Y W):ℝ)*exp (4*b/u/u) ≤ Fintype.card I)
    (ha : (Fintype.card I:ℝ)^2*(Fintype.card (Space X Y W)*exp (-a)) ≤ 1/8)
    (he : generator H M (1:Perm I) = repeated I E.mat)
    (hf : ∀ σ : Perm I,base E a σ ≤ generator H M σ) : False := by
  have h₁ := small hs hc h hu hk hh hm hi
  have h₂ := dominance _ E hE ha hh he hf
  linarith


end JointAreaLaws.Replica
