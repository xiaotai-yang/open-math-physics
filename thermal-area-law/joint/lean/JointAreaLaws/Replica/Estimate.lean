import JointAreaLaws.Replica.Loop

/-! The dimension-free transfer estimate with a closed end. Each end history is charged its squared weight once. -/
noncomputable section
namespace JointAreaLaws.Replica
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {α I : Type} [Fintype α] [DecidableEq α] [Fintype I] [DecidableEq I]
  [Nonempty I] {k : ℕ}

private theorem split_bound {z : ℂ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : ‖z‖ ≤ x*y) : ‖z/(x:ℂ)‖ ≤ y ∧ (x:ℂ)*(z/(x:ℂ)) = z := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,zero_mul] at hz
    simp [norm_le_zero_iff.mp hz,hy]
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg h.le,div_le_iff₀' h,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.ne')]
  exact ⟨hz,rfl⟩

theorem weighted (L : Matrix I α ℂ) (T : Fin k → Op α) (R : Matrix α I ℂ)
    (w : Fin (k+1) → α → ℝ) (p : I → ℝ) {c : ℝ}
    (hw : ∀ i s, 0 ≤ w i s) (hp : ∀ i,0 ≤ p i) (hc : 0 ≤ c)
    (hl : ∀ i s, ‖L i s‖ ≤ p i * (c*w 0 s))
    (hr : ∀ s j, ‖R s j‖ ≤ p j * w (Fin.last k) s)
    (ht : ∀ i s t, ‖T i s t‖ ≤ w i.castSucc s * w i.succ t) :
    ‖(transfer L T R).det‖ ≤
      (∏ i,p i^2) * (c*Net.weightCost w / √(Fintype.card I:ℝ)^k)^Fintype.card I := by
  let U : Matrix I α ℂ := Matrix.of fun i s => L i s / (p i:ℂ)
  let V : Matrix α I ℂ := Matrix.of fun s j => R s j / (p j:ℂ)
  let D := diagonal (fun i => (p i:ℂ))
  have he : transfer L T R = D * transfer U T V * D := by
    ext i j
    unfold D;rw [transfer_apply,mul_diagonal,diagonal_mul,transfer_apply,Finset.mul_sum,Finset.sum_mul]
    refine sum_congr rfl fun s _ => ?_
    have hu := (split_bound (hp i) (mul_nonneg hc (hw 0 (s 0))) (hl i (s 0))).2
    have hv := (split_bound (hp j) (hw _ (s (Fin.last k))) (hr (s (Fin.last k)) j)).2
    simp only [U,V,of_apply]
    rw [← mul_assoc,← mul_assoc,hu,mul_assoc _ _ (p j:ℂ),mul_comm _ (p j:ℂ),hv]
  have hb := weighted_transfer U T V w hc zero_le_one
    (fun i s => (split_bound (hp i) (mul_nonneg hc (hw 0 s)) (hl i s)).1)
    (fun s i => by rw [one_mul];exact (split_bound (hp i) (hw _ s) (hr s i)).1) ht
  have hd : ‖D.det‖ = ∏ i,p i := by
    unfold D;rw [det_diagonal,norm_prod]
    exact prod_congr rfl fun i _ => by rw [Complex.norm_real,Real.norm_of_nonneg (hp _)]
  rw [mul_one] at hb
  rw [he,det_mul,det_mul,norm_mul,norm_mul,mul_right_comm,← sq,hd,← prod_pow]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

omit [DecidableEq I] [Nonempty I] in
theorem cyclic_bound (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Op α) (T : Fin (k+1) → Op α) (w : Fin (k+2) → α → ℝ) {c : ℝ}
    (hw : ∀ i s,0 ≤ w i s) (hc : 0 ≤ c)
    (ha : ∀ x y,‖A x y‖ ≤ w (Fin.last _) x * (c*w 0 y))
    (ht : ∀ j x y,‖T j x y‖ ≤ w j.castSucc x * w j.succ y) :
    ‖alt (necklace A T (I := I))‖ ≤
      (c*Net.weightCost w / √(Fintype.card I:ℝ)^k)^Fintype.card I := by
  let p (x : α) := w (Fin.last _) x ^ 2
  let B := c*Net.weightCost (fun j : Fin (k+1) => w j.castSucc) / √(Fintype.card I:ℝ)^k
  have he (y : I → α) :
      ‖(traceBlock A T y).det‖ ≤ (∏ i,p (y i)) * B^Fintype.card I := by
    refine weighted _ _ _ _ (fun i => w (Fin.last _) (y i)) (fun _ _ => hw _ _)
      (fun _ => hw _ _) hc (fun i a => ha (y i) a) ?_ ?_
    · intro s j;rw [mul_comm];exact ht _ _ _
    exact fun i s t => ht i.castSucc s t
  rw [close]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun i _ => he i).trans_eq
  rw [← Finset.sum_mul,← Fintype.prod_sum (κ := fun _ : I => α) (fun _ x => p x),
    prod_const,card_univ,← mul_pow]
  congr 1
  unfold Net.weightCost
  rw [Fin.prod_univ_castSucc]
  unfold B Net.weightCost p
  ring


end JointAreaLaws.Replica
