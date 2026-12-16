import Gibbs.Propagation.Theorem

/-!
# MLSI implies boundary insensitivity in all finite dimensions

The comparison is on the original system. It never invokes MLSI on a proper
restriction. The constant multiplying the exponential is linear in |I|.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ℕ} {F : Family d} {S : Sample d} {I : Region d} {r : ℕ}
  {α κ t C c J : ℝ}

lemma MLSIAt.input_estimate {L : Generator ι} {τ : State ι} (m : MLSIAt L τ α)
    (hf : τ.Faithful) (ht : 0 ≤ t) (ρ : State ι) (A : Op ι) :
    ‖ρ.mean (flow L t A) - τ.mean A‖ ≤
      (1 + ρ.entropy τ) * exp (-(α/2)*t) * ‖A‖ := by
  obtain ⟨σ,g,k⟩ := m ρ t ht
  rw [← g A]
  have hp := ρ.entropy_nonneg τ hf
  apply le_of_sq_le_sq _ (by positivity)
  apply (σ.pinsker_sharp τ hf A).trans
  rw [mul_pow, mul_pow, sq (exp _), ← exp_add, show -(α/2)*t + -(α/2)*t = -α*t by ring]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h : 2 * ρ.entropy τ ≤ (1 + ρ.entropy τ)^2 := by nlinarith [sq_nonneg (ρ.entropy τ)]
  linarith [mul_le_mul_of_nonneg_right h (exp_pos (-α*t)).le]

lemma input_volume {ρ : State S.Space} (hn : I.Nonempty) (hj : 0 ≤ J)
    (q : ρ.entropy S.target ≤ (2*J + log 2) * (hood S.sites I r).card) :
    1 + ρ.entropy S.target ≤ (2+2*J) * I.card * (1+2*(r:ℝ))^d := by
  have h : ((hood S.sites I r).card : ℝ) ≤ I.card * (1+2*(r:ℝ))^d := by
    rw [add_comm (1:ℝ)]
    exact_mod_cast hood_card S.sites I r
  have p : 1 ≤ (I.card:ℝ) * (1+2*(r:ℝ))^d :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hn.card_pos)
      (one_le_pow₀ (by simp))
  have l : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have z := mul_le_mul (add_le_add_right l (2*J)) h (Nat.cast_nonneg _) (by positivity)
  linarith

lemma propagation_scalar (d : ℕ) (hc : 0 < c) (hC : 0 < C)
    (ha : 0 < α) (hk : 0 < κ) (hj : 0 ≤ J) :
    ∃ M b : ℝ, 0 < M ∧ 0 < b ∧ ∀ n r : ℕ,
      C * n * exp (-c*r) + (2+2*J)*n*(1+2*(r:ℝ))^d * exp (-(α/2)*(κ*r)) ≤
        M*(1+n)*exp (-b*r) := by
  let a := α/2 * κ
  have hp : 0 < a := by unfold a; positivity
  obtain ⟨K,hK,k⟩ := poly_exp d (show (0:ℝ) ≤ 2 by norm_num) hp
  let b := min c (a/2)
  refine ⟨C+(2+2*J)*K,b,by positivity,by unfold b; positivity,fun n r => ?_⟩
  have ec : exp (-c*r) ≤ exp (-b*r) := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity))
  have ea : exp (-(a/2)*r) ≤ exp (-b*r) := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (by positivity))
  have k' := (k r (by positivity)).trans (mul_le_mul_of_nonneg_left ea hK.le)
  rw [show -(α/2)*(κ*(r:ℝ)) = -a*r by unfold a; ring]
  have hn : (n:ℝ) ≤ 1+n := by linarith
  calc
    _ ≤ C * (1+n) * exp (-b*r) + (2+2*J)*(1+n)*(K*exp (-b*r)) := by
      rw [mul_assoc ((2+2*J)*n)]
      apply add_le_add
      · gcongr
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hn (by positivity)) k'
          (by positivity) (by positivity)
    _ = _ := by ring

theorem MLSI.allSizes (m : MLSI F) (reg : Regular F) : AllSizes F := by
  obtain ⟨α,ha,m⟩ := m
  obtain ⟨κ,C,c,hκ,hC,hc,prop⟩ := reg.propagates
  obtain ⟨R,J,h⟩ := reg
  obtain ⟨M,b,hM,hb,k⟩ := propagation_scalar d hc hC ha hκ h.nonneg
  refine ⟨M,b,hM,hb,?_⟩
  intro S hs I i hn r E A
  let w := Window.full r i
  obtain ⟨ρ,hρ,cost⟩ := S.cheap_input (h.incident S hs) hood_sub E
  have first := prop S hs S I r w hn E ρ hρ A
  have second := (m S hs).input_estimate S.faithful
    (show 0 ≤ κ*r by positivity) ρ (localOp i A)
  have bnd := input_volume hn h.nonneg cost
  have nonneg := ρ.entropy_nonneg S.target S.faithful
  rw [norm_sub_rev] at first
  apply (norm_sub_le_norm_sub_add_norm_sub _ (ρ.mean (flow S.sampler (κ*r) (localOp i A))) _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (k I.card r) (norm_nonneg A))
  rw [add_mul]
  exact add_le_add first (second.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right bnd (exp_pos _).le) (localOp_norm i A)
    (norm_nonneg _) (by have := h.nonneg; positivity)))

theorem MLSI.boundary (m : MLSI F) (reg : Regular F) : Boundary F :=
  (m.allSizes reg).boundary

end Gibbs
