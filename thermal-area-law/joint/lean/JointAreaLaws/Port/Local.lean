import JointAreaLaws.Port.Idle

/-! An absolute norm bound on each output tensor and a nonvanishing pivot for the squared transfer. -/
noncomputable section
namespace JointAreaLaws.Port
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process Channel Kernel Loop Boundary
variable {I J X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] {n d m : ℕ} [NeZero d]
    {P Q : Data d J X Y Z} {v c x : ℝ}

theorem product_norm {P : Op X} (hp : ‖P‖ ≤ exp v) {M : Op (Fin m → X)}
    (h : Bound history M c) :
    ‖parallel m P M‖ ≤ c * exp (m*v) := by
  obtain ⟨f,hf,he⟩ := exists_dual_vector' ℂ (parallel m P M)
  have hu (A : Op (Fin m → X)) (ha : history A) : ‖f (parallel m P A)‖ ≤ exp (m*v) := by
    obtain ⟨B,hB,rfl⟩ := ha
    refine (f.le_opNorm _).trans ?_
    rw [hf,one_mul,parallel_tensor]
    apply (List.norm_prod_le _).trans
    rw [List.map_ofFn,List.prod_ofFn,exp_nat_mul,← (show ∏ _i : Fin m,exp v = (exp v)^m by simp)]
    exact prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
      (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hB i)).trans hp)
  have hk := h (f.toLinearMap.comp (parallel m P)) _ (exp_pos _).le hu
  change ‖f (parallel m P M)‖ ≤ _ at hk
  rw [he] at hk;simpa using hk

omit [Fintype J] [DecidableEq J] [Nonempty X] [NeZero d] in
theorem local_norm (hp : Safe n P c) (hq : Safe n Q c) {B : Op (Z × Y)} (hb : ‖B‖ ≤ exp v)
    (a b : J) : ‖localTable n B P Q a b‖ ≤ c^3 * exp (ticks n*v) := by
  have hc := zero_le_one.trans hp.one
  have he := product_norm hb (Boundary.join (hp.right a) (hq.left b) hc)
  change ‖bridge B _ _‖ ≤ _ at he
  rw [Leg.pair] at he
  rw [localTable,site]
  refine (op_kron_le _ _).trans ((mul_le_mul (hp.mid a) he (opNorm_nonneg _) hc).trans_eq ?_)
  ring

omit [Nonempty X] in
theorem trace_norm (P : Op X) : ‖trace P‖ ≤ Fintype.card X*‖P‖ := by
  have hh := (norm_sum_le univ (fun i => P i i)).trans (sum_le_sum fun i _ => entry_le_norm P i i)
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  exact hh

omit [Fintype J] in
theorem square_norm (hp : Safe n P c) (hq : Safe n Q c) {B : Op (Z × Y)} (hb : ‖B‖ ≤ exp v)
    (j : J) (a b : Double J) :
    let T := fun u w => localTable n B (Loop.select P j u) (Loop.select Q j w)
    ‖data T a b‖ ≤ Fintype.card (X × Z × Y)*(c^3 * exp (ticks n*v))^2 := by
  intro T
  let M := T a.1 b.1
  change ‖trace ((M a.2.1 b.2.1)ᴴ * M a.2.2 b.2.2)‖ ≤ _
  apply (trace_norm _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sq]
  apply (norm_mul_le _ _).trans
  rw [l2_opNorm_conjTranspose]
  have he := local_norm (hp.select j a.1) (hq.select j b.1) hb
  have := hp.one
  exact mul_le_mul (he _ _) (he _ _) (norm_nonneg _) (by positivity)

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem idle_lower (n : ℕ) (p : Perm I) {B : I → Op (Z × Y)}
    (P : I → Data d J X Y Z) (j : J) (i : I) (h : ‖1-B i‖ ≤ x) (hx : x ≤ 1/2) :
    1 ≤ exp (4*ticks n*x) * ‖data (tables n p B P j i) (fixed j) (fixed j)‖ := by
  let D := Port.raw (tables n p B P j i) (true,j) (true,j)
  have hl := (idle_inverse n p P j i h hx).lower
  change 1 ≤ exp _ * ‖trace (Dᴴ * D)‖
  have hh : matHsNorm D^2 ≤ ‖trace (Dᴴ * D)‖ := by
    rw [matHsNorm_sq];exact Complex.re_le_norm _
  rw [show 4*ticks n*x = 2*ticks n*x + 2*ticks n*x by ring,exp_add,← sq]
  exact (one_le_pow₀ (n := 2) hl).trans (by rw [mul_pow];exact mul_le_mul_of_nonneg_left hh (sq_nonneg _))


end JointAreaLaws.Port
