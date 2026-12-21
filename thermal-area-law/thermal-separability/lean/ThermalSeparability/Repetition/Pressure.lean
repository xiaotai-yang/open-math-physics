import ThermalSeparability.Repetition.Condition

/-! Product pressure of the weak test. The sum over test positions is
handled by a telescoping square-root difference. -/
noncomputable section
namespace ThermalSeparability.Repetition
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis Receivers Filter
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

theorem reciprocal_step {n : ℝ} (hn : 0 ≤ n) :
    1 / √(n+1) + 2*√n ≤ 2*√(n+1) := by
  rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  have h := sqrt_le_sqrt (show n ≤ n+1 by linarith)
  nlinarith [sq_sqrt hn,sq_sqrt (show 0 ≤ n+1 by positivity),sq_nonneg (√(n+1)-√n)]

theorem threshold_gap {n t N : ℝ} (hn : 0 ≤ n) (ht : 0 < t) (hN : n+1 ≤ N) :
    80*(2*t*(N-(n+1))) < (n+1)*(√(160*t*N) / √(n+1))^2 := by
  have hp : 0 ≤ N := by linarith
  have he : 0 < n+1 := by positivity
  rw [div_pow,sq_sqrt (by positivity),sq_sqrt he.le,mul_div_cancel₀ _ he.ne']
  nlinarith

theorem telescope {n t N : ℝ} (hn : 0 ≤ n) (ht : 0 < t) (hN : n+1 ≤ N)
    (h z : ℝ) :
    (t*(h + √(160*t*N)/√(n+1)) + exp 1*t^2-z) +
      (n*(t*h+exp 1*t^2-z)+2*t*√(160*t*N)*√n) ≤
      (n+1)*(t*h+exp 1*t^2-z)+2*t*√(160*t*N)*√(n+1) := by
  have hp : 0 ≤ N := by linarith
  have he := mul_le_mul_of_nonneg_left (reciprocal_step hn) (show 0 ≤ t*√(160*t*N) by positivity)
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

def rate (h t z : ℝ) := t*h + exp 1*t^2 - z + 2*t*√(160*t)

variable {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
  [DecidableEq U] [DecidableEq V] [DecidableEq A] [DecidableEq B]
  {M : Op (U × V)} {σ : State (U × V)} {n : ℕ} {T : Op (A × B)}
  {h t z N : ℝ}

theorem recursion (hm : Admissible M) (hh : productBound M h) (ht : 0 < t)
    (hg : Weak σ M t z) (hT : Copies σ.mat n T) (hn : (n:ℝ) ≤ N)
    {ρ : State (A × B)} (hp : Controlled ρ (2*t*(N-n))) :
    (ρ.mean T).re ≤ exp (n*(t*h+exp 1*t^2-z)+2*t*√(160*t*N)*√n) := by
  induction n generalizing A B with
  | zero => rw [hT.zero rfl];simp
  | succ n ih =>
    rw [Nat.cast_succ] at hn hp ⊢
    let b := √(160*t*N)/√((n:ℝ)+1)
    have he : 80*mutualInfo ρ < (↑(n+1):ℝ)*b^2 := by
      rw [Nat.cast_succ]
      exact (mul_le_mul_of_nonneg_left hp.info (by norm_num)).trans_lt
        (threshold_gap (Nat.cast_nonneg n) ht hn)
    obtain ⟨E,F,fe,ff,de,df,p,q,L,k,hk,hL,hs,hx⟩ :=
      select hT hm hh ρ (by unfold b; positivity) he
    obtain rfl : k = n := Nat.succ.inj hk.symm
    obtain ⟨ν,hν,eq⟩ := next_state hp p q hg hs
    rw [show 2*t*(N-((k:ℝ)+1))+2*t = 2*t*(N-k) by ring] at hν
    have ha := ih hL (by linarith) hν
    have hl := (Complex.nonneg_iff.mp ((left (splitState ρ p q)).mean_nonneg σ.psd)).1
    have hb := (hg.test (left (splitState ρ p q))).trans
      (exp_le_exp.mpr (show _ ≤ t*(h+b)+exp 1*t^2-z by gcongr))
    rw [eq]
    apply (mul_le_mul_of_nonneg_left ha hl).trans
    apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
    rw [← exp_add]
    exact exp_le_exp.mpr (telescope (Nat.cast_nonneg _) ht hn h z)

theorem pressure_pd (hm : Admissible M) (hh : productBound M h) (ht : 0 < t)
    (hg : Weak σ M t z) (hT : Copies σ.mat n T) {α : State A} {β : State B}
    (ha : α.mat.PosDef) (hb : β.mat.PosDef) :
    ((α.prod β).mean T).re ≤ exp (n * rate h t z) := by
  have hinit := initial_control α β ha hb
  have hc : Controlled (α.prod β) (2*t*((n:ℝ)-n)) := by simpa using hinit
  apply (recursion hm hh ht hg hT le_rfl hc).trans_eq
  congr 1
  unfold rate
  rw [sqrt_mul (by positivity : 0 ≤ 160*t),mul_assoc (2*t) _ (√n),mul_assoc _ (√n) (√n),
    mul_self_sqrt (Nat.cast_nonneg n)]
  ring

theorem pressure (hm : Admissible M) (hh : productBound M h) (ht : 0 < t)
    (hg : Weak σ M t z) (hT : Copies σ.mat n T) (α : State A) (β : State B) :
    ((α.prod β).mean T).re ≤ exp (n * rate h t z) := by
  letI := nonempty_state α
  letI := nonempty_state β
  have hs : Continuous (fun p : Op A × Op B =>
      (trace ((p.1 ⊗ₖ p.2) * T)).re) := by
    apply Complex.continuous_re.comp
    apply Continuous.matrix_trace
    apply Continuous.mul _ continuous_const
    apply continuous_matrix
    intro i j
    simp only [kroneckerMap_apply]
    fun_prop
  have hlim : Tendsto (fun m => (((regular α m).prod (regular β m)).mean T).re)
      atTop (𝓝 (((α.prod β).mean T).re)) := by
    simp only [State.mean,State.prod_mat]
    have hh' := (hs.tendsto (α.mat,β.mat)).comp ((regular_matrix α).prodMk_nhds (regular_matrix β))
    exact hh'
  apply le_of_tendsto hlim
  exact .of_forall fun m => pressure_pd hm hh ht hg hT (regular_pd α m) (regular_pd β m)

end ThermalSeparability.Repetition
