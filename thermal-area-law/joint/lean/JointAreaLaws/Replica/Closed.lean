import JointAreaLaws.Replica.Turn
import JointAreaLaws.Exterior

/-! Passing from the open single-layer norm bound to an alternating trace bound for arbitrarily many products. -/
noncomputable section
namespace JointAreaLaws.Replica
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {I X Y : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {k : ℕ} {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]

abbrev Batch (I : Type) (X Y : Type) {k : ℕ} (W : Fin k → Type) :=
  Perm I → Op (I → Space X Y W)

def Closed (F : Batch I X Y W) (b : ℝ) :=
  ∃ (α : Type) (_ : Fintype α) (P : Turn X Y W α) (A : ℝ) (w : Fin (k+1) → α → ℝ),
    0 ≤ A ∧ P.Control A w ∧ P.eval = F ∧ A*Net.weightCost w ≤ exp b

def ringStep (σ : Perm I) (U : Op (X × Y)) (M : Op (Space X Y W)) :=
  tensor (fun _ : I => leftOp _ _ U) *
    renameOp (twist X Y W σ.symm) (tensor (fun _ : I => M))

variable {F G : Batch I X Y W} {a b : ℝ}

theorem Closed.of_open (I : Type) [Fintype I] [DecidableEq I]
    {M : Op (Space X Y W)} (h : Net.Bound M 0 b) {U : Op (X × Y)} (hu : opNorm U ≤ exp a) :
    Closed (fun σ : Perm I => ringStep σ U M) (a+b) := by
  obtain ⟨α,i,P,A,B,w,ha,hb,hc,rfl,he⟩ := h
  refine ⟨α,i,Turn.closeNet U P,exp a*(A*B),w,by positivity,Turn.close_control hc hu ha hb,
    funext (fun σ => Turn.close_eval σ U P),?_⟩
  rw [exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (exp_pos _).le

theorem Closed.mul (h : Closed F a) (g : Closed G b) :
    Closed (fun σ => F σ * G σ) (a+b) := by
  obtain ⟨α,i,P,A,w,hA,hP,rfl,he⟩ := h
  obtain ⟨β,j,Q,B,v,hB,hQ,rfl,hf⟩ := g
  refine ⟨α × β,inferInstance,P.fuse Q,A*B,_,by positivity,P.control_fuse Q hP hQ hA,
    funext (P.eval_fuse Q),?_⟩
  rw [Net.weightCost_fuse,mul_mul_mul_comm,exp_add]
  exact mul_le_mul he hf (mul_nonneg hB (Net.weightCost_nonneg _)) (exp_pos _).le

theorem Closed.iterate (n : ℕ) (hn : 0 < n) (h : Closed F (b/n)) :
    Closed (fun σ => F σ ^ n) b := by
  have he (m : ℕ) (hm : 0 < m) : Closed (fun σ => F σ ^ m) (m*(b/n)) := by
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simpa using h
      | succ m =>
        simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using
          (ih (Nat.succ_pos _)).mul h
  simpa only [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] using he n hn

theorem Closed.bound [Nonempty X] [Nonempty Y] [∀ i,Nonempty (W i)] [Nonempty I]
    (h : Closed F b) {j : ℕ} (hk : k = j+1) :
    ‖alt (fun σ => trace (F σ))‖ ≤
      ((Fintype.card (Space X Y W):ℝ)*exp b/√(Fintype.card I:ℝ)^j)^Fintype.card I := by
  subst k
  obtain ⟨α,i,P,A,w,hA,hP,rfl,he⟩ := h
  classical
  have ht := cyclic_bound I P.scalar P.bulk w hP.1 hA
    (fun x y => (avg_norm _).trans (hP.2.1 x y))
    (fun j x y => (avg_norm _).trans (hP.2.2 j x y))
  have eq : alt (fun σ : Perm I => trace (P.eval σ)) =
      (Fintype.card (Space X Y W):ℂ)^Fintype.card I * alt (necklace P.scalar P.bulk (I := I)) := by
    simp only [alt,P.trace_closed,Finset.mul_sum];exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [eq,norm_mul,norm_pow,Complex.norm_natCast,mul_div_assoc,mul_pow]
  exact mul_le_mul_of_nonneg_left
    (ht.trans (pow_le_pow_left₀ (div_nonneg (mul_nonneg hA (Net.weightCost_nonneg _))
      (by positivity)) (div_le_div_of_nonneg_right he (by positivity)) _)) (by positivity)


end JointAreaLaws.Replica
