import Magnets.Lee.Symbol

/-! # Multiplying two stable matrices by damping their shared wires -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {ι : Type} [DecidableEq ι] {Λ S T : Finset ι}
  {x y : Λ} {A B C D : Op (Bits Λ)} {s : ι → ℝ} {z w : ℂ} {u v r t : ℝ}
open Filter Topology
variable {F G : Λ → Op Bool}

lemma pure_split (A B : Op (Bits Λ)) (x y u v : Bits Λ → ℂ) :
    trace (A * vecMulVec x y * B * vecMulVec u v) =
      trace (A * vecMulVec x v) * trace (B * vecMulVec u y) := by
  rw [Matrix.mul_assoc (A * _),mul_vecMulVec A,mul_vecMulVec B,mul_vecMulVec A,
    mul_vecMulVec B,vecMulVec_mul_vecMulVec,trace_vecMulVec,trace_vecMulVec,trace_vecMulVec,
    dotProduct_smul,smul_eq_mul,mul_comm,dotProduct_comm y]

lemma cross_test (p : Stable s A) (q : Stable s B) (v : Interior s F) (w : Interior s G) :
    trace (A * weave F * B * weave G) ≠ 0 := by
  choose a b i j h using v
  choose c d k l m using w
  have r := p (fun x => vecMulVec (a x) (d x)) (fun x => ⟨_,_,i x,l x,rfl⟩)
  have t := q (fun x => vecMulVec (c x) (b x)) (fun x => ⟨_,_,k x,j x,rfl⟩)
  rw [funext h,funext m,weave_vec,weave_vec,pure_split]
  rw [test_apply,weave_vec] at r t
  exact mul_ne_zero r t

lemma Stable.join (p : Stable s A) (q : Stable s B) (g : Signs s)
    (u : r ∈ Set.Ico (0:ℝ) 1) : Stable s (A*damp s Λ r*B) := by
  intro G w
  let L := (test A).comp (LinearMap.mulRight ℂ (B*weave G))
  have z (X : Op (Bits Λ)) : L X = trace (A*X*B*weave G) := by
    change trace (A*(X*(B*weave G))) = _
    simp only [Matrix.mul_assoc]
  have h : Nonvanishing s L := fun F v => by rw [z]; exact cross_test p q v w
  rw [test_apply,← z]
  exact h.join g u

lemma Closed.isClosed (s : ι → ℝ) : IsClosed {A : Op (Bits Λ) | Closed s A} :=
  isClosed_closure

lemma Closed.induct (p : Closed s A) {P : Op (Bits Λ) → Prop}
    (h : IsClosed {X | P X}) (f : ∀ X, Stable s X → P X) : P A :=
  closure_minimal (fun X k => f X k) h p

lemma Stable.mul (p : Stable s A) (q : Stable s B) (g : Signs s) : Closed s (A*B) := by
  have e : Tendsto (fun r => A*damp s Λ r*B) (𝓝[<] 1) (𝓝 (A*B)) := by
    have a := (continuous_const.mul (damp_cont s Λ) |>.mul continuous_const :
      Continuous (fun r => A*damp s Λ r*B)).continuousWithinAt (s:=Set.Iio 1) (x:=1)
    simpa [ContinuousWithinAt,damp_one g] using a
  apply mem_closure_of_tendsto e
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with r h
  exact p.join q g ⟨h.1.le,h.2⟩

lemma Closed.mul (p : Closed s A) (q : Closed s B) (g : Signs s) : Closed s (A*B) := by
  refine p.induct (P:=fun X => Closed s (X*B))
    ((Closed.isClosed s).preimage (continuous_id'.mul continuous_const)) (fun X h => ?_)
  exact q.induct (P:=fun Y => Closed s (X*Y))
    ((Closed.isClosed s).preimage (continuous_const.mul continuous_id')) (fun _ y => h.mul y g)

lemma Closed.one (s : ι → ℝ) : Closed (Λ:=Λ) s 1 := (Stable.one _).closed

lemma Closed.pow (p : Closed s A) (g : Signs s) (n : ℕ) : Closed s (A^n) := by
  induction n with
  | zero => rw [pow_zero];exact one _
  | succ k ih => rw [pow_succ];exact ih.mul p g

end Magnets.Lee
