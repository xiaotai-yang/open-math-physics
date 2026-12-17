import Magnets.Core.Simulation

/-! # An exchange synthesis with an explicit cost

The cost is a bound on the sum of absolute coefficients before
collecting repeated bonds. Scalar shifts have no cost.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

variable {G G₀ G₁ : Λ → Λ → Prop} {i j k₀ : Λ} {w m δ : ℝ}


inductive Bonds (G : Λ → Λ → Prop) (I : Region d) :
    ℝ → Op (Bits Λ) → Prop
  | constant (z : ℂ) : Bonds G I 0 (z • 1)
  | contact (i j : Λ) (g : G i j) (p : i.val ∈ I) (q : j.val ∈ I) :
      Bonds G I 1 (Lee.dot i j)
  | add {a b A B} (h : Bonds G I a A) (k : Bonds G I b B) : Bonds G I (a+b) (A+B)
  | scale {a A} (w : ℝ) (h : Bonds G I a A) : Bonds G I (|w| * a) ((w:ℂ) • A)
  | loosen {a b A} (h : Bonds G I a A) (t : a ≤ b) : Bonds G I b A

lemma dot_local (p : i.val ∈ X) (q : j.val ∈ X) : Supported X (Lee.dot i j) :=
  local_sum fun _ _ => (Supported.onsite _ p _).mul (Supported.onsite _ q _)

lemma dot_bound (i j : Λ) : ‖Lee.dot i j‖ ≤ 3 := by
  unfold Lee.dot
  refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ =>
    norm_mul_le (onsite Λ (i,a)) (onsite Λ (j,a))).trans ?_)
  simp [onsite_norm,Axis]

lemma dot_symm (i j : Λ) : Lee.dot i j = Lee.dot j i := by
  by_cases h : i=j
  · rw [h]
  exact sum_congr rfl fun _ _ => (onsite_commute (fun e => h (Subtype.ext e)) _ _).eq

namespace Bonds
lemma nn (p : Bonds G I b A) : 0 ≤ b := by
  induction p with
  | constant => exact le_rfl
  | contact => exact zero_le_one
  | add _ _ x y => exact add_nonneg x y
  | scale _ _ y => exact mul_nonneg (abs_nonneg _) y
  | loosen _ t h => exact h.trans t

lemma zero (o : 0 ≤ b) : Bonds G I b 0 := by
  simpa only [zero_smul] using (constant (I:=I) (G:=G) 0).loosen o

lemma weaken (p : Bonds G I b A) (q : ∀ i j, G i j → G₁ i j)
    (t : I ⊆ J) : Bonds G₁ J b A := by
  induction p with
  | constant z => exact constant _
  | contact i j e a b => exact contact _ _ (q _ _ e) (t a) (t b)
  | add _ _ u v => exact u.add v
  | scale w _ u => exact u.scale w
  | loosen _ l u => exact u.loosen l

lemma widen (p : Bonds G I b A) (s : I ⊆ J) : Bonds G J b A :=
  p.weaken (fun _ _ h => h) s

lemma support (p : Bonds G I b A) : Supported I A := by
  induction p with
  | constant z => exact (Supported.one _).scale _
  | contact i j e a b => exact dot_local a b
  | add _ _ u v => exact u.add v
  | scale w _ u => exact u.scale _
  | loosen _ _ u => exact u

lemma sum {ι : Type*} (s : Finset ι) {T : ι → Op (Bits Λ)} {a : ι → ℝ}
    (p : ∀ i ∈ s, Bonds G I (a i) (T i)) : Bonds G I (∑ i ∈ s, a i) (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact zero le_rfl
  | @insert i s h ih =>
    rw [sum_insert h,sum_insert h]
    exact (p _ (mem_insert_self _ _)).add (ih (fun _ t => p _ (mem_insert_of_mem t)))

lemma sum_le {ι : Type*} (s : Finset ι) {T : ι → Op (Bits Λ)}
    (p : ∀ i ∈ s, Bonds G I b (T i)) : Bonds G I (s.card*b) (∑ i ∈ s, T i) := by
  simpa only [sum_const,nsmul_eq_mul] using sum s (a:=fun _ => b) p

end Bonds
end Chiral
end Magnets
