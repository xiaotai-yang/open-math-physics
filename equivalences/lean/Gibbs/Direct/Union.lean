import Gibbs.Direct.Cut

/-! # From a failed local vacuum test to failed single-site tests -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Direct

variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ} {f : Op μ →⋆ₐ[ℂ] Op κ}
variable {d m n r s : ℕ} {Λ I S T : Region d}
  {D G : Layout d} {v : Vacuum D} {i : I ⊆ Λ}
  {Z W L : Op (D.V Λ)} {ω : State (D.V Λ)}

def losses (v : Vacuum D) {Λ : Region d} (ω : State (D.V Λ)) :=
  ∑ x ∈ Λ, wt ω (miss v Λ {x})

lemma losses_nonneg (v : Vacuum D) (ω : State (D.V Λ)) : 0 ≤ losses v ω :=
  sum_nonneg fun _ _ => wt_nonneg ω (miss_proj _ _ _)

lemma union (v : Vacuum D) (ω : State (D.V Λ)) (I : Region d) :
    wt ω (miss v Λ I) ≤ ∑ x ∈ I, wt ω (miss v Λ {x}) := by
  induction I using Finset.induction_on with
  | empty => simp [wt,miss,pass_empty]
  | @insert x I k ih =>
    have q := union_weight ω (pass_proj v Λ {x}) (pass_proj v Λ I) (pass_commute v Λ _ _)
    rw [pass_mul,singleton_union] at q
    rw [sum_insert k]
    exact q.trans (add_le_add le_rfl ih)

lemma total (v : Vacuum D) (ω : State (D.V Λ)) :
    1-wt ω (v.state Λ).mat ≤ losses v ω := by
  have k := union v ω Λ
  rw [miss,pass_whole,wt,State.mean_diff,State.mean_one,Complex.sub_re,Complex.one_re] at k
  exact k

def each (Λ : Region d) (r : ℕ) (x : Site d) := hood Λ {x} r

lemma in_each {x y : Site d} : y ∈ each Λ r x ↔ y ∈ Λ ∧ Near r x y := by
  simp [each,mem_hood]

lemma each_vol (Λ : Region d) (r : ℕ) (x : Site d) :
    ((each Λ r x).card : ℝ) ≤ vol d r := by
  simpa only [card_singleton,Nat.cast_one,one_mul] using vol_hood Λ {x} r

lemma sum_each (Λ : Region d) (r : ℕ) (f : Site d → ℝ) (p : ∀ x, 0 ≤ f x) :
    ∑ x ∈ Λ, ∑ y ∈ each Λ r x, f y ≤ vol d r * ∑ x ∈ Λ, f x := by
  classical
  have w (x : Site d) : each Λ r x = Λ.filter (fun y => Near r x y) := by
    ext y
    rw [in_each,mem_filter]
  simp_rw [w,sum_filter]
  rw [Finset.sum_comm,mul_sum]
  refine sum_le_sum fun y _ => ?_
  have h (x : Site d) : Near r x y ↔ Near r y x := ⟨Near.symm,Near.symm⟩
  simp_rw [h,←sum_filter,←w,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (each_vol _ _ _) (p y)

lemma sum_misses (v : Vacuum D) (ω : State (D.V Λ)) (r : ℕ) :
    ∑ x ∈ Λ, wt ω (miss v Λ (each Λ r x)) ≤ vol d r * losses v ω :=
  (sum_le_sum (fun x _ => union v ω (each Λ r x))).trans (sum_each Λ r _
    (fun _ => wt_nonneg ω (miss_proj _ _ _)))

end Direct
end Gibbs
