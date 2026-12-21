import JointAreaLaws.Process.Steps

/-! Time histories as tensor products, tested against products of arbitrary contractions. -/
noncomputable section
namespace JointAreaLaws.Process
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
theorem update_entry [DecidableEq I] (A : I → Op X) (i : I) (P : Op X) (x y : I → X) :
    tensor (Function.update A i P) x y = P (x i) (y i) *
      ∏ j ∈ univ \ {i}, A j (x j) (y j) := by
  rw [tensor_entry,← prod_update_of_mem (mem_univ i)]
  refine prod_congr rfl ?_
  intro j _
  by_cases h : j = i
  · subst j;simp
  simp [h]

def bundle : MultilinearMap ℂ (fun _ : I => Op X) (Op (I → X)) where
  toFun := tensor
  map_update_add' A i x y := by
    ext a b
    simp only [update_entry,Matrix.add_apply,add_mul]
  map_update_smul' A i c x := by
    ext a b
    simp only [update_entry,Matrix.smul_apply,smul_eq_mul,mul_assoc]

def history (P : Op (I → X)) := ∃ A : I → Op X,(∀ i,‖A i‖ ≤ 1) ∧ P = tensor A

theorem history_bound {A : I → Op X} {a : I → ℝ} (h : ∀ i,‖A i‖ ≤ a i) :
    Bound history (tensor A) (∏ i,a i) := by
  let B i := (a i : ℂ)⁻¹ • A i
  have hb (i) : ‖B i‖ ≤ 1 := by
    have hh := h i
    simp only [B,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg ((norm_nonneg _).trans hh)]
    rcases ((norm_nonneg _).trans hh).eq_or_lt with he|he
    · rw [← he];simp
    exact (inv_mul_le_iff₀ he).mpr (by simpa)
  have he : A = fun i => (a i : ℂ) • B i := by
    funext i
    by_cases hi : a i = 0
    · have ht := h i;rw [hi,norm_le_zero_iff] at ht
      simp [ht,hi]
    unfold B;rw [smul_inv_smul₀ (by exact_mod_cast hi : (a i : ℂ) ≠ 0)]
  change Bound _ (bundle A) _
  rw [he,bundle.map_smul_univ]
  have hu := (atom (S := history) (x := tensor B) ⟨B,hb,rfl⟩).smul (∏ i,(a i : ℂ))
  simp only [norm_prod,Complex.norm_real,Real.norm_of_nonneg ((norm_nonneg _).trans (h _)),mul_one] at hu
  exact hu

variable [DecidableEq I]

omit [Fintype X] [DecidableEq X] in
theorem tensor_change (A : I → Op X) (i : I) (P Q : Op X) :
    tensor (Function.update A i P) - tensor (Function.update A i Q) =
      tensor (Function.update A i (P-Q)) :=
  (map_sub (bundle.toLinearMap A i) _ _).symm

theorem history_perturb {P Q : Op X} {x a : ℝ} (hp : ‖P‖ ≤ exp x) (hq : ‖Q‖ ≤ exp x)
    (hd : ‖P-Q‖ ≤ a*exp x) (s : Finset I) :
    Bound history (tensor (fun j => if j ∈ s then P else Q) - tensor (fun _ : I => Q))
      (s.card*a*exp (Fintype.card I*x)) := by
  induction s using Finset.induction_on with
  | empty => intro f M hm hh;simp
  | insert i s hi ih =>
    let A (j : I) := if j ∈ s then P else Q
    have h₁ : (fun j => if j ∈ insert i s then P else Q) = Function.update A i P := by
      funext j;by_cases h : j = i
      · subst j;simp
      simp [h,A]
    have h₂ : Function.update A i Q = A := by
      simp [A,hi]
    have hu := history_bound (A := Function.update A i (P-Q))
      (a := Function.update (fun _ => exp x) i (a*exp x)) (by
        intro j
        by_cases h : j = i
        · subst j;simpa
        simp only [Function.update_of_ne h,A];split <;> assumption)
    rw [← tensor_change,h₂,prod_update_of_mem (mem_univ i),mul_assoc,
      ← prod_update_of_mem (mem_univ i) (fun _ => exp x) (exp x),
      Function.update_eq_self,prod_const,card_univ,← Real.exp_nat_mul] at hu
    rw [h₁,card_insert_of_notMem hi,Nat.cast_succ,
      show ((s.card:ℝ)+1)*a*exp (Fintype.card I*x) =
        a*exp (Fintype.card I*x)+s.card*a*exp (Fintype.card I*x) by ring]
    have hh := hu.add ih
    change Bound _ (tensor _ - tensor A + (tensor A - _)) _ at hh
    rw [sub_add_sub_cancel] at hh
    exact hh

theorem weak_error [Nonempty X] {P : Op X} {G : Energy X} {t : ℂ} {x : ℝ}
    (h : Expansion P ((-t) • G.mat) x) :
    Bound history (tensor (fun _ : I => P) - tensor (fun _ : I => heat G t))
      (Fintype.card I * (2*x^2) * exp (Fintype.card I*x)) := by
  have g := Expansion.exact_exp h.size
  simpa only [mem_univ,if_true,card_univ,heat] using history_perturb h.value g.value (h.distance g) (univ : Finset I)


end JointAreaLaws.Process
