import JointAreaLaws.Lower.Permutations
import JointAreaLaws.Lower.Defects
import JointAreaLaws.ProductFormula
import Gibbs.Quantum.Gibbs

/-!
Hamiltonians of signed exchanges on data registers. The diagonal i=j
is the identity permutation with positive sign, so its generator is zero.
We use ordered pairs throughout the complete graph comparison.
-/
noncomputable section
namespace JointAreaLaws.Lower
open Equiv Matrix Gibbs Finset
open scoped Matrix.Norms.L2Operator

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

def onSlots (C : Type) [DecidableEq C] (p : Equiv.Perm I) : Op (I → C) :=
  Matrix.of fun x y => if x ∘ p = y then 1 else 0

omit [Fintype C] [DecidableEq I] in
theorem onSlots_entry (C : Type) [DecidableEq C] (p : Equiv.Perm I) (x y : I → C) :
    onSlots C p x y = if x ∘ p = y then 1 else 0 := rfl

@[simp] theorem onSlots_apply (p : Equiv.Perm I) (v : (I → C) → ℂ) (x : I → C) :
    (onSlots C p *ᵥ v) x = v (x ∘ p) := by
  simp [mulVec,dotProduct,onSlots_entry,ite_mul]

omit [Fintype C] [DecidableEq I] in
@[simp] theorem onSlots_one (C : Type) [DecidableEq C] :
    onSlots C (1:Equiv.Perm I) = 1 := by ext; simp [onSlots_entry,one_apply]

@[simp] theorem onSlots_mul (p q : Equiv.Perm I) :
    onSlots C p * onSlots C q = onSlots C (p*q) := by
  apply Matrix.mulVec_injective
  funext v x
  rw [← mulVec_mulVec,onSlots_apply,onSlots_apply,onSlots_apply]
  rfl

omit [Fintype C] [DecidableEq I] in
@[simp] theorem onSlots_star (p : Equiv.Perm I) : (onSlots C p)ᴴ = onSlots C p⁻¹ := by
  ext x y
  have h : y ∘ p = x ↔ x ∘ ⇑p⁻¹ = y := by
    constructor
    · rintro rfl; funext i; simp
    · rintro h; rw [← h]; funext i; simp
  simp [conjTranspose_apply,onSlots_entry,h,apply_ite (star : ℂ → ℂ)]

def signed (C : Type) [DecidableEq C] (i j : I) : Op (I → C) :=
  if i = j then 1 else -onSlots C (Equiv.swap i j)

def bond (C : Type) [DecidableEq C] (i j : I) : Op (I → C) := 1 - signed C i j

def complete (C : Type) [DecidableEq C] (J : Finset I) : Op (I → C) :=
  ∑ i ∈ J, ∑ j ∈ J,bond C i j

omit [Fintype C] in
@[simp] theorem bond_star (i j : I) : (bond C i j)ᴴ = bond C i j := by
  by_cases h : i = j <;> simp [bond,signed,h]

omit [Fintype C] in
@[simp] theorem complete_star (J : Finset I) : (complete C J)ᴴ = complete C J := by
  simp [complete,conjTranspose_sum]

omit [Fintype C] in
@[simp] theorem bond_self (i : I) : bond C i i = 0 := by simp [bond,signed]

omit [Fintype C] in
@[simp] theorem complete_singleton (i : I) : complete C ({i} : Finset I) = 0 := by
  simp [complete]

theorem norm_signed (i j : I) (x : I → C) (v : (I → C) → ℂ) :
    ‖(signed C i j *ᵥ v) x‖ = ‖v (exchange i j x)‖ := by
  by_cases e : i = j
  · subst j; simp [signed,exchange]
  simp [signed,e,neg_mulVec,exchange]

omit [Fintype I] in
theorem swap_conjugate (p : Equiv.Perm I) (i j : I) :
    p * Equiv.swap i j = Equiv.swap (p i) (p j) * p := by
  ext x
  simp [Equiv.swap_apply_def,apply_ite (⇑p)]

theorem perm_bond (p : Equiv.Perm I) (i j : I) :
    onSlots C p * bond C i j = bond C (p i) (p j) * onSlots C p := by
  by_cases h : i = j
  · subst j; simp
  simp only [bond,signed,h,p.injective.eq_iff,if_false,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_one,Matrix.one_mul,onSlots_mul,swap_conjugate]

theorem perm_complete {J : Finset I} {p : Equiv.Perm I} (h : acts J p) :
    Commute (onSlots C p) (complete C J) := by
  have hm (f : I → Op (I → C)) : ∑ i ∈ J, f (p i) = ∑ i ∈ J, f i := by
    simpa only [sum_map] using congrArg (fun s => ∑ i ∈ s, f i) h.map_self
  unfold Commute SemiconjBy complete
  simp only [Matrix.mul_sum,Matrix.sum_mul,perm_bond]
  rw [hm (fun i => ∑ j ∈ J, bond C i (p j) * onSlots C p)]
  exact sum_congr rfl fun i _ => hm (fun j => bond C i j * onSlots C p)

theorem bond_complete {J : Finset I} {i j : I} (hi : i ∈ J) (hj : j ∈ J) :
    Commute (bond C i j) (complete C J) := by
  by_cases h : i = j
  · subst j; rw [bond_self];exact Commute.zero_left _
  rw [bond,signed,if_neg h]
  exact (Commute.one_left _).sub_left (perm_complete (acts.swap hi hj)).neg_left

theorem complete_nested {A J : Finset I} (h : A ⊆ J) :
    Commute (complete C A) (complete C J) := by
  unfold Commute SemiconjBy
  rw [show complete C A = ∑ i ∈ A, ∑ j ∈ A, bond C i j from rfl,Matrix.sum_mul,Matrix.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [Matrix.sum_mul,Matrix.mul_sum]
  exact sum_congr rfl fun j hj => (bond_complete (C := C) (h hi) (h hj)).eq

theorem sum_mv {α ι : Type} [Fintype ι] (s : Finset α) (f : α → Op ι) (v : ι → ℂ) (x : ι) :
    ((∑ i ∈ s, f i) *ᵥ v) x = ∑ i ∈ s, (f i *ᵥ v) x := by
  simp only [mulVec,dotProduct,Matrix.sum_apply,Finset.sum_mul]
  rw [sum_comm]

def updateOp (C : Type) [DecidableEq C] (J : Finset I) (δ : ℝ) :=
  (1 : Op (I → C)) - (δ:ℂ) • complete C J

theorem update_apply (J : Finset I) (δ : ℝ) (v : (I → C) → ℂ) (x : I → C) :
    (updateOp C J δ *ᵥ v) x =
    ((1-δ*(J.card:ℝ)^2:ℝ):ℂ) * v x +
      (δ:ℂ) * ∑ i ∈ J, ∑ j ∈ J, (signed C i j *ᵥ v) x := by
  simp only [updateOp,complete,bond,sub_mulVec,smul_mulVec,one_mulVec,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,sum_mv]
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]
  push_cast
  ring

end JointAreaLaws.Lower
