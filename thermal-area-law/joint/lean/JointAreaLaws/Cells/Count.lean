import JointAreaLaws.Cells.Path

/-! Counting the number of times each qubit is charged. -/
noncomputable section
namespace JointAreaLaws.Cells
open Matrix Gibbs Wire Plane Equiv Finset
open scoped Matrix.Norms.L2Operator Kronecker

variable {D d : ℕ} {Λ : Box D d} {I : Type} [Fintype I]

theorem sum_sites (p : I → Λ.Point) (r : ℝ) (z : Λ.Point) :
    ∑ i,atSite (p i) r z = Fintype.card {i // p i = z} * r := by
  simp only [atSite,eq_comm (a := z),← sum_filter,sum_const,nsmul_eq_mul,Fintype.card_subtype]

theorem site_bound (p : I → Λ.Point) {r : ℝ} (hr : 0 ≤ r) (k : ℕ)
    (h : ∀ z,Fintype.card {i // p i = z} ≤ k) (z : Λ.Point) :
    ∑ i,atSite (p i) r z ≤ k*r := by
  rw [sum_sites]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h z) hr

theorem degree {U V : Type} [Fintype V] [DecidableEq U] (p : I → U) (f : I → V)
    (h : ∀ a b,p a = p b → f a = f b → a = b) (z : U) :
    Fintype.card {i // p i = z} ≤ Fintype.card V :=
  Fintype.card_le_of_injective (fun i => f i.val) (fun i j e =>
    Subtype.ext (h i.val j.val (i.property.trans j.property.symm) e))

theorem two_sums {J : Type} [Fintype J] [DecidableEq J] (f : J → ℝ)
    (hf : ∀ i,0 ≤ f i) (g : J → ℕ) (hg : Function.Injective g)
    (R : ℕ → ℕ → Prop) [DecidableRel R]
    (hr : ∀ a b c,R a b → R a c → b = c) :
    (∑ i,∑ j, if R (g i) (g j) then f i else 0) ≤ ∑ i,f i := by
  refine sum_le_sum fun i _ => ?_
  by_cases h : ∃ j,R (g i) (g j)
  · obtain ⟨j,hj⟩ := h
    rw [sum_eq_single j,if_pos hj]
    · intro u _ hn
      exact if_neg fun he => hn (hg (hr _ _ _ he hj))
    simp
  push Not at h
  simp [h,hf i]

theorem twice {m : ℕ} (f : Fin m → ℝ) (h : ∀ i,0 ≤ f i) :
    (∑ i,∑ j, if i = j ∨ i.val = j.val+1 then f i + f j else 0) ≤ 4 * ∑ i,f i := by
  have h₁ : (∑ i : Fin m,∑ j : Fin m, if i.val = j.val+1 then f i else 0) ≤ ∑ i,f i :=
    two_sums f h Fin.val Fin.val_injective (fun a b => a = b+1) (by intros;omega)
  have h₂ : (∑ i : Fin m,∑ j : Fin m, if i.val = j.val+1 then f j else 0) ≤ ∑ i,f i := by
    rw [sum_comm]
    exact two_sums f h Fin.val Fin.val_injective (fun a b => b = a+1) (by intros;omega)
  have he (i j : Fin m) :
      (if i = j ∨ i.val = j.val+1 then f i + f j else 0) = (if i = j then f i+f i else 0) +
        ((if i.val = j.val+1 then f i else 0)+(if i.val = j.val+1 then f j else 0)) := by
    by_cases e : i = j
    · subst j;simp
    by_cases u : i.val = j.val+1 <;> simp [e,u]
  simp only [he,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
  linarith

namespace Paths
variable [DecidableEq I] {n : I → ℕ} {k : ℕ} (P : Paths Λ n k)

def load (i : I) (z : Λ.Point) := ∑ j, atSite (P.place i j) 1 z

omit [DecidableEq I] in
theorem load_total (z : Λ.Point) : ∑ i,P.load i z ≤ (k:ℝ) := by
  have he := site_bound (fun a : Pins n => P.place a.1 a.2) (r := 1) zero_le_one k P.space z
  rw [Fintype.sum_sigma,mul_one] at he
  exact he

omit [DecidableEq I] in
theorem load_one (i : I) (j) (z : Λ.Point) : atSite (P.place i j) 1 z ≤ P.load i z :=
  single_le_sum (f := fun j => atSite (P.place i j) 1 z) (by intro _ _;dsimp only [atSite];split <;> simp)
    (mem_univ j)

end Paths
end JointAreaLaws.Cells
