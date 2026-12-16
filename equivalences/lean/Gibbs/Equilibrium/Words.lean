import Gibbs.Equilibrium.Twirl

/-! # Pauli words of length at most the size of the patch -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery CkgGap Double
namespace Equilibrium

variable {μ κ α : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype α] {A B M L : Op μ} {ρ σ : State μ} {X : α → Op μ} {t δ : ℝ}
variable {γ : Type} [DecidableEq γ] {Λ S T : Finset γ}
  {P V : Op (Bits Λ)} {x : Λ}

/-- One slot per site, including the identity slot. -/
inductive Product (Λ : Finset γ) : Finset γ → Op (Bits Λ) → Prop where
  | nil : Product Λ ∅ 1
  | cons {S : Finset γ} {P : Op (Bits Λ)} (x : Λ) (b : x.val ∉ S) (a : Fin 4)
      (h : Product Λ S P) : Product Λ (insert x.val S) (slot x a * P)

lemma Product.letter (k : Product Λ S P) : Letter S P := by
  induction k with
  | nil => exact ⟨.id,Matrix.isHermitian_one,Supported.one _⟩
  | cons _ b a _ h => exact attach b a h

lemma enumeration (i : S ⊆ Λ) :
    ∃ U : Fin (4^S.card) → Op (Bits Λ), (∀ j, Product Λ S (U j)) ∧ (∃ j, U j = 1) ∧
      ∀ A, Central S (∑ j, U j * A * (U j)ᴴ) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [card_empty,pow_zero]
    exact ⟨fun _ => 1,fun _ => .nil,⟨0,rfl⟩,fun _ _ b => (notMem_empty _ b).elim⟩
  | @insert y S k ih =>
    let x : Λ := ⟨y,i (mem_insert_self _ _)⟩
    obtain ⟨U,b,⟨j,h⟩,a⟩ := ih ((subset_insert _ _).trans i)
    rw [card_insert_of_notMem k,pow_succ']
    let e : Fin 4 × Fin (4^S.card) ≃ Fin (4 * 4^S.card) := finProdFinEquiv
    refine ⟨fun j => slot x (e.symm j).1 * U (e.symm j).2,
      fun _ => .cons x k _ (b _),⟨e (3,j),?_⟩,?_⟩
    · simp only [Equiv.symm_apply_apply,h,mul_one]
      rfl
    intro A
    rw [← e.sum_comp,Fintype.sum_prod_type]
    have w : ∀ p : Fin 4, (∑ j, (slot x p * U j)*A*(slot x p*U j)ᴴ) =
        slot x p * (∑ j, U j * A * (U j)ᴴ) * (slot x p)ᴴ := by
      intro p
      simp only [Finset.mul_sum,Finset.sum_mul,conjTranspose_mul,Matrix.mul_assoc]
    simp only [Equiv.symm_apply_apply,w,slot_sum]
    exact central_smul (central_step (a A) x) _

end Equilibrium
end Gibbs
