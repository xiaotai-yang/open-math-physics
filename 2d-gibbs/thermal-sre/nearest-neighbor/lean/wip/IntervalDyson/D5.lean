import D4

noncomputable section
open Matrix Finset intervalIntegral MeasureTheory
open scoped Matrix.Norms.L2Operator Topology

namespace GibbsDepth

/-! ### Nested commutators -/

section NestedComm
variable {R : Type*} [Ring R]

/-- **Nested commutators.** `nestedComm [g₀, g₁, …, g_{k-1}] O = [g_{k-1}, …, [g₁, [g₀, O]] …]`, so the last letter of the
list is outermost. -/
def nestedComm (l : List R) (O : R) : R := l.foldl (fun X g => g * X - X * g) O

@[simp] theorem nestedComm_nil (O : R) : nestedComm [] O = O := rfl

theorem nestedComm_cons (g : R) (l : List R) (O : R) : nestedComm (g :: l) O = nestedComm l (g * O - O * g) := rfl

theorem nestedComm_append (l l' : List R) (O : R) : nestedComm (l ++ l') O = nestedComm l' (nestedComm l O) := by
  rw [nestedComm, List.foldl_append]; rfl

theorem nestedComm_concat (l : List R) (g : R) (O : R) :
    nestedComm (l ++ [g]) O = g * nestedComm l O - nestedComm l O * g := nestedComm_append l [g] O

@[simp] theorem nestedComm_zero (l : List R) : nestedComm l (0 : R) = 0 := by
  induction l with
  | nil => rfl
  | cons g l ih => rw [nestedComm_cons, mul_zero, zero_mul, sub_zero, ih]

theorem nestedComm_smul {𝕜 : Type*} [Monoid 𝕜] [DistribMulAction 𝕜 R] [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R]
    (c : 𝕜) (l : List R) (O : R) : nestedComm l (c • O) = c • nestedComm l O := by
  induction l generalizing O with
  | nil => rfl
  | cons g l ih => rw [nestedComm_cons, nestedComm_cons, ← ih, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- **The two sides of the commutators.** A nested commutator is a sum over the choices of a side for every letter. The
letters on the left stand in the reversed order, the latest first, and those on the right in the order of the list. Every
letter on the right, `σ j = true`, gives a sign. -/
theorem nestedComm_ofFn {k : ℕ} (g : Fin k → R) (O : R) : nestedComm (List.ofFn g) O =
    ∑ σ : Fin k → Bool, (-1 : ℤ) ^ #{j | σ j = true} •
      ((((List.finRange k).filter fun j => !σ j).reverse.map g).prod * O *
        (((List.finRange k).filter fun j => σ j).map g).prod) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : List.ofFn g = List.ofFn (fun j => g (Fin.castSucc j)) ++ [g (Fin.last k)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
    have h₁ : ∀ (σ : Fin k → Bool) (b : Bool), (((List.finRange (k + 1)).filter fun j =>
        !(Fin.snoc σ b : Fin (k + 1) → Bool) j).reverse.map g) =
          (if b then [] else [g (Fin.last k)]) ++
            ((List.finRange k).filter fun j => !σ j).reverse.map fun j => g (Fin.castSucc j) := fun σ b => by
      rw [List.finRange_succ_last, List.filter_append, List.reverse_append, List.map_append, List.filter_map]
      cases b <;> simp [Function.comp_def, List.map_reverse]
    have h₂ : ∀ (σ : Fin k → Bool) (b : Bool), (((List.finRange (k + 1)).filter fun j =>
        (Fin.snoc σ b : Fin (k + 1) → Bool) j).map g) =
          (((List.finRange k).filter fun j => σ j).map fun j => g (Fin.castSucc j)) ++
            (if b then [g (Fin.last k)] else []) := fun σ b => by
      rw [List.finRange_succ_last, List.filter_append, List.map_append, List.filter_map]
      cases b <;> simp [Function.comp_def]
    have h₃ : ∀ (σ : Fin k → Bool) (b : Bool), #{j | (Fin.snoc σ b : Fin (k + 1) → Bool) j = true} =
        #{j | σ j = true} + if b then 1 else 0 := fun σ b => by
      rw [Fin.univ_castSuccEmb, filter_cons, filter_map, ]
      cases b <;> simp [Function.comp_def]
    rw [e, nestedComm_concat, ih, ← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.snocEquiv_apply]
    sorry

end NestedComm

end GibbsDepth
