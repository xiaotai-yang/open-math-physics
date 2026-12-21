import JointAreaLaws.Port.Guard

/-! The auxiliary absent label is useful for numerical error analysis. A zero selector excludes it from every unperturbed operator. -/
noncomputable section
namespace JointAreaLaws.Port
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Channel Process Kernel Loop Boundary
variable {I J X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] {n d : ℕ} [NeZero d]
    {E : Finset I → Energy (I → X × Y × Z)} {P : I → Data d J X Y Z}
    {p : Perm I} {B : I → Op (Z × Y)} {z : ℂ} {r c w u : ℝ}

def Physical (p : Perm I) (s : I → J → ℂ) (T : I → Tile J X) (j : J) (t C M : ℝ) :=
  ∀ S : Finset I,∀ a b : I → J,sx t (evaluate p (modify p s S j a b T)) ≤ C^S.card*M

def exclude (_ : I) (j : Bool × J) : ℂ := if j.1 then 0 else 1

def raw (T : FlagTile J X) : Tile (Bool × J) X := fun l r => T l.1 r.1 l.2 r.2

def gate (s : I → J → ℂ) (T : I → Tile J X) (i : I) : Tile J X := fun a b => s i a • T i a b

omit [Fintype X] [DecidableEq X] [Nonempty X] in
theorem regular_value (p : Perm I) (T : I → FlagTile J X) (S : Finset I) (j : J)
    (a b : I → Bool × J) :
    evaluate p (modify p exclude S (true,j) a b (fun i => raw (T i))) =
      evaluate p (openFlag p S S j a b T) := by
  let e : (I → Bool × J) ≃ (I → Bool) × (I → J) := arrowProdEquivProdArrow _ _ _
  rw [evaluate,← e.symm.sum_comp,Fintype.sum_prod_type,sum_eq_single (bits I S),evaluate]
  · refine sum_congr rfl fun f _ => ?_
    congr 1;funext i
    change modify _ _ _ _ _ _ _ _ (bits I S i,f i) (bits I S (p i),f (p i)) = _
    by_cases hi : i ∈ S <;> by_cases hg : p i ∈ S <;>
      simp [modify,exclude,openTile,atLabel,hi,hg,raw,openFlag,bits]
  · intro g _ hg
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hg
    apply sum_eq_zero
    intro f _
    ext x y
    rw [tensor_entry]
    refine prod_eq_zero (mem_univ i) ?_
    change modify _ _ _ _ _ _ _ _ (g i,f i) (g (p i),f (p i)) _ _ = 0
    by_cases hs : i ∈ S <;> cases he : g i <;>
      simp [modify,openTile,exclude,hs,he,bits] at hi ⊢
  simp

omit [Fintype X] [DecidableEq X] [Nonempty X] in
theorem base_value [Nonempty J] (p : Perm I) (T : I → FlagTile J X) :
    evaluate p (gate exclude (fun i => raw (T i))) = evaluate p (fun i => T i false false) := by
  · let j : J := Classical.arbitrary J
    simpa [gate,modify,openTile,openFlag,bits,atLabel] using
      regular_value p T ∅ j (fun _ => (false,j)) (fun _ => (false,j))

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem chain (p : Perm I) (B : I → Op (Z × Y)) (P : I → Data d J X Y Z) (j : J) (n : ℕ) :
    Data.chainOp n p B P =
      renameOp (order p X Y Z) (evaluate p (gate exclude (fun i => raw (tables n p B P j i)))) := by
  letI : Nonempty J := ⟨j⟩
  rw [base_value p (tables n p B P j),Data.chainOp,Loop.assemble_eq];rfl

theorem physical (h : Stable n p B P E z r c) (ht : ticks n*z.re ≤ 1/2)
    (hw : 0 < w) (hw' : w ≤ 1) (he : Fintype.card I*(r/w) ≤ 1)
    (hu : total w E univ ≤ exp u * (E ∅).Z) (j : J) :
    Physical p exclude (fun i => raw (tables n p B P j i)) (true,j) (ticks n*z.re) (c^3*w⁻¹)
      (exp (2+u*(ticks n*z.re))*Process.volume (E ∅) (ticks n*z.re)) := by
  intro S a b
  rw [regular_value p (tables n p B P j)]
  have hh := h.bound j (le_refl S) a b
  obtain ⟨_,_,_,hc,_⟩ := h.spec
  have hn := zero_le_one.trans h.one
  rw [mul_pow,mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left (Boundary.compare h.nn hw hw'
    (mul_nonneg (Nat.cast_nonneg _) hc.time.le) ht he hu S) (by positivity))


end JointAreaLaws.Port
