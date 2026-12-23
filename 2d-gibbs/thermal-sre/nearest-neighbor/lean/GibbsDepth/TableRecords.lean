import GibbsDepth.SparseExpansion
import GibbsDepth.ClassicalDigits
import GibbsDepth.ResidualBlocks

/-!
# Scalars from tables that are distributed over the box

The coefficients of the expansions contain numbers like `1 / m!`, `1 / x` or the moments of a kernel, where
the argument can be as large as the budget. There is no table for them in one small circuit. But the processor
of a site may depend on the site in any way. So a record can carry the scalar `F(u, v, j)` as its operation,
where `u` and `v` are the digits of its position and `j` are a few more digits. At a fixed site only the table
over `j` is left.

* `digitSite_injective`: the position of a record determines the digits of the position.
* `exists_table_processor`: the processors for the operations `F(u, v, j) • 1`, in the form of
  `PathSum.Small`.
* `pairNum u v`: the number with the digits `u` and `v`. It takes all values below `q ^ (2 a)` exactly once
  (`pairNum_injective`, `exists_pairNum`). `exists_number_processor`: the operations `f(pairNum u v, j) • 1`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase

section Digits
variable {q a : ℕ} [NeZero q]

theorem digitNum_lt (w : Word (Fin a) q) : digitNum w < q ^ a := by
  rw [digitNum, ← lexNum_val]
  exact (lexNum q a w).isLt

/-- The position of a record determines its digits. -/
theorem digitSite_injective {L : ℕ} [NeZero L] (hL : q ^ a ≤ L) (o : Site L) {u v u' v' : Word (Fin a) q}
    (h : digitSite o u v = digitSite o u' v') : u = u' ∧ v = v' := by
  have h1 (w w' : Word (Fin a) q) (h : (digitNum w : ZMod L) = digitNum w') : w = w' := by
    have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
    rw [Nat.mod_eq_of_lt ((digitNum_lt w).trans_le hL), Nat.mod_eq_of_lt ((digitNum_lt w').trans_le hL),
      digitNum, digitNum, ← lexNum_val, ← lexNum_val] at h2
    exact (lexNum q a).injective (Fin.ext h2)
  have h3 := Prod.ext_iff.mp h
  exact ⟨h1 _ _ (add_left_cancel h3.1), h1 _ _ (add_left_cancel h3.2)⟩

/-- The number with the digits `u` of the first and `v` of the second coordinate. -/
def pairNum (u v : Word (Fin a) q) : ℕ := digitNum u * q ^ a + digitNum v

theorem pairNum_injective {u v u' v' : Word (Fin a) q} (h : pairNum u v = pairNum u' v') :
    u = u' ∧ v = v' := by
  have h0 (w w' : Word (Fin a) q) (h : digitNum w = digitNum w') : w = w' := by
    rw [digitNum, digitNum, ← lexNum_val, ← lexNum_val] at h
    exact (lexNum q a).injective (Fin.ext h)
  have h1 := congrArg (· / q ^ a) h
  have h2 := congrArg (· % q ^ a) h
  have hq : 0 < q ^ a := pow_pos (NeZero.pos q) a
  simp only [pairNum, mul_comm _ (q ^ a), Nat.mul_add_div hq, Nat.div_eq_of_lt (digitNum_lt _), add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (digitNum_lt _)] at h1 h2
  exact ⟨h0 _ _ h1, h0 _ _ h2⟩

/-- All numbers below `q ^ (2 a)` are positions. -/
theorem exists_pairNum {x : ℕ} (hx : x < q ^ (2 * a)) : ∃ u v : Word (Fin a) q, pairNum u v = x := by
  have hq : 0 < q ^ a := pow_pos (NeZero.pos q) a
  have h1 : x / q ^ a < q ^ a := by
    rw [Nat.div_lt_iff_lt_mul hq, ← pow_add, ← two_mul]
    exact hx
  refine ⟨(lexNum q a).symm ⟨_, h1⟩, (lexNum q a).symm ⟨_, Nat.mod_lt x hq⟩, ?_⟩
  rw [pairNum, digitNum, digitNum, ← lexNum_val, ← lexNum_val, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    mul_comm]
  exact Nat.div_add_mod x (q ^ a)

end Digits

/-- **Tables on sites.** The operation of a record is a scalar `F u v j` of modulus at most one. The digits
`u` and `v` are those of its position, and `j` are the digits at the places `e`. For every site there is a
processor, as in `PathSum.Small`. The cost is a power of the number of the values of `j`. -/
theorem exists_table_processor {L q a b : ℕ} [NeZero L] [NeZero q] (hq : 2 ≤ q) (hL : q ^ a ≤ L) (o : Site L)
    (px py : Fin a → Fin b) {B' : Type*} [Fintype B'] [DecidableEq B'] (e : B' ↪ Fin b)
    {F : Word (Fin a) q → Word (Fin a) q → Word B' q → ℂ} (hF : ∀ u v j, ‖F u v j‖ ≤ 1) {S : ℕ}
    (hS : synthDepth q (Fintype.card B' + 1) ≤ S) (Q : Finset (Site L)) (x : Site L) :
    ∃ A : Word (Fin b) q → Op (nbhd {x} S ∩ Q : Finset (Site L)) q, HasBlock S S 1 (choice A) ∧
      ∀ w, readSite o px py w = x →
        F (fun i => w (px i)) (fun i => w (py i)) (fun j => w (e j)) • (1 : Op (Site L) q) =
          embed (nbhd {x} S ∩ Q) (A w) := by
  have hS1 : 1 ≤ S := (GateBlocks.one_le_synthDepth q _).trans hS
  have key (f : Word B' q → ℂ) (hf : ∀ j, ‖f j‖ ≤ 1) : HasBlock S S 1 (choice fun w : Word (Fin b) q =>
      f (fun j => w (e j)) • (1 : Op (nbhd {x} S ∩ Q : Finset (Site L)) q)) :=
    (TermLabels.hasBlock_table hq e hf).mono hS hS1
  by_cases h : ∃ w₀ : Word (Fin b) q, readSite o px py w₀ = x
  · obtain ⟨w₀, hw₀⟩ := h
    refine ⟨_, key (F (fun i => w₀ (px i)) fun i => w₀ (py i)) (hF _ _), fun w hw => ?_⟩
    obtain ⟨h1, h2⟩ := digitSite_injective hL o (hw.trans hw₀.symm)
    rw [h1, h2, map_smul, map_one]
  · exact ⟨_, key (fun _ => 0) (by simp), fun w hw => absurd ⟨w, hw⟩ h⟩

/-- **Tables for functions of a large number.** The position of a record is a number `x < q ^ (2 a)`, and the
operation is the scalar `f x j` with a few more digits `j`. This covers for example `1 / x`, `1 / x!`, and the
moments of a kernel, divided by their bounds. -/
theorem exists_number_processor {L q a b : ℕ} [NeZero L] [NeZero q] (hq : 2 ≤ q) (hL : q ^ a ≤ L) (o : Site L)
    (px py : Fin a → Fin b) {B' : Type*} [Fintype B'] [DecidableEq B'] (e : B' ↪ Fin b)
    {f : ℕ → Word B' q → ℂ} (hf : ∀ x j, ‖f x j‖ ≤ 1) {S : ℕ} (hS : synthDepth q (Fintype.card B' + 1) ≤ S)
    (Q : Finset (Site L)) (x : Site L) :
    ∃ A : Word (Fin b) q → Op (nbhd {x} S ∩ Q : Finset (Site L)) q, HasBlock S S 1 (choice A) ∧
      ∀ w, readSite o px py w = x →
        f (pairNum (fun i => w (px i)) fun i => w (py i)) (fun j => w (e j)) • (1 : Op (Site L) q) =
          embed (nbhd {x} S ∩ Q) (A w) :=
  exists_table_processor hq hL o px py e (F := fun u v j => f (pairNum u v) j) (fun _ _ _ => hf _ _) hS Q x

end GibbsDepth
