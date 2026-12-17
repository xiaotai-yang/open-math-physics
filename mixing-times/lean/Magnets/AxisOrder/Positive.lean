import Magnets.AxisOrder.Walsh

/-! # Entrywise signs and trace bounds in the two bases -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open scoped ComplexOrder
namespace AxisOrder
variable {E' I L : Finset (Edge d)} {K g h u₀ q : ℝ}
  {i j : Λ} {A B U V : Op (Bits Λ)}

lemma indicator {μ : Type} [DecidableEq μ] (p : μ → Prop) [DecidablePred p] :
    Pos (diagonal (fun s => if p s then 1 else 0) : Op μ) := by
  intro i j
  rw [diagonal_apply]
  split_ifs <;> simp

lemma flip_pos (i : Λ) : Pos (X i) := by
  intro s t
  rw [X,onsite_x]
  split <;> simp

lemma field_pos (i : Λ) : Pos (1+Z i) ∧ Pos (1-Z i) := by
  rw [Z,onsite_z,← diagonal_one,diagonal_add,diagonal_sub]
  constructor <;> intro s t <;> rw [diagonal_apply] <;> split_ifs <;>
    norm_num [Complex.nonneg_iff]

lemma signs (i j : Λ) : Pos (1 + Z i * Z j) ∧ Pos (1 - Z i * Z j) := by
  rw [Z,Z,onsite_z,onsite_z,diagonal_mul_diagonal,← diagonal_one,diagonal_add,diagonal_sub]
  constructor <;> intro s t <;> rw [diagonal_apply] <;> split_ifs <;>
    norm_num [Complex.nonneg_iff]

variable (W : Walsh Λ)

lemma bond_ok (i j : Λ) : Bright W.toFrame (bond i j) := by
  refine ⟨(signs i j).1,?_⟩
  rw [bond,map_add,map_one,map_mul,W.to_X,W.to_X]
  exact Pos.one.add ((flip_pos i).mul (flip_pos j))

lemma reset_ok (i : Λ) : Bright W.toFrame (reset i) := by
  refine ⟨Pos.one.add (flip_pos i),?_⟩
  rw [reset,map_add,map_one,W.to_Z]
  exact (field_pos i).1

lemma perm_ok (p : i ≠ j) : Bright W.toFrame (perm i j) := by
  have h : Pos (perm i j) := by
    rw [perm_formula p]
    exact (signs i j).1.add (((flip_pos i).mul (flip_pos j)).mul (signs i j).2)
  exact ⟨h,by rw [perm_view W p];exact h⟩

lemma bond_lower (i j : Λ) (h : Bright W.toFrame A) : tr A ≤ tr (bond i j * A) := by
  rw [bond,Matrix.add_mul,one_mul,tr_add]
  apply le_add_of_nonneg_right
  exact h.lower (by rw [map_mul,W.to_X,W.to_X]; exact (flip_pos i).mul (flip_pos j))

lemma flip_bound (h : Bright W.toFrame A) (x : Pos (1-W.view B)) :
    tr (B*A) ≤ tr A := by
  have k := tr_mono x h.dual
  rwa [one_mul,←map_mul,W.same,W.same] at k

lemma reset_upper (i : Λ) (h : Bright W.toFrame A) : tr (reset i*A) ≤ 4*tr A := by
  have j := flip_bound (B:=X i) W h (by rw [W.to_Z];exact (field_pos i).2)
  rw [reset,Matrix.add_mul,one_mul,tr_add]
  linarith only [h.trace,j]

lemma perm_upper (p : i ≠ j) (h : Bright W.toFrame A) : tr (perm i j * A) ≤ 4 * tr A := by
  have m := flip_bound (B:=X i*X j) W h (by rw [map_mul,W.to_Z,W.to_Z];exact (signs i j).2)
  have u : Pos (1+1+(X i*X j+X i*X j) - perm i j) := by
    rw [perm_formula p,show 1+1+(X i*X j+X i*X j) -
        (1+Z i*Z j+X i*X j*(1-Z i*Z j)) =
        (1-Z i*Z j)+X i*X j*(1+Z i*Z j) by
          rw [Matrix.mul_sub,Matrix.mul_add,mul_one];abel]
    exact (signs i j).2.add (((flip_pos i).mul (flip_pos j)).mul (signs i j).1)
  refine (tr_mono u h.direct).trans ?_
  simp only [Matrix.add_mul,one_mul,tr_add]
  linarith

end AxisOrder
end Magnets
