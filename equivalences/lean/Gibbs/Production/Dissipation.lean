import Gibbs.Production.Edge

/-! # The sign of the generator on every unitary -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

def Square (L : Generator μ) : Prop :=
  ∀ A : Op μ, (L (Aᴴ*A) - (L A)ᴴ*A - Aᴴ*L A).PosSemidef

lemma Square.sum {ι : Type} [Fintype ι] {T : ι → Generator μ} (h : ∀ i, Square (T i)) :
    Square (∑ i, T i) := by
  intro A
  simp only [ContinuousLinearMap.sum_apply,conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,
    ←sum_sub_distrib,←Matrix.nonneg_iff_posSemidef]
  exact sum_nonneg fun i _ => (h i A).nonneg

lemma real_part (S : State μ) (h : (0-Aᴴ-A).PosSemidef) : (S.mean A).re ≤ 0 := by
  have k := (Complex.nonneg_iff.mp (S.mean_nonneg h)).1
  rw [State.mean_diff,State.mean_diff,State.mean_zero,State.mean_star,Complex.star_def,
    Complex.sub_re,Complex.sub_re,Complex.zero_re,Complex.conj_re] at k
  linarith

lemma unit_sign (d : Square L) (u : L 1 = 0) (T : State μ) (v : U ∈ unitary (Op μ)) :
    (T.mean (Uᴴ*L U)).re ≤ 0 := by
  apply real_part
  rw [conjTranspose_mul,conjTranspose_conjTranspose,←u,
    ←show Uᴴ*U = 1 from v.1]
  exact d U

lemma edge_sign (p : B.Faithful) (q : S.Faithful) (d : Square L) (u : L 1 = 0)
    (h : z.re = 0) : 0 ≤ (path L B S z).re := by
  obtain ⟨T,e⟩ := edge_state p q h
  rw [path,e,Matrix.mul_assoc,Complex.neg_re]
  exact neg_nonneg.mpr (unit_sign d u T (edge_unit B S h))

end Gibbs.Production
