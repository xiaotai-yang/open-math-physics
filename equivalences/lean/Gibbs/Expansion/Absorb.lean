import Gibbs.Feedback.Inverse

/-! # Elimination of a remainder vanishing on the reference -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Expansion
open Register Purity Alignment Double Remote Direct Sandwich CompactChange
open Rotation FinitePatch Binning Reduction
open Feedback Weight

variable {d n m s k p q t : ℕ} {c C ε δ r b a z : ℝ} {F : Family d} {H : Sample d}
  {x y : Site d} {G : Layout d} {B : Bins r ε}
  {w : Vacuum (plus G)} {W : Op (Block H × G.V H.sites)} {T : State (G.V H.sites)}
  {O : H.sites → Joint H G} {N : H.sites → H.sites → Axis → ℝ → Joint H G}


def threshold (d p q : ℕ) : ℝ :=
  (6*Nearest.factor (p+need d p q)*Weight.budget d)⁻¹

lemma positive (d p q : ℕ) : 0 < threshold d p q :=
  inv_pos.mpr (mul_pos (mul_pos (by norm_num) (Nearest.factor_pos _)) (budget_pos d))

lemma small (d p q : ℕ) :
    3*(Nearest.factor (p+need d p q)*threshold d p q)*Weight.budget d ≤ 1/2 := by
  have v := budget_pos d
  have g := Nearest.factor_pos (p+need d p q)
  unfold threshold
  field_simp
  norm_num

variable {D : Layout d} {Λ : Region d} {v : Vacuum D} {E : Λ → Op (D.V Λ)}

lemma absorb
    (h : ∀ i : Λ, Tiny D i.val (p+need d p q) (threshold d p q) (E i))
    (g : ∀ i, E i * (v.state Λ).mat = 0) :
    ∃ U : Kernel Λ (D.V Λ), Control D Λ p q (3*3^q) U ∧
      ∀ A : Op (D.V Λ), ∀ R : Λ → Op (D.V Λ),
        (∀ i : Λ, miss v Λ {i.val} * A = (E i + R i) * A) →
        ∀ i : Λ, miss v Λ {i.val} * A = action U R i * A := by
  choose M m e using fun i => Nearest.resolve (h i) (g i)
  obtain ⟨U,l,t⟩ := Feedback.inverse (D:=D) (p:=p) (q:=q) m
    (mul_pos (Nearest.factor_pos _) (positive _ _ _)).le (small _ _ _)
  refine ⟨U,l,fun A R f i => ?_⟩
  let X : Λ → Op (D.V Λ) := fun i => miss v Λ {i.val} * A
  have r : stepMap M X = fun i => R i * A := by
    funext j
    change X j - action M X j = R j * A
    rw [sub_eq_iff_eq_add',show X j = _ from f j,e,Matrix.add_mul]
    simp only [action,X,Finset.sum_mul,Matrix.mul_assoc]
  have z := congrFun (t X) i
  rw [r] at z
  exact z.symm.trans (by simp only [action,Finset.sum_mul,Matrix.mul_assoc])

end Gibbs.Expansion
