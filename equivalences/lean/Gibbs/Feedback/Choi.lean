import Gibbs.Feedback.Positive
import Gibbs.CKG.Gram

/-! # Choi matrices and the closed cone of completely positive maps -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.Feedback
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B C X Y Z V W : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ}
def choi (T : Generator μ) : Op (μ × μ) :=
  Matrix.of fun i j => T (Matrix.single i.1 j.1 1) i.2 j.2

lemma entry (V : Op μ) (i j a b : μ) :
    (Vᴴ * Matrix.single i j (1 : ℂ) * V) a b = star (V i a) * V j b := by
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same,conjTranspose_apply,mul_one]
  · intro k _ ne
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ ne,zero_mul]
  · simp

lemma gram {α : Type} [Fintype α] (V : α → Op μ)
    (i j : μ × μ) :
    Kraus.apply V (Matrix.single i.1 j.1 1) i.2 j.2 =
      let R : Matrix α (μ × μ) ℂ := Matrix.of fun k p => V k p.1 p.2
      (Rᴴ * R) i j := by
  simp only [Kraus.apply,Matrix.sum_apply,entry]
  simp only [Matrix.mul_apply,conjTranspose_apply,of_apply]

theorem CP.choi (p : CP T) : (Feedback.choi T).PosSemidef := by
  cases p with
  | @mk α _ V v =>
  let R : Matrix α (μ × μ) ℂ := Matrix.of fun k p => V k p.1 p.2
  have e : Feedback.choi T = Rᴴ * R := by
    ext i j : 1
    rw [Feedback.choi,of_apply,v]
    exact gram V i j
  exact e.symm ▸ posSemidef_conjTranspose_mul_self R

theorem of_choi (p : (choi T).PosSemidef) : CP T := by
  obtain ⟨R,h⟩ := CKG.psd_factor p
  let V : μ × μ → Op μ := fun k => Matrix.of fun i a => R k (i,a)
  have u (i j : μ) : T (Matrix.single i j 1) = Kraus.apply V (Matrix.single i j 1) := by
    ext a b : 1
    exact (congrArg (fun X => X (i,a) (j,b)) h).trans (gram V (i,a) (j,b)).symm
  refine .mk V fun X => ?_
  have s : X = ∑ i, ∑ j, X i j • Matrix.single i j (1 : ℂ) := by
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using matrix_eq_sum_single X
  rw [s]
  simp only [map_sum,map_smul,u,Kraus.apply,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
  rw [Finset.sum_comm (f := fun (k : μ × μ) (i : μ) =>
    ∑ j, X i j • ((V k)ᴴ * Matrix.single i j 1 * V k))]
  exact sum_congr rfl fun i _ => sum_comm

end Gibbs.Feedback
