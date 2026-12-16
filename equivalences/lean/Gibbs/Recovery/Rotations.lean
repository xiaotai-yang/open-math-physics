import Gibbs.Hamiltonian.Evolution
import Gibbs.Recovery.Transfer
import Gibbs.Quantum.Columns

/-! # Common conjugation on a column of operators -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs

variable {μ α κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype α]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

namespace Energy
variable (D : Energy μ)

def rotor (t : ℝ) := D.fromBasis (diagonal (fun i => phase (D.E i) t))

lemma rotor_action (t : ℝ) (A : Op μ) :
    D.rotate t A = D.rotor t * A * (D.rotor t)ᴴ := by
  apply D.toBasis_injective
  ext i j : 1
  rw [rotate_coord,phase_sub,toBasis_mul,toBasis_mul,toBasis_star,rotor,to_from,
    diagonal_conjTranspose,mul_diagonal,diagonal_mul,Pi.star_apply]
  ring

lemma rotor_unit (t : ℝ) : D.rotor t ∈ unitary (Op μ) := by
  have q (i : μ) : phase (D.E i) t * star (phase (D.E i) t) = 1 := by
    rw [← phase_sub,sub_self]
    simp [phase]
  constructor
  · apply D.toBasis_injective
    rw [toBasis_mul, toBasis_one, star_eq_conjTranspose, toBasis_star, rotor,
      to_from, diagonal_conjTranspose, diagonal_mul_diagonal]
    exact (congrArg diagonal (funext fun i => (mul_comm _ _).trans (q i))).trans diagonal_one
  · apply D.toBasis_injective
    rw [toBasis_mul, toBasis_one, star_eq_conjTranspose, toBasis_star, rotor,
      to_from, diagonal_conjTranspose, diagonal_mul_diagonal]
    exact (congrArg diagonal (funext q)).trans diagonal_one

end Energy

namespace Recovery

abbrev Col (μ α : Type*) := α → Op μ

def onCol (α : Type*) [Fintype α] (L : Generator μ) : Endo (Col μ α) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X i => L (X i)
    map_add' := fun _ _ => funext fun _ => map_add _ _ _
    map_smul' := fun c _ => funext fun _ => map_smul L c _ }

lemma onCol_apply (L : Generator μ) (X : Col μ α) (i : α) :
    onCol α L X i = L (X i) := rfl

lemma onCol_evolve (L : Generator μ) (t : ℝ) (X : Col μ α) (i : α) :
    evolution (onCol α L) t X i = flow L t (X i) := by
  let E := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : α => Op μ) i
  exact exp_intertwine E (L := (t:ℂ) • onCol α L) (M := (t:ℂ) • L)
    (fun _ => rfl) X

def turn (α : Type*) [Fintype α] (U : Op μ) : Endo (Col μ α) :=
  onCol α (LinearMap.toContinuousLinearMap {
    toFun := fun A => U*A*Uᴴ
    map_add' := fun A B => by rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun c A => by rw [Matrix.mul_smul, Matrix.smul_mul];rfl })

def left (α : Type*) [Fintype α] (U : Op μ) : Endo (Col μ α) :=
  onCol α (LinearMap.toContinuousLinearMap {
    toFun := fun A => U*A
    map_add' := fun A B => Matrix.mul_add U A B
    map_smul' := fun c A => by rw [Matrix.mul_smul];rfl })

def motion (α : Type*) [Fintype α] (H : Op μ) := onCol α (ham 1 H)

lemma motion_apply (H : Op μ) (X : Col μ α) (i : α) :
    motion α H X i = Complex.I • (H * X i - X i * H) := by
  rw [motion,onCol_apply,ham_apply,Complex.ofReal_one,one_mul]

lemma turn_apply (U : Op μ) (X : Col μ α) (i : α) :
    turn α U X i = U * X i * Uᴴ := rfl

lemma left_apply (U : Op μ) (X : Col μ α) (i : α) :
    left α U X i = U * X i := rfl

lemma evolution_turn (α : Type*) [Fintype α] (D : Energy μ) (t : ℝ) :
    evolution (motion α D.mat) t = turn α (D.rotor t) := by
  apply ContinuousLinearMap.ext
  intro X
  funext i
  rw [motion,onCol_evolve,turn_apply]
  exact D.rotor_action t _

lemma motion_unit (α : Type*) [Fintype α] {H : Op μ} (h : H.IsHermitian) (t : ℝ) :
    ∃ U ∈ unitary (Op μ), evolution (motion α H) t = turn α U := by
  let D := Energy.ofHermitian H h
  exact ⟨D.rotor t,D.rotor_unit t,by simpa only [D, Energy.ofHermitian_mat] using evolution_turn α D t⟩

end Recovery
end Gibbs
