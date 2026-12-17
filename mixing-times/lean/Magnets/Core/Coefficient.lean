import Magnets.Core.Transport

/-! # Identifying the effective Pauli interaction on the pins -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

open Purity Remote Tiny ArrayModel
open scoped Kronecker
namespace Core
variable {F₀ F₁ : Site d → Embed Λ Four} {i j₀ : Λ}
  {a₁ : Op Four} {A₀ : Op Eight} {δ m : ℝ}

variable [Nonempty Λ]

def pinsTerm (c : Cells Λ Q) (e : Edge d) :=
  (-45/8:ℂ) • (1:Op (Bits Λ)) - (3/4:ℂ) • (bar c e.1 * bar c e.2)

lemma bar_local (i : x ∈ Q) (c : Cells Λ Q) : Supported (c.part x) (bar c x) :=
  Supported.onsite _ (key_local c i) _

lemma pins_self (i : e ∈ axial Q) (c : Cells Λ Q) : (pinsTerm c e).IsHermitian := by
  obtain ⟨a,b⟩ := (mem_axial.mp i).1
  have k := local_commute (bar_local a c) (bar_local b c) (c.disjoint _ a _ b (axial_ne i))
  have h (x : Site d) : (bar c x)ᴴ = bar c x := (onsite_hermitian _ _).eq
  rw [pinsTerm,IsHermitian,conjTranspose_sub,conjTranspose_smul,conjTranspose_smul,
    conjTranspose_one,conjTranspose_mul,h,h,k.eq]
  simp

lemma pins_local (i : e ∈ axial Q) (c : Cells Λ Q) :
    Supported (c.blocks (ends e)) (pinsTerm c e) := by
  obtain ⟨a,b⟩ := (mem_axial.mp i).1
  exact ((Supported.one _).scale _).sub
    ((((bar_local a c).weaken (c.of_mem (left_in _))).mul
      ((bar_local b c).weaken (c.of_mem (right_in _)))).scale _)

lemma pins_norm (c : Cells Λ Q) (e : Edge d) : ‖pinsTerm c e‖ ≤ 7 := by
  have h (x : Site d) : ‖bar c x‖ = 1 := onsite_norm _ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_one]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))).trans ?_
  rw [h,h];norm_num

namespace Prepared
variable (g₀ : Prepared c X F₀)
include g₀

lemma tensor (i : e ∈ axial Q) :
    (g₀.bond i).joint (coreC ⊗ₖ coreC) =
      (-3:ℂ) • (pair (atCore F₀ coreP) e * (bar c e.1 * bar c e.2)) := by
  obtain ⟨a,b⟩ := (mem_axial.mp i).1
  have h := local_commute (bar_local a c)
    (((g₀.reg _ b).localize coreP).weaken inter_subset_left)
    (c.disjoint _ a _ b (axial_ne i))
  rw [(g₀.bond i).test,c_orient,map_smul,map_smul,g₀.sign _ a,g₀.sign _ b,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,amp_sq,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul Complex.I Complex.I,Complex.I_mul_I,smul_smul,pair,atCore,atCore,
    ←Matrix.mul_assoc _ (F₀ e.2 coreP),Matrix.mul_assoc _ (bar c e.1),h.eq]
  simp only [Matrix.mul_assoc,mul_neg_one]

lemma compressed (i : e ∈ axial Q) :
    let t := pair (atCore F₀ coreP) e
    t * (g₀.bond i).joint cubic * t = t * pinsTerm c e * t := by
  have h : (pair (atCore F₀ coreP) e) * (pair (atCore F₀ coreP) e) =
      pair (atCore F₀ coreP) e := by
    rw [pair_eq (g₀.bond i),←map_mul,blockP,←mul_kronecker_mul,projP.sq]
  dsimp only
  rw [cubic,map_add,map_smul,map_smul,map_one,g₀.tensor i,pinsTerm,
    Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_smul,←Matrix.mul_assoc _ (pair _ _),h]
  simp only [Matrix.smul_mul,Matrix.add_mul,Matrix.sub_mul]
  module

end Prepared
end Core
end Chiral
end Magnets
