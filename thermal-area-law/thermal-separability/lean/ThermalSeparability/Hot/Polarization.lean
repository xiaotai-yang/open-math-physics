import ThermalSeparability.Hot.Block

/-!
A finite positive expansion of matrix units. The phases have modulus one.
The sum of the positive matrices is exactly 2d times the identity.
-/
noncomputable section
namespace ThermalSeparability.Hot
open Finset Matrix Gibbs JointAreaLaws
open scoped Matrix.Norms.L2Operator ComplexOrder
open Complex (I)

def phase (z : Fin 4) : ℂ := ![1, -1, I, -I] z

@[simp] theorem norm_phase (z : Fin 4) : ‖phase z‖ = 1 := by
  fin_cases z <;> simp [phase]

variable {α : Type} [DecidableEq α]

def ray (i j : α) (z : Fin 4) (k : α) : ℂ :=
  ((if i = k then 1 else 0) + (if j = k then phase z else 0)) / 2

set_option maxHeartbeats 800000 in
theorem reconstruct (i j : α) :
    (∑ z : Fin 4, phase z • ket (ray i j z)) = Matrix.single i j 1 := by
  ext a b : 1
  simp only [Matrix.sum_apply, Fin.sum_univ_four, smul_apply, smul_eq_mul,
    ket, vecMulVec_apply, Pi.star_apply, ray, single_apply, ite_and]
  split_ifs <;> simp [phase, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 800000 in
theorem rays_sum (i j : α) :
    (∑ z : Fin 4, ket (ray i j z)) =
      Matrix.single i i 1 + Matrix.single j j 1 := by
  ext a b : 1
  simp only [Matrix.sum_apply, Fin.sum_univ_four, Matrix.add_apply,
    ket, vecMulVec_apply, Pi.star_apply, ray, single_apply, ite_and]
  split_ifs <;> simp [phase, Complex.ext_iff] <;> norm_num

theorem rays_total [Fintype α] :
    (∑ i : α, ∑ j : α, ∑ z : Fin 4, ket (ray i j z)) =
      ((2 : ℂ) * Fintype.card α) • (1 : Op α) := by
  have h : ∑ i : α, Matrix.single i i (1:ℂ) = 1 := by
    ext a b : 1
    simp [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, ite_and, eq_comm]
  simp only [rays_sum, sum_add_distrib, sum_const, card_univ, h, ← Finset.smul_sum]
  rw [two_mul, _root_.add_smul, Nat.cast_smul_eq_nsmul]

variable {D d : ℕ} {Λ : Box D d} (x : Λ.Point)

abbrev Digit := Λ.Basis {x}
abbrev Color := Digit x × Digit x × Fin 4

def source (a : Color x) := ray a.1 a.2.1 a.2.2

def tile (a : Color x) : Op Λ.Config :=
  Λ.alg {x} (ket (source x a))

theorem tile_local (a : Color x) : Λ.Supported {x} (tile x a) := ⟨_,rfl⟩

theorem tile_star (a : Color x) : (tile x a)ᴴ = tile x a := by
  unfold tile
  change star (Λ.alg {x} _) = _
  rw [← map_star]
  exact congrArg (Λ.alg {x}) (ket_psd _).1

theorem tile_total :
    (∑ a : Color x, tile x a) = ((2 : ℂ) * Fintype.card (Digit x)) • (1 : Op Λ.Config) := by
  unfold tile
  rw [← map_sum]
  simp only [Fintype.sum_prod_type,source]
  rw [rays_total, map_smul, map_one]

theorem tiles_eq (i j : Digit x) :
    ∑ z : Fin 4, phase z • tile x (i,j,z) = Λ.lift {x} (Matrix.single i j 1) := by
  simp only [tile, source, ← map_smul, ← map_sum, reconstruct]
  rfl

end ThermalSeparability.Hot
