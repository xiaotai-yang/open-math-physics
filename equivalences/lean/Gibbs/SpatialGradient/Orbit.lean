import Gibbs.Deflection.Uniform
import Gibbs.Readout.Signal
import Gibbs.Weight.Range

/-! # Truncation of one physical Pauli orbit -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.SpatialGradient
open CkgGap Response Weight
variable {μ : Type} [Fintype μ] [DecidableEq μ] {D : Energy μ} {X Y P A B : Op μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u a M L : ℝ} {x y z : Site d} {U V : Op H.Space}

abbrev spin (H : Sample d) (i : H.sites) (j : Axis) (t : ℝ) :=
  H.energy.rotate t (onsite H.sites (i,j))

lemma spin_bound (i : H.sites) (j : Axis) (t : ℝ) :
    ‖spin H i j t‖ ≤ 1 := (H.energy.rotate_norm _ _).trans_eq (onsite_norm _ _)

lemma far (k : r+s < sep x y) :
    Disjoint (patch Λ r x) (patch Λ s y) := by
  refine disjoint_left.mpr fun z g h => ?_
  exact (not_le.mpr k) (short ((near_patch.mp g).2.trans (near_patch.mp h).2.symm))

lemma commute {A B : Op (Bits Λ)} (i : I ⊆ Λ) (j : Q ⊆ Λ)
    (p : Supported I A) (q : Supported Q B) (h : Disjoint I Q) : Commute A B := by
  obtain ⟨X,rfl⟩ := Central.support p i
  obtain ⟨Y,rfl⟩ := Central.support q j
  exact localOp_disjoint i j h _ _

theorem truncation (w : Bounds F R J) :
    ∃ C : ℝ, 0 < C ∧ ∀ H ∈ F, ∀ (i : H.sites) (j : Axis) (t : ℝ) (r : ℕ),
      ∃ B : Op H.Space, Supported (patch H.sites r i.val) B ∧
      ‖spin H i j t - B‖ ≤ C * exp (-(1/2)*r) * exp (4*hamCost d R J*|t|) := by
  obtain ⟨C,k,q⟩ := localized_tail d zero_lt_one
  refine ⟨8*C,by positivity,?_⟩
  intro H m i j t r
  obtain ⟨b,o,e⟩ := sign_choice t
  let A := renameOp (readBit i.val) (pauli j)
  have v := ham_propagate (w.range H m) (w.incident H m) w.nonneg H.herm o
    (singleton_nonempty i.val) (singleton_subset_iff.mpr i.property) A (abs_nonneg t)
  rw [← H.energy_mat,Energy.flow_eq_rotate,e] at v
  obtain ⟨B,y⟩ := q _ (by positivity) v r
  have l : ‖A‖ ≤ 1 := (embed_norm _ _).trans_eq (pauli_norm _)
  refine ⟨_,Supported.of_local hood_sub B,y.trans ?_⟩
  rw [card_singleton,Nat.cast_one,mul_one]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 8)) (exp_nonneg _))
    (by positivity)).trans_eq (by ring)

end Gibbs.SpatialGradient
