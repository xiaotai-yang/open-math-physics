import Gibbs.Tables.Model
import Gibbs.Quantum.ProductEnergy
import Gibbs.Quantum.Pressure

/-!
# Boundary changes including a finite bath of arbitrary size

An exterior operator commutes with the full test algebra on the buffered
region. Its norm, internal range and bath coupling are unrestricted.
-/
noncomputable section
open Matrix Finset Real
open scoped Kronecker Matrix.Norms.L2Operator
namespace Gibbs

variable {d : ℕ} {Λ X Y : Region d} {m : ℕ}
abbrev Bath (m : ℕ) := Fin (m+1)

def Outside (X : Region d) (V : Op (Bits Λ × Bath m)) : Prop :=
  ∀ h : X ⊆ Λ, ∀ A : Op (Bits X), Commute V (localOp h A ⊗ₖ (1 : Op (Bath m)))

lemma Outside.mono {V : Op (Bits Λ × Bath m)} (h : Outside Y V)
    (u : X ⊆ Y) (k : Y ⊆ Λ) : Outside X V := by
  intro _ A
  have b := h k (localOp u A)
  rwa [localOp_trans] at b

structure Exterior (Λ X : Region d) where
  m : ℕ
  V : Op (Bits Λ × Bath m)
  herm : V.IsHermitian
  off : Outside X V

namespace Exterior
variable (E : Exterior Λ X) (D : Energy (Bits Λ))

def energy : Energy (Bits Λ × Bath E.m) :=
  Energy.ofHermitian ((D.mat ⊗ₖ (1 : Op (Bath E.m))) + E.V)
    ((embed_hermitian (leftOp _ _) D.hermitian).add E.herm)

@[simp] lemma energy_mat :
    (E.energy D).mat = (D.mat ⊗ₖ (1 : Op (Bath E.m))) + E.V :=
  Energy.ofHermitian_mat _ _

def value (A : Op (Bits Λ)) : ℂ :=
  (E.energy D).gibbs.mean (A ⊗ₖ (1 : Op (Bath E.m)))

lemma value_norm (A : Op (Bits Λ)) : ‖E.value D A‖ ≤ ‖A‖ :=
  ((E.energy D).gibbs.mean_bound _).trans (embed_norm (leftOp _ _) _)

def none (Λ X : Region d) (m : ℕ) : Exterior Λ X :=
  ⟨m,0,isHermitian_zero,fun _ _ => Commute.zero_left _⟩

@[simp] lemma none_value (m : ℕ) (A : Op (Bits Λ)) :
    (none Λ X m).value D A = D.gibbs.mean A := by
  apply Energy.bath_test
  rw [energy_mat]
  exact add_zero _

/-- Fixed exterior, two arbitrary Hermitian system Hamiltonians. -/
lemma value_change (K : Energy (Bits Λ)) (A : Op (Bits Λ)) :
    ‖E.value D A - E.value K A‖ ≤ ‖K.mat-D.mat‖ * ‖A‖ := by
  let f := leftOp (Bits Λ) (Bath E.m)
  have k : ‖(E.energy K).mat - (E.energy D).mat‖ ≤ ‖K.mat-D.mat‖ := by
    rw [energy_mat, energy_mat, add_sub_add_right_eq_sub]
    have u := embed_norm f (K.mat - D.mat)
    rw [map_sub] at u
    exact u
  exact ((E.energy D).test_lipschitz (E.energy K) (f A)).trans
    (mul_le_mul k (embed_norm f A) (norm_nonneg (f A)) (norm_nonneg (K.mat - D.mat)))

def shrink (u : Y ⊆ X) (h : X ⊆ Λ) : Exterior Λ Y :=
  ⟨E.m,E.V,E.herm,E.off.mono u h⟩

lemma shrink_value (u : Y ⊆ X) (h : X ⊆ Λ) (A : Op (Bits Λ)) :
    (E.shrink u h).value D A = E.value D A := rfl

end Exterior

/-- Every bounded test of a full marginal, with disconnected supports allowed. -/
def InsensitiveAt (S : Sample d) (I : Region d) (h : I ⊆ S.sites)
    (r : ℕ) (δ : ℝ) : Prop :=
  ∀ (E : Exterior S.sites (hood S.sites I r)) (A : Op (Bits I)),
    ‖E.value S.energy (localOp h A) - S.target.mean (localOp h A)‖ ≤ δ * ‖A‖

lemma InsensitiveAt.relax {S : Sample d} {I : Region d} {h : I ⊆ S.sites}
    {r s : ℕ} {δ ε : ℝ} (p : InsensitiveAt S I h r δ) (hrs : r ≤ s)
    (hδε : δ ≤ ε) : InsensitiveAt S I h s ε := by
  intro E A
  have k := p (E.shrink (hood_mono hrs) hood_sub) A
  rw [Exterior.shrink_value] at k
  exact k.trans (mul_le_mul_of_nonneg_right hδε (norm_nonneg A))

lemma insensitive_two (S : Sample d) (I : Region d) (h : I ⊆ S.sites) (r : ℕ) :
    InsensitiveAt S I h r 2 := by
  intro E A
  apply (norm_sub_le _ _).trans
  rw [two_mul]
  exact add_le_add ((E.value_norm S.energy _).trans (localOp_norm h A))
    ((S.target.mean_bound _).trans (localOp_norm h A))

end Gibbs
