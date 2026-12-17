import Gibbs.Open3.FieldNorm
import Gibbs.Open3.Criteria

/-! # A common longitudinal field on a nonempty set of active qubits -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator Classical
namespace Gibbs.Open3
variable {d n : ℕ} {Λ E P : Region d} {S₀ : Sample d} {J : ℝ} {x : Site d} {a : Axis}
  {c : Site d → ℂ} {w : ℂ} {t m b r ε : ℝ} {z : ℂ} {P₀ : Paths d}

/-- A single strength w on every qubit of a nonempty region. The conditions
include a separate commutator test for each marked qubit. -/
structure Witness (S : Sample d) (P : Region d) (w : ℂ) : Prop where
  sites : P ⊆ S.sites
  active : P.Nonempty
  zero : partition (S.energy.mat + total S.sites (field P 2 (fun _ => w))) = 0
  commutator : ¬ Commute S.energy.mat (total S.sites (field P 2 (fun _ => w)))
  each : ∀ x ∈ P, ∀ h : x ∈ S.sites, ¬ Commute S.energy.mat (onsite S.sites (⟨x,h⟩,2))

lemma Witness.of_zero (h : Transverse S₀ E) (j : P ⊆ E)
    (q : partition (S₀.energy.mat + total S₀.sites (field P 2 (fun _ => w))) = 0) :
    Witness S₀ P w :=
  ⟨j.trans h.1,(h.subfield j q).1,q,(h.subfield j q).2,fun _ i _ => h.site (j i)⟩

lemma Witness.size (h : Witness S₀ P w) :
    Incident S₀.sites (field P 2 (fun _ => w)) J ↔ ‖w‖ ≤ J :=
  field_exact h.sites h.active _

lemma Witness.nonzero (h : Witness S₀ P w) : w ≠ 0 := by
  intro e
  have n := h.zero
  rw [field_zero h.sites (fun _ _ => e),add_zero] at n
  exact S₀.energy.partition_ne n

def CommonZeros (F : Family d) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ S ∈ F, ∃ P w, Witness S P w ∧ ‖w‖ ≤ δ

def ImaginaryZeros (F : Family d) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ S ∈ F, ∃ P w, Witness S P w ∧ ‖w‖ ≤ δ ∧ w.re = 0

lemma ImaginaryZeros.common {F : Family d} (h : ImaginaryZeros F) : CommonZeros F := by
  intro δ i
  obtain ⟨S,j,P,w,k,u,_⟩ := h δ i
  exact ⟨S,j,P,w,k,u⟩

lemma CommonZeros.onsite {F : Family d} (h : CommonZeros F) : OnsiteZeros F := by
  intro δ i
  obtain ⟨S,j,P,w,k,u⟩ := h δ i
  exact ⟨S,j,_,field_range,k.size.mpr u,k.zero,k.commutator⟩

def adjustFields (S : Sample d) (F P : Region d) (b r : ℝ) : Sample d :=
  (S.change (field F 2 (fun _ => b)) (field_real (fun _ => b))).change
    (field P 2 (fun _ => r)) (field_real (fun _ => r))

lemma Transverse.adjust (h : Transverse S₀ E) (F P : Region d) (b r : ℝ) :
    Transverse (adjustFields S₀ F P b r) E :=
  (h.add_z F (fun _ => b)).add_z P (fun _ => r)

lemma norm_imag (z : ℂ) : ‖(z.im:ℂ)*Complex.I‖ = |z.im| := by simp

end Gibbs.Open3
