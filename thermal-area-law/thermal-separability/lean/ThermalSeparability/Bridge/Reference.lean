import ThermalSeparability.Bridge.Memory

/-! The restriction to C of the second half of the pure state is
the physical comparison matrix needed by the conversion theorem. -/
noncomputable section
namespace ThermalSeparability.Bridge
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Signals
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d R l p r : ℕ} {Λ : Box D d} {A C G : Λ.Region} {b ε : ℝ}
  (ρ : State Λ.Config) (h : Disjoint A G) (g : C ⊆ G)

theorem physical_trace {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
    (X : Matrix U (V × W) ℂ) :
    trace (physical X) = trace (Xᴴ * X) := by
  have e : matPtrace2 (physical X) = gram X := by
    ext i j : 1
    simp only [matPtrace2,physical,gram,Matrix.mul_apply,Fintype.sum_prod_type,of_apply,
      conjTranspose_apply]
  rw [←trace_matPtrace2,e,gram,trace_mul_comm]

def opposite (G : Λ.Region) := (Equiv.prodComm _ _).trans (Λ.split G)

theorem second_in (G : Λ.Region) (M : Op (Λ.Basis Gᶜ)) :
    renameOp (opposite G) (Λ.alg Gᶜ M) = fstOp _ _ M := by
  have h := Strip.split_right G M
  rw [snd_eq] at h
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  exact (congrArg (fun X => X (b,a) (d,c)) h).trans (mul_comm _ _)

theorem part_in (M : Op (Λ.Basis C)) :
    renameOp (opposite G) (Λ.alg C M) =
      sndOp _ _ (renameOp (part g).symm (fstOp _ _ M)) := by
  rw [included g]
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  exact congrArg (fun X => X (b,a) (d,c)) (first_in G _)

theorem other_reference (h : Disjoint A G) (g : C ⊆ G) :
    ∃ η : State ((Λ.Basis Gᶜ × Λ.Basis Gᶜ) × Λ.Basis C),
      η.mat = physical (vector ρ g) ∧ Reference ρ (Λ.alg Gᶜ) (Λ.alg C) η := by
  have hn : trace (physical (vector ρ g)) = 1 := by
    rw [physical_trace,purifies ρ h,trace_transpose,State.trace_mat]
  let η := State.ofMatrix (physical (vector ρ g)) (posSemidef_mul_conjTranspose_self _) hn
  have he : η.mat = physical (vector ρ g) := State.ofMatrix_mat _ _ _
  refine ⟨η,he,?_⟩
  intro a b u v c d
  rw [he,ref_trace ρ _ _ (opposite G) (part g) (second_in G) (part_in g)]
  rw [physical,gram,Matrix.mul_apply,Fintype.sum_prod_type]
  rfl

end ThermalSeparability.Bridge
