import ThermalSeparability.Signals.Device
import ThermalSeparability.Canonical

/-! A local isometric approximation to the exact reset at an end.
It is supported on the end together with the available buffer. -/
noncomputable section
namespace ThermalSeparability.Signals
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Columns Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d R l p r : ℕ} {Λ : Box D d} {A C Z : Λ.Region} {b ε : ℝ}
  {ρ : State Λ.Config}

theorem end_operator (h : Disjoint Z A) (M : Op (Λ.Basis A)) :
    renameOp (endSplit Λ h).symm (sndOp (Λ.Basis Z × Λ.Basis (Aᶜ \ Z)) (Λ.Basis A) M) =
      Λ.alg A M := by
  ext x y : 1
  obtain ⟨⟨⟨z,j⟩,a⟩,rfl⟩ := (endSplit Λ h).surjective x
  obtain ⟨⟨⟨t,k⟩,b⟩,rfl⟩ := (endSplit Λ h).surjective y
  rw [snd_eq]
  change ((1:Op (Λ.Basis Z × Λ.Basis (Aᶜ \ Z))) ⊗ₖ M)
    ((endSplit Λ h).symm (endSplit Λ h _)) ((endSplit Λ h).symm (endSplit Λ h _)) =
    Λ.lift A M (endSplit Λ h _) (endSplit Λ h _)
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,ends_apply,ends_apply h t k b]
  simp only [lift,submatrix_apply,Equiv.symm_apply_apply,kroneckerMap_apply,Matrix.one_apply,
    Equiv.apply_eq_iff_eq,mul_comm]

theorem buffer_operator (h : Disjoint Z A) (M : Op (Λ.Basis (Aᶜ \ Z) × Λ.Basis A)) :
    renameOp (endSplit Λ h).symm (tailOp (Λ.Basis Z) _ _ M) =
      Λ.alg Zᶜ (renameOp (bg h).symm M) := by
  have hh := Strip.split_right Z (renameOp (bg h).symm M)
  ext x y : 1
  obtain ⟨⟨⟨z,j⟩,a⟩,rfl⟩ := (endSplit Λ h).surjective x
  obtain ⟨⟨⟨t,k⟩,b⟩,rfl⟩ := (endSplit Λ h).surjective y
  change tailOp (Λ.Basis Z) _ _ M ((endSplit Λ h).symm (endSplit Λ h _))
    ((endSplit Λ h).symm (endSplit Λ h _)) =
    Λ.alg Zᶜ _ (endSplit Λ h _) (endSplit Λ h _)
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,ends_apply',ends_apply' h t k b]
  have e := congrArg (fun X => X (z,bg h (j,a)) (t,bg h (k,b))) hh
  dsimp only at e
  rw [snd_eq] at e
  refine Eq.trans ?_ e.symm
  rw [tail_eq,submatrix_apply,Equiv.prodAssoc_apply,Equiv.prodAssoc_apply,
    kroneckerMap_apply,kroneckerMap_apply]
  congr 1
  change _ = M ((bg h).symm (bg h _)) ((bg h).symm (bg h _))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

def InRegion (Z : Λ.Region) {I : Type} (F : I → Op Λ.Config) :=
  ∀ i, Λ.Supported Z (F i)

theorem local_reset (hp : ρ.Faithful) (h : Disjoint Z A) (e : √(kms (ends Λ ρ h)) ≤ ε) :
    ∃ D : Device ρ (Λ.alg A) ε, InRegion Zᶜ D.near := by
  obtain ⟨T,ht⟩ := device (show (ends Λ ρ h).Faithful from faithful_relabel hp _)
  let W := (T.weaken e).relabel (endSplit Λ h).symm (Λ.alg A) (end_operator h)
  have g : ∃ D : Device ((ends Λ ρ h).relabel (endSplit Λ h).symm) (Λ.alg A) ε,
      InRegion Zᶜ D.near := by
    refine ⟨W,fun i => ?_⟩
    obtain ⟨M,k⟩ := ht i
    change Λ.Supported Zᶜ (renameOp (endSplit Λ h).symm (T.near i))
    rw [k,buffer_operator]
    exact ⟨_,rfl⟩
  rwa [ends,State.relabel_cancel] at g

theorem InRegion.mono {I : Type} {F : I → Op Λ.Config} (f : InRegion A F) (e : A ⊆ C) :
    InRegion C F := fun i => (f i).mono e

theorem InRegion.comm {I J : Type} {F : I → Op Λ.Config} {G : J → Op Λ.Config}
    (f : InRegion A F) (g : InRegion C G) (h : Disjoint A C) :
    ∀ i j, Commute (F i) (G j) := fun i j => (f i).comm (g j) h

theorem InRegion.lr {I J : Type} {F : I → Op Λ.Config} {G : J → Op Λ.Config}
    (f : InRegion A F) (g : InRegion A G) : InRegion A (Columns.lr F G) :=
  fun i => (f i.1).mul (g i.2)

end ThermalSeparability.Signals
