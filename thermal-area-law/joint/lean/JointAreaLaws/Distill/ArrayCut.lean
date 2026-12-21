import JointAreaLaws.Distill.Array

/-! The tensor-product basis change factors on the two sides of the cut. -/
noncomputable section
namespace JointAreaLaws.Distill
open Finset Real Matrix Gibbs Equiv
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 65536

namespace Tiling
variable {m n d e R r : ℕ} {Λ : Box m d} {Γ : Box n e} {I : Type} [Fintype I] [DecidableEq I]
  (K : Tiling Λ Γ I)

variable {b : ℝ} (H : Λ.Local R b)

omit [DecidableEq I] [Fintype I] in
theorem cut_factors (A : Λ.Region) :
    ∃ (f : Γ.Basis (K.allRows A) ≃ (I → Λ.Basis A))
      (g : Γ.Basis (K.allRows A)ᶜ ≃ (I → Λ.Basis Aᶜ)),
    ∀ (z : Γ.Basis (K.allRows A) × Γ.Basis (K.allRows A)ᶜ) (i : I),
      K.view (Γ.split (K.allRows A) z) i = Λ.split A (f z.1 i,g z.2 i) := by
  let P := Γ.split (K.allRows A)
  let M (x : Γ.Config) (i : I) := (Λ.split A).symm (K.view x i)
  let u (x : Γ.Config) (i) := (M x i).1
  let v (x : Γ.Config) (i) := (M x i).2
  have hu : Function.Surjective u := by
    intro a
    refine ⟨K.view.symm (fun i => Λ.split A (a i,0)),?_⟩
    funext i; simp [u,M]
  have hv : Function.Surjective v := by
    intro a
    refine ⟨K.view.symm (fun i => Λ.split A (0,a i)),?_⟩
    funext i; simp [v,M]
  obtain ⟨f,hf⟩ := Plane.identify (f := Prod.fst ∘ P.symm)
    (Prod.fst_surjective.comp P.symm.surjective) hu (fun x y => by
      change (P.symm x).1 = (P.symm y).1 ↔ u x = u y
      rw [← Box.agree_iff,agree_all,funext_iff]
      exact forall_congr' fun i => Box.agree_iff)
  obtain ⟨g,hg⟩ := Plane.identify (f := Prod.snd ∘ P.symm)
    (Prod.snd_surjective.comp P.symm.surjective) hv (fun x y => by
      change (P.symm x).2 = (P.symm y).2 ↔ v x = v y
      rw [← Box.agree_out,agree_compl,funext_iff]
      exact forall_congr' fun i => Box.agree_out)
  refine ⟨f,g,?_⟩
  intro z i
  have he := hf (P z)
  have hh := hg (P z)
  simp only [Function.comp_apply,symm_apply_apply] at he hh
  rw [he,hh]
  exact ((Λ.split A).apply_symm_apply _).symm

theorem supply [Nonempty I] (h : K.Range R r) (A : Λ.Region) {u : ℝ}
    (hu : Supply (Λ.onCut A H.σ).mat u) :
    Supply (Γ.onCut (K.allRows A) (K.replicate H h).σ).mat (Fintype.card I * u) := by
  obtain ⟨f,g,he⟩ := K.cut_factors A
  have hh : (Γ.onCut (K.allRows A) (K.replicate H h).σ).mat =
      (tensor I (Λ.onCut A H.σ).mat).submatrix (f.prodCongr g) (f.prodCongr g) := by
    ext x y
    rw [Box.onCut,State.relabel_mat,submatrix_apply,K.gibbs]
    simp_rw [he]
    rw [Box.onCut,State.relabel_mat]
    rfl
  rw [hh]
  exact (hu.product I).transport f g

end Tiling
end JointAreaLaws.Distill
