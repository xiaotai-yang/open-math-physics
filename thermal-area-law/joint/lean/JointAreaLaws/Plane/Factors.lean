import JointAreaLaws.Lower.Windows
import JointAreaLaws.Plane.Bit

/-! Reading a subsystem up to an arbitrary computational-basis
bijection on each side preserves the reduced entropy. -/
noncomputable section
namespace JointAreaLaws.Plane
open Equiv Matrix Gibbs CkgGap Finset

variable {A B C U V X Y : Type}

def SameFibers (f : X → U) (g : X → V) := ∀ x y, f x = f y ↔ g x = g y

theorem identify {f : X → U} {g : X → V} (hf : Function.Surjective f)
    (hg : Function.Surjective g) (h : SameFibers f g) :
    ∃ e : U ≃ V, ∀ x, e (f x) = g x := by
  let P := Function.surjInv hf
  have he (x) : g (P (f x)) = g x := (h _ _).mp (Function.surjInv_eq hf _)
  have hi : Function.Injective (g ∘ P) := by
    intro u v huv
    obtain ⟨x,rfl⟩ := hf u
    obtain ⟨y,rfl⟩ := hf v
    exact (h _ _).mpr (by simpa only [Function.comp_apply,he] using huv)
  have hs : Function.Surjective (g ∘ P) := by
    intro v;obtain ⟨x,rfl⟩ := hg v;exact ⟨f x,he _⟩
  exact ⟨Equiv.ofBijective _ ⟨hi,hs⟩, he⟩

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

theorem entropy_transport [Nonempty X] [Nonempty Y] [Nonempty U] [Nonempty V]
    (ρ : State (U × V)) (e : X × Y ≃ U × V)
    (h : ∀ x y, (e x).1 = (e y).1 ↔ x.1 = y.1)
    (k : ∀ x y, (e x).2 = (e y).2 ↔ x.2 = y.2) :
    S (left (ρ.relabel e)) = S (left ρ) := by
  obtain ⟨L,hL⟩ := identify (f := (Prod.fst : X × Y → X)) (g := Prod.fst ∘ e)
    Prod.fst_surjective (Prod.fst_surjective.comp e.surjective) (fun _ _ => (h _ _).symm)
  obtain ⟨R,hR⟩ := identify (f := (Prod.snd : X × Y → Y)) (g := Prod.snd ∘ e)
    Prod.snd_surjective (Prod.snd_surjective.comp e.surjective) (fun _ _ => (k _ _).symm)
  have he (x y) : e (x,y) = (L x,R y) := (Prod.ext (hL (x,y)) (hR (x,y))).symm
  have hm : (left (ρ.relabel e)).mat = ((left ρ).relabel L).mat := by
    rw [left_mat,State.relabel_mat,State.relabel_mat,left_mat]
    ext x y
    simp only [submatrix_apply,matPtrace2,he]
    exact Equiv.sum_comp R fun z => ρ.mat (L x,z) (L y,z)
  rw [S_congr hm,S_relabel]

variable {D d : ℕ} {Λ : Box D d}

theorem region_eq [Nonempty X] [Nonempty Y] (ρ : State U) (e : U ≃ Λ.Config)
    (A : Λ.Region) (p : U ≃ X × Y)
    (h : ∀ x y, Λ.Agree A (e x) (e y) ↔ (p x).1 = (p y).1)
    (k : ∀ x y, Λ.Agree Aᶜ (e x) (e y) ↔ (p x).2 = (p y).2) :
    Λ.regionEntropy (ρ.relabel e.symm) A = S (left (ρ.relabel p.symm)) := by
  let t := p.symm.trans (e.trans (Λ.split A).symm)
  have hl (x y) : (t x).1 = (t y).1 ↔ x.1 = y.1 := by
    simpa only [t,trans_apply,apply_symm_apply,Box.agree_iff] using h (p.symm x) (p.symm y)
  have hr (x y) : (t x).2 = (t y).2 ↔ x.2 = y.2 := by
    simpa only [t,trans_apply,apply_symm_apply,Box.agree_out] using k (p.symm x) (p.symm y)
  let σ := Λ.onCut A (ρ.relabel e.symm)
  have he : (σ.relabel t).mat = (ρ.relabel p.symm).mat := by
    ext i j
    simp [σ,Box.onCut,State.relabel_mat,t]
  have hm : (left (σ.relabel t)).mat = (left (ρ.relabel p.symm)).mat := by rw [left_mat,he,left_mat]
  exact (entropy_transport σ t hl hr).symm.trans (S_congr hm)

end JointAreaLaws.Plane
