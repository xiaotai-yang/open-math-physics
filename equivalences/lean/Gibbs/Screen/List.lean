import Gibbs.Screen.Separated

/-! # Simultaneous decoupling for an arbitrary ordered geometric cover -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Screen
open Recovery Separation Remote Contraction Response
variable {d R r s m n b ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T M V P Y Z : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C K u v ε δ t : ℝ}
open Pieces
variable {A L N : ℕ} {l : List (Region d)} {good : Site d → Prop}

lemma Separated.plan (r : Separated A b N L good l) (k : Decays H C c) (p : 0 < C)
    (a : Gibbs.Bounds F R J) (v : H ∈ F)
    (h : Parameters d A b N R J C c δ) (z : 0 ≤ δ) (t : 6*δ ≤ ε)
    (j : U ⊆ H.sites) (m : cover l ⊆ U)
    (y : hood H.sites U (radius A b L) ⊆ S) (w : S ⊆ H.sites)
    {E B : Exterior H.sites S} {ρ : State H.Space} (u : Extends H B j ρ)
    (f : ∀ x, good x → Close H E (patch H.sites (radius A b L) x) δ)
    (g : ∀ x, good x → Close H B (patch H.sites (radius A b L) x) δ) :
    Plan (Marginals.sub ρ j) (Marginals.sub (changed H E) j) (fun _ => ε) l := by
  induction r with
  | nil => exact .nil
  | @cons P l x n hx gx o e r q D _ ih =>
    rw [cover,union_subset_iff] at m
    have i := m.1.trans j
    have H₁ := gap D H.sites
    refine .cons m.1 (H₁.mono_left (sub_hood i)) ?_ (ih m.2)
    obtain ⟨c₁,c₂⟩ := h o i ⟨x,hx⟩ r q (a.incident H v)
    have u₁ := fits (Λ := H.sites) (b := b) hx r e
    have u₂ : patch H.sites (radius A b L) x ⊆ S := by
      intro t l'
      obtain ⟨v',m'⟩ := near_patch.mp l'
      exact y (mem_hood.mpr ⟨v',x,m.1 hx,m'⟩)
    exact k.isolate p a v j m.1 m.2 H₁ ⟨x,hx⟩ (u₁.trans u₂) w u
      (fun {_} d => f x gx (d.trans u₁)) (fun {_} d => g x gx (d.trans u₁)) z t c₁ c₂

end Gibbs.Screen
