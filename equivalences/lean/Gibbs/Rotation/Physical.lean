import Gibbs.Rotation.Idle

/-! # Doubled data and product auxiliary marginals -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
variable {d z M r t : ℕ} {Λ I S W T P Q X Y : Region d} {p : Site d}
  {D : Layout d} {v : Vacuum D} {ρ : State (D.V Λ)}
  {i : I ⊆ Λ} {A B U V : Op (D.V Λ)} {δ ε η : ℝ}
  {b : Site d → Op (D.V Λ)}
variable {G : Layout d} {j : T ⊆ Λ} {a s : ℕ}
  {Ω : Op (D.V Λ × G.V Λ)} {w : Vacuum (D.pair G)}
  {H : Sample d} {F : Family d}

lemma separated_data {i : I ⊆ H.sites} {j : T ⊆ H.sites} (p : Double.product H i a δ)
    (l : T ⊆ H.sites \ hood H.sites I a) (u : Disjoint I T) :
    Split (reference H) ((Layout.data d).apart i j u) δ := by
  let q : H.sites \ hood H.sites I a ⊆ H.sites := sdiff_subset
  have h : Split (reference H) (Purity.separate i q (exterior_disjoint i a)) δ :=
    pair_distance (RealForm.localOp i) (RealForm.localOp q) _ p
  exact h.narrow (sites l) (sites_trans l q) (Purity.separate i j u)

lemma paired_test {σ : State (D.V Λ)} {τ : State (G.V Λ)}
    (u : Disjoint I T)
    (x : Split σ (D.apart i j u) δ) (y : Split τ (G.apart i j u) 0)
    {A B : Op (D.V Λ × G.V Λ)}
    (a : Local (D.pair G) i A) (b : Local (D.pair G) j B)
    (m : ‖A‖ ≤ 1) (n : ‖B‖ ≤ 1) :
    ‖(σ.prod τ).mean (A*B) - (σ.prod τ).mean A * (σ.prod τ).mean B‖ ≤ δ := by
  obtain ⟨X,rfl⟩ := a
  obtain ⟨Y,rfl⟩ := b
  have l : ‖X‖ ≤ 1 := (local_norm _ _).trans m
  have r : ‖Y‖ ≤ 1 := (local_norm _ _).trans n
  exact ((x.pair y).bound l r).trans_eq (add_zero _)

lemma closer (a : Apart z I T) (l : r+s+r ≤ z) :
    Apart s (hood Λ I r) (hood Λ T r) := by
  intro x i y j t
  obtain ⟨_,u,h,v⟩ := mem_hood.mp i
  obtain ⟨_,b,g,m⟩ := mem_hood.mp j
  exact a u h b g (((v.trans t).trans m.symm).mono l)

lemma away_disjoint (a : Apart z I T) : Disjoint I T := by
  apply disjoint_left.mpr
  exact fun x b c => a x b x c (near_self _ _)

lemma between (a : Apart z I T) (l : r+r ≤ z) :
    Disjoint (hood Λ I r) (hood Λ T r) :=
  away_disjoint (closer (s := 0) a (by omega))

end Rotation
end Gibbs
