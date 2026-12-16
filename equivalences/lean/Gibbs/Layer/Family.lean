import Gibbs.Layer.Sites
import Gibbs.Layer.Bounds
import Gibbs.Small.Uncoupled

/-! # A single regular family for all placements and all cube widths -/
noncomputable section
open Finset Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Layer
variable {d n r s k m : ℕ} {δ a b J : ℝ} {Λ X Y : Region d} {Q U V : Region n}
  {H : Sample d} {K : Sample n} {F : Family d} {x y : Site d} {z : Site n}
  {φ : Site d ↪ Site n} {i : Λ.map φ ⊆ Q}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

structure Copy (H : Sample d) (K : Sample n) (φ : Site d ↪ Site n) : Prop where
  metric : Metric φ
  incl : H.sites.map φ ⊆ K.sites
  energy : K.energy.mat = put incl H.energy.mat

lemma copy (w : Metric φ) (i : H.sites.map φ ⊆ Q) (c : IsCube Q) :
    Copy H (pack H φ c) φ := ⟨w,i,physical i c⟩

def family (F : Family d) (n : ℕ) : Family n :=
  {K | ∃ H ∈ F, ∃ φ : Site d ↪ Site n, Metric φ ∧
    ∃ (Q : Region n) (c : IsCube Q), H.sites.map φ ⊆ Q ∧ K = pack H φ c}

lemma regular (v : Regular F) (n : ℕ) : Regular (family F n) := by
  obtain ⟨r,J,l⟩ := v
  refine ⟨r,J,l.nonneg,?_,?_⟩
  · rintro _ ⟨H,k,φ,w,Q,c,_,rfl⟩
    exact range w (l.range H k)
  rintro _ ⟨H,k,φ,_,Q,c,_,rfl⟩
  exact incident φ l.nonneg (l.incident H k)

abbrev rest (H : Sample d) (K : Sample n) (φ : Site d ↪ Site n) := K.sites \ H.sites.map φ

lemma Copy.target (h : Copy H K φ) :
    K.target.mat = ((H.target.prod (CKG.flat (Bits (rest H K φ))).gibbs).relabel
      (order h.incl)).mat := by
  let B := ((H.energy.pair (CKG.flat (Bits (rest H K φ)))).relabel (order h.incl))
  have b : K.energy.mat = B.mat := by
    rw [h.energy,left,Energy.relabel_mat,Energy.pair_mat,CKG.flat_mat]
    simp
  have g := Energy.gibbs_congr b
  unfold B at g
  rw [Energy.relabel_gibbs,Energy.pair_gibbs] at g
  exact g


end Gibbs.Layer
