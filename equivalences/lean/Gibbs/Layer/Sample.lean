import Gibbs.Layer.Local

/-! # Embedding an entire interaction table with its assigned supports -/
noncomputable section
open Finset Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Layer
variable {d n r s k m : ℕ} {δ a b J : ℝ} {Λ X Y : Region d} {Q U V : Region n}
  {H : Sample d} {K : Sample n} {F : Family d} {x y : Site d} {z : Site n}
  {φ : Site d ↪ Site n} {i : Λ.map φ ⊆ Q}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

abbrev label (H : Sample d) := ↥(supports H.sites)

def lifted (H : Sample d) (φ : Site d ↪ Site n) :=
  Assembly.make (fun X : label H => X.val.map φ)
    (fun X => renameOp (bits φ X.val) (H.D X.val))

def pack (H : Sample d) (φ : Site d ↪ Site n) (c : IsCube Q) : Sample n where
  sites := Q
  cube := c
  D := lifted H φ
  herm := Assembly.hermitian _ _ (fun X =>
    embed_hermitian _ (H.herm X.val X.property)) Q

lemma physical (i : H.sites.map φ ⊆ Q) (c : IsCube Q) :
    (pack H φ c).energy.mat = put i H.energy.mat := by
  have g (X : label H) := mem_supports.mp X.property
  have t (X : label H) : X.val.map φ ⊆ Q := (map_subset_map.mpr (g X).2).trans i
  rw [Sample.energy_mat,Sample.energy_mat]
  change total Q (lifted H φ) = _
  rw [lifted,Assembly.retain _ _ t (fun X => (g X).1.map),total,←sum_attach (supports H.sites),map_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [term_eq (g X).2,local_put]
  rfl


end Gibbs.Layer
