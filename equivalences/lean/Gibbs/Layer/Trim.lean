import Gibbs.Layer.Average

/-! # Delete all idle sites in a test without changing any buffered expectation -/
noncomputable section
open Finset Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Layer
variable {d n r s k m : ℕ} {δ a b J : ℝ} {Λ X Y : Region d} {Q U V : Region n}
  {H : Sample d} {K : Sample n} {F : Family d} {x y : Site d} {z : Site n}
  {φ : Site d ↪ Site n} {i : Λ.map φ ⊆ Q}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

lemma average (h : Copy H K φ) (u : U ⊆ K.sites) (r : ℕ)
    (A : Op K.Space) (v : Supported U A) {Z : Region n} (j : Z ⊆ U \ H.sites.map φ) :
    ∃ B, Supported U B ∧ Central Z B ∧ ‖B‖ ≤ ‖A‖ ∧
      ∀ E : Exterior K.sites (hood K.sites U r), E.value K.energy A = E.value K.energy B := by
  induction Z using Finset.induction_on with
  | empty => exact ⟨A,v,fun _ g => (notMem_empty _ g).elim,le_rfl,fun _ => rfl⟩
  | @insert z Z q ih =>
    obtain ⟨B,y,w,l,e⟩ := ih ((subset_insert z Z).trans j)
    obtain ⟨f,g⟩ := mem_sdiff.mp (j (mem_insert_self z Z))
    let x : K.sites := ⟨z,u f⟩
    refine ⟨twirl x B,(y.twirl x).weaken (erase_subset _ _),?_,(twirl_norm _ _).trans l,?_⟩
    · intro i k
      rcases mem_insert.mp k with a|a
      · rw [show i = x from Subtype.ext a]
        exact twirl_central _ _
      exact (w i a).twirl_other (fun b => q (show x.val ∈ Z from b.symm ▸ a))
    intro E
    have m (a : Axis) := fixed h E hood_sub (z:=x) (sub_hood u f) g a
    exact (e E).trans ((m 0 B).trans (m 2 _))

def source (H : Sample d) (φ : Site d ↪ Site n) (U : Region n) :=
  H.sites.filter (fun x => φ x ∈ U)

lemma source_sub : source H φ U ⊆ H.sites := filter_subset _ _

lemma in_source : x ∈ source H φ U ↔ x ∈ H.sites ∧ φ x ∈ U := mem_filter


end Gibbs.Layer
