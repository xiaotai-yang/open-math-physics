import Gibbs.Layer.Sample

/-! # The range and incident interaction norm do not increase -/
noncomputable section
open Finset Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Layer
variable {d n r s k m : ℕ} {δ a b J : ℝ} {Λ X Y : Region d} {Q U V : Region n}
  {H : Sample d} {K : Sample n} {F : Family d} {x y : Site d} {z : Site n}
  {φ : Site d ↪ Site n} {i : Λ.map φ ⊆ Q}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

def Metric (φ : Site d ↪ Site n) : Prop :=
  ∀ {x y : Site d} {r}, Near r x y ↔ Near r (φ x) (φ y)

lemma Metric.small (w : Metric φ) (u : Small X r) : Small (X.map φ) r := by
  intro a i b j
  obtain ⟨x,l,rfl⟩ := mem_map.mp i
  obtain ⟨y,t,rfl⟩ := mem_map.mp j
  exact w.mp (u x l y t)

lemma range (w : Metric φ) (h : RangeOn H.sites H.D r) :
    RangeOn Q (lifted H φ) r := by
  intro U _ g
  by_contra t
  apply g
  rw [lifted,Assembly.make,Finset.sum_apply]
  refine sum_eq_zero fun X _ => ?_
  by_cases l : U = X.val.map φ
  · subst U
    have e : H.D X.val = 0 := by
      by_contra j
      exact t (w.small (h _ X.property j))
    rw [Assembly.at_support,e,map_zero]
  exact Assembly.away l _

lemma incident (φ : Site d ↪ Site n) (b : 0 ≤ J) (h : Incident H.sites H.D J) :
    Incident Q (lifted H φ) J := by
  intro z _
  apply (Assembly.incident_sum _ _ Q z).trans
  by_cases t : z ∈ H.sites.map φ
  · obtain ⟨x,l,rfl⟩ := mem_map.mp t
    have g := h x l
    rw [←sum_attach (supports H.sites)] at g
    refine le_trans (sum_le_sum fun X _ => ?_) g
    simp only [member]
    split
    · exact embed_norm _ _
    exact le_rfl
  refine le_trans (sum_nonpos fun X _ => ?_) b
  have g : z ∉ X.val.map φ := fun u => t (map_subset_map.mpr (mem_supports.mp X.property).2 u)
  exact (if_neg g).le


end Gibbs.Layer
