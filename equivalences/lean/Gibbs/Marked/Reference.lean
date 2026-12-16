import Gibbs.Marked.Connectivity

/-! # Discarding all reference terms outside the enlarged support -/
noncomputable section
open Finset Gibbs.Mask Gibbs.Dilute Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical
namespace Gibbs.Marked
variable {d r R k b : ℕ} {Λ X Y U T : Region d} {D V : Interaction d}
  {A B : Op (Bits Λ)} {J δ t : ℝ} {I : Finset (Region d)} {box : Region d → Region d}

structure Base (Λ : Region d) (D : Interaction d) (k : ℕ) (J : ℝ) : Prop where
  cube : IsCube Λ
  herm : HermitianOn Λ D
  pos : 1 ≤ k
  nonneg : 0 ≤ J
  range : RangeOn Λ D k
  incident : Incident Λ D J
  commute : ∀ X ∈ supports Λ, ∀ Y ∈ supports Λ, Commute (term Λ D X) (term Λ D Y)

def core (Λ : Region d) (D : Interaction d) (X : Region d) := batch Λ D (Active Λ D) id X
def rest (Λ : Region d) (D : Interaction d) (X : Region d) :=
  ∑ Y ∈ Active Λ D \ eligible (Active Λ D) id X, term Λ D Y

lemma whole (Λ : Region d) (D : Interaction d) (X : Region d) :
    total Λ D = core Λ D X + rest Λ D X := by
  rw [core,batch,rest,eligible,add_comm,sum_sdiff (filter_subset _ _)]
  have g := batch_full (Λ := Λ) (D := D) (box := id)
    (fun _ i => (mem_supports.mp (active_sub i)).2)
  rw [batch,show eligible (Active Λ D) id Λ = Active Λ D from
    filter_true_of_mem (fun _ i => (mem_supports.mp (active_sub i)).2)] at g
  exact g.symm

lemma core_local (Λ : Region d) (D : Interaction d) (X : Region d) :
    Supported X (core Λ D X) := batch_local active_sub (fun _ _ => Subset.refl _) _

lemma Base.core_cost (a : Base Λ D k J) (i : X ⊆ Λ) :
    ‖core Λ D X‖ ≤ J * X.card :=
  batch_norm active_sub (fun _ _ => Subset.refl _) a.incident i

lemma Base.split (a : Base Λ D k J) (u : Remote (space d k) X Y) :
    core Λ D (X ∪ Y) = core Λ D X + core Λ D Y := by
  refine batch_split (box := id) ?_ u _ _
  intro T i
  obtain ⟨h,g⟩ := mem_filter.mp i
  exact small_linked (a.range _ h g) (mem_supports.mp h).1

lemma Base.inside (a : Base Λ D k J) (X : Region d) :
    Commute (core Λ D X) (rest Λ D X) := by
  refine Commute.sum_left _ _ _ (fun U i => Commute.sum_right _ _ _ fun T j => ?_)
  exact a.commute _ (active_sub (mem_filter.mp i).1) _ (active_sub (mem_sdiff.mp j).1)

lemma Base.outside (a : Base Λ D k J) (i : X ⊆ Λ) (s : Supported X A) (u : hood Λ X k ⊆ Y) :
    Commute A (rest Λ D Y) := by
  refine Commute.sum_right _ _ _ fun T j => ?_
  obtain ⟨v,n⟩ := mem_sdiff.mp j
  obtain ⟨w,m⟩ := mem_filter.mp v
  have l := (mem_supports.mp w).2
  have g : Disjoint X T := by
    refine disjoint_left.mpr fun x b c => n (mem_filter.mpr ⟨v,?_⟩)
    exact fun y e => u (mem_hood.mpr ⟨l e,x,b,a.range _ w m _ c _ e⟩)
  rw [term_eq l]
  exact s.apart (Supported.of_local _ _) i l g

lemma Base.drop (a : Base Λ D k J) (i : X ⊆ Λ) (s : Supported X A) (u : hood Λ X k ⊆ Y) :
    move (total Λ D) t A = move (core Λ D Y) t A := by
  rw [whole Λ D Y]
  exact move_drop (a.inside _) (a.outside i s u) _


end Gibbs.Marked
