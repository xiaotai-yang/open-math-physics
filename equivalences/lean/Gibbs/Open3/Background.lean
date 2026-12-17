import Gibbs.Marked.Expansion
import Gibbs.Open3.WeightedMask

/-!
# A complex diagonal reference and support-dependent boxes

The factorization proof from Marked.Reference and Marked.Factors only uses
commutation. We retain that argument for the analytically continued field
and use Hermiticity separately when obtaining positive conditional states.
-/
noncomputable section
open Finset Gibbs.Mask Gibbs.Dilute Gibbs.Marked Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical
namespace Gibbs.Open3
variable {d r k b : ℕ} {Λ X Y U : Region d} {D V : Interaction d}
  {A : Op (Bits Λ)} {J t : ℝ} {box : Region d → Region d}

structure Background (Λ : Region d) (D : Interaction d) (k : ℕ) (J : ℝ) : Prop where
  cube : IsCube Λ
  pos : 1 ≤ k
  nonneg : 0 ≤ J
  range : RangeOn Λ D k
  incident : Incident Λ D J
  commute : ∀ X ∈ supports Λ, ∀ Y ∈ supports Λ, Commute (term Λ D X) (term Λ D Y)

lemma background (a : Base Λ D k J) : Background Λ D k J :=
  ⟨a.cube,a.pos,a.nonneg,a.range,a.incident,a.commute⟩

lemma Background.core_cost (a : Background Λ D k J) (i : X ⊆ Λ) :
    ‖core Λ D X‖ ≤ J * X.card :=
  batch_norm active_sub (fun _ _ => Subset.refl _) a.incident i

lemma Background.split (a : Background Λ D k J) (u : Remote (space d k) X Y) :
    core Λ D (X ∪ Y) = core Λ D X + core Λ D Y := by
  refine batch_split (box := id) ?_ u _ _
  intro T i
  obtain ⟨h,g⟩ := mem_filter.mp i
  exact small_linked (a.range _ h g) (mem_supports.mp h).1

lemma Background.inside (a : Background Λ D k J) (X : Region d) :
    Commute (core Λ D X) (rest Λ D X) := by
  refine Commute.sum_left _ _ _ (fun U i => Commute.sum_right _ _ _ fun T j => ?_)
  exact a.commute _ (active_sub (mem_filter.mp i).1) _ (active_sub (mem_sdiff.mp j).1)

lemma Background.outside (a : Background Λ D k J) (i : X ⊆ Λ) (s : Supported X A) (u : hood Λ X k ⊆ Y) :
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

lemma Background.drop (a : Background Λ D k J) (i : X ⊆ Λ) (s : Supported X A) (u : hood Λ X k ⊆ Y) :
    move (total Λ D) t A = move (core Λ D Y) t A := by
  rw [whole Λ D Y]
  exact move_drop (a.inside _) (a.outside i s u) _

lemma Background.local_change (a : Background Λ D k J) (g : Boxes Λ V k b box) (U : Region d) :
    function Λ D V box U = relative (core Λ D U) (applied Λ V box U) := by
  rw [function,whole Λ D U]
  apply rel_drop (a.inside _)
  refine Commute.sum_left _ _ _ fun X j => ?_
  obtain ⟨i,l⟩ := mem_filter.mp j
  have s := (mem_supports.mp (active_sub i)).2
  rw [term_eq s]
  exact a.outside s (Supported.of_local _ _) ((g.margin _ i).trans l)

lemma Background.locality (a : Background Λ D k J) (g : Boxes Λ V k b box) (U : Region d) :
    Supported U (function Λ D V box U) := by
  rw [a.local_change g]
  exact rel_local (core_local _ _ _) (batch_local active_sub (fun _ i => g.contain i) _)

lemma Background.factors (a : Background Λ D k J) (g : Boxes Λ V k b box) :
    Factors (space d k) Λ (function Λ D V box) := by
  intro X u Y v h
  have i (Z) : Supported Z (applied Λ V box Z) :=
    batch_local active_sub (fun _ i => g.contain i) _
  have j : applied Λ V box (X ∪ Y) = applied Λ V box X + applied Λ V box Y :=
    batch_split (fun _ n => cube_linked (g.cube _ n) a.pos) h _ _
  have e := core_local Λ D X
  have f := core_local Λ D Y
  rw [a.local_change g,a.local_change g,a.local_change g,a.split h,j]
  exact pair (e.apart f u v h.disjoint) (e.apart (i Y) u v h.disjoint)
    ((i X).apart f u v h.disjoint) ((i X).apart (i Y) u v h.disjoint)

/-- The covering boxes depend on the support and the ambient cube alone.
In particular the same boxes work for a family of complex parameters. -/
structure Cover (Λ : Region d) (k : ℕ) (box : Region d → Region d) : Prop where
  cube : ∀ X ∈ supports Λ, IsCube (box X)
  inside : ∀ X ∈ supports Λ, box X ⊆ Λ
  margin : ∀ X ∈ supports Λ, hood Λ X k ⊆ box X
  size : ∀ X ∈ supports Λ, ∀ r, Small X r → (box X).card ≤ volume d k r

theorem cover (c : IsCube Λ) (k : ℕ) : ∃ box, Cover Λ k box := by
  have e (X : Region d) (i : X ∈ supports Λ) : ∃ n, Small X n := by
    obtain ⟨z,w,t⟩ := c
    have h := (mem_supports.mp i).2
    rw [t] at h
    exact ⟨w,fun _ a _ b => cube_small z w _ (h a) _ (h b)⟩
  have f (X) (i : X ∈ supports Λ) :
      ∃ U, IsCube U ∧ U ⊆ Λ ∧ hood Λ X k ⊆ U ∧
        ∀ r, Small X r → U.card ≤ volume d k r := by
    obtain ⟨U,h,u,t,b⟩ := c.cover (mem_supports.mp i).1 (Nat.find_spec (e X i)) k
    refine ⟨U,h,u,t,fun r m => b.trans ?_⟩
    have l := Nat.find_min' (e X i) m
    unfold volume
    gcongr
  choose! box h u t b using f
  exact ⟨box,h,u,t,b⟩

lemma Cover.boxes (g : Cover Λ k box) (V : Interaction d) :
    Boxes Λ V k Λ.card box :=
  ⟨fun _ i => g.cube _ (active_sub i),fun _ i => g.inside _ (active_sub i),
    fun _ i => g.margin _ (active_sub i),fun _ i => card_le_card (g.inside _ (active_sub i))⟩

lemma Background.cost (a : Background Λ D k J) (g : Cover Λ k box)
    (i : X ∈ supports Λ) (p : |t| ≤ 1) :
    ‖move (total Λ D) t (term Λ V X)‖ ≤ Real.exp (2*(J*(box X).card)) * ‖V X‖ := by
  have u := (mem_supports.mp i).2
  rw [term_eq u,a.drop u (Supported.of_local _ _) (g.margin X i)]
  exact (move_cost p (a.core_cost (g.inside X i)) _).trans
    (mul_le_mul_of_nonneg_left (localOp_norm _ _) (Real.exp_pos _).le)

end Gibbs.Open3
