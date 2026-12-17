import Magnets.Percolation.Reach
import Magnets.Coins.Resample

/-! # The edges off an explored cluster are fresh -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Percolation
variable {I Q W U V T : Region d} {F G K L : Finset (Edge d)}
  {p q a b z : ℝ} {n r : ℕ}

def touches (Q : Region d) (e : Edge d) := e.1 ∈ Q ∨ e.2 ∈ Q

def Same (F G : Finset (Edge d)) (Q : Region d) :=
  ∀ e, touches Q e → (e ∈ F ↔ e ∈ G)

lemma cut_same (s : Sealed F Q) (m : Same F G Q) : Sealed G Q := by
  intro e h
  exact ⟨fun a => (s e ((m e (.inl a)).mpr h)).mp a,
    fun a => (s e ((m e (.inr a)).mpr h)).mpr a⟩

lemma transfer_link (s : Sealed F Q) (m : Same F G Q) (a : x ∈ Q) (k : linked F x y) :
    linked G x y := by
  induction k with
  | refl => exact .refl
  | tail u b t =>
    have w := linked_closed s a u
    exact .tail t (b.imp (m _ (.inl w)).mp (m _ (.inr w)).mp)

lemma same_reach (v : Internal Λ F) (a : W ⊆ Λ) (m : Same F G (reach Λ F W)) :
    reach Λ G W = reach Λ F W := by
  have s := reach_sealed v W
  apply Subset.antisymm (reach_min (cut_same s m) (seeds a F) Λ)
  intro y h
  obtain ⟨i,x,b,j⟩ := mem_reach.mp h
  exact mem_reach.mpr ⟨i,x,b,transfer_link s m (seeds a F b) j⟩

def rest (K : Finset (Edge d)) (Λ W : Region d) := inside K (Λ \ W)

lemma rest_mem : e ∈ rest K Λ W ↔ e ∈ K ∧ ends e ⊆ Λ \ W := mem_filter

lemma refresh_same (k : G ⊆ rest K Λ W) (F : Finset (Edge d)) :
    Same F (replacePart (rest K Λ W) F G) W := by
  intro e h
  have w : e ∉ rest K Λ W := by
    intro v
    have a := (rest_mem.mp v).2
    exact h.elim (mem_sdiff.mp (a (left_in _))).2 (mem_sdiff.mp (a (right_in _))).2
  rw [replacePart,mem_union,mem_sdiff]
  simp only [w,not_false_eq_true,and_true,show e ∉ G from fun m => w (k m),or_false]

lemma hide (u : Internal Λ K) (a : W ⊆ Λ) (v : F ⊆ K)
    (k : G ⊆ rest K Λ (reach Λ F W)) :
    reach Λ (replacePart (rest K Λ (reach Λ F W)) F G) W = reach Λ F W :=
  same_reach (fun e m => u e (v m)) a (refresh_same k F)

lemma reach_fresh (u : Internal Λ K) (a : W ⊆ Λ) :
    Fresh K (fun F => rest K Λ (reach Λ F W)) := by
  refine ⟨fun _ _ => inside_sub,fun F v G k => ?_⟩
  exact congrArg (rest K Λ) (hide u a v k)

end Percolation
end Magnets
