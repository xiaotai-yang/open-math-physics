import Gibbs.Mask.Weights
import Gibbs.Mask.Insertion
import Gibbs.Analysis.Speed

/-! # Differentiating the finite marked expansion -/
noncomputable section
open Finset Gibbs.Dilute Real
namespace Gibbs.Mask
variable {α : Type} [DecidableEq α] {x : α} {S T U A B C : Finset α}
  {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] {f : Finset α → E} {G : Graph α} {r q : ℝ}
variable {ι : Type} {I : Finset ι} {D : ι → Finset α} {V : ℝ → ι → E}
  {Y : ℝ → Finset α → E} {t : ℝ} {b : ℕ}

def eligible (I : Finset ι) (D : ι → Finset α) (S : Finset α) :=
  I.filter fun i => D i ⊆ S

def drive (I : Finset ι) (D : ι → Finset α) (V : ι → E) (Y : Finset α → E)
    (S : Finset α) := ∑ i ∈ eligible I D S, V i * Y S

def force (I : Finset ι) (D : ι → Finset α) (V : ι → E) (Y : Finset α → E)
    (S : Finset α) := ∑ i ∈ eligible I D S, V i * ∑ T ∈ trail (D i) S, part Y T

lemma trail_empty (e : ¬ A ⊆ S) : trail A S = ∅ := by
  refine eq_empty_of_forall_notMem fun V i => ?_
  exact e (subset_union_left.trans (mem_trail.mp i).le)

lemma marked_drive (I : Finset ι) (D : ι → Finset α) (V : ι → E) (f : Finset α → E)
    (S : Finset α) : part (drive I D V f) S = force I D V f S := by
  apply part_eq (g := force I D V f)
  intro U _
  have k (T : Finset α) : force I D V f T =
      ∑ i ∈ I, V i * ∑ W ∈ trail (D i) T, part f W := by
    unfold force eligible
    exact sum_subset (filter_subset _ _) (fun i j m => by
      rw [trail_empty (fun v => m (mem_filter.mpr ⟨j,v⟩)),sum_empty,mul_zero])
  rw [Z]
  simp_rw [k]
  rw [sum_comm,drive,eligible,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum,trail_id,reconstruct]
  split <;> simp

lemma diff_deriv {F : Finset α → E}
    (g : ∀ T ⊆ S, HasDerivAt (fun t => Y t T) (F T) t) :
    HasDerivAt (fun u => part (Y u) S) (part F S) t := by
  have e := HasDerivAt.fun_sum (u := S.powerset) (x := t)
    (A := fun B u => ((-1 : ℝ)^B.card) • Y u (S \ B))
    (A' := fun B => ((-1 : ℝ)^B.card) • F (S \ B))
    (fun B _ => (g (S \ B) sdiff_subset).const_smul ((-1:ℝ)^B.card))
  exact e

def Dynamics (S : Finset α) (I : Finset ι) (D : ι → Finset α) (V : ℝ → ι → E)
    (Y : ℝ → Finset α → E) :=
  ∀ T ⊆ S, ∀ t : ℝ, HasDerivAt (fun u => Y u T) (drive I D (V t) (Y t) T) t

lemma Dynamics.deriv (h : Dynamics S I D V Y) (v : T ⊆ S) (t : ℝ) :
    HasDerivAt (fun u => part (Y u) T) (force I D (V t) (Y t) T) t := by
  rw [← marked_drive]
  exact diff_deriv (fun _ i => h _ (i.trans v) t)


end Gibbs.Mask
