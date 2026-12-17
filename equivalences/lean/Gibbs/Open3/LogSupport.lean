import Gibbs.Open3.Logarithm

/-! # Support of each finite-difference coefficient of the logarithm -/
noncomputable section
open Finset Gibbs.Dilute
open scoped Classical
namespace Gibbs.Open3.Gas
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U A B : Finset α}
  {z p m : α → ℝ} {f g w : Finset α → ℂ} {x : α}

lemma part_congr (h : ∀ T ⊆ S, f T = g T) : Mask.part f S = Mask.part g S := by
  unfold Mask.part
  exact sum_congr rfl fun _ _ => congrArg (_ • ·) (h _ sdiff_subset)

lemma part_off (i : x ∈ S) (h : ∀ T ⊆ S, x ∈ T → f T = f (T.erase x)) :
    Mask.part f S = 0 := by
  rw [← insert_erase i,Mask.step _ (notMem_erase _ _)]
  apply sub_eq_zero.mpr
  apply part_congr
  intro T u
  have e : x ∉ T := fun j => notMem_erase _ _ (u j)
  rw [h _ (insert_subset i (u.trans (erase_subset _ _))) (mem_insert_self _ _),
    erase_insert e]

lemma part_inter (i : ¬ S ⊆ A) (f : Finset α → ℂ) :
    Mask.part (fun T => f (T ∩ A)) S = 0 := by
  obtain ⟨x,j⟩ := sdiff_nonempty.mpr i
  obtain ⟨a,b⟩ := mem_sdiff.mp j
  apply part_off a
  intro T _ _
  refine congrArg f ?_
  ext y
  simp only [mem_inter,mem_erase]
  exact ⟨fun h => ⟨⟨fun l => b (l ▸ h.2),h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩

lemma log_congr (h : ∀ T ⊆ S, f T = g T) : logZ f S = logZ g S := by
  have e (A) (i : A ⊆ S) : Z f A = Z g A :=
    sum_congr rfl fun _ u => h _ ((mem_powerset.mp u).trans i)
  refine sum_congr rfl fun x _ => ?_
  rw [incr,incr,e _ (upto_sub S x),e _ ((erase_subset _ _).trans (upto_sub S x))]

lemma coeff_congr (h : ∀ T ⊆ S, f T = g T) : coeff f S = coeff g S :=
  part_congr fun _ i => log_congr fun _ j => h _ (j.trans i)

lemma Safe.no_label (a : Safe G S z p m w) (i : x ∈ S)
    (h : ∀ T ⊆ S, x ∈ T → w T = 0) : logZ w S = logZ w (S.erase x) := by
  have e (T) (j : T ⊆ S) : Z w T = Z w (T.erase x) := by
    rw [split_Z w x T]
    refine add_eq_left.mpr (sum_eq_zero fun U k => ?_)
    exact h _ ((mem_powerset.mp (mem_filter.mp k).1).trans j) (mem_filter.mp k).2
  have l : incr w S x = 0 := by
    rw [incr,e _ (upto_sub S x),div_self
      (a.ne ((erase_subset _ _).trans (upto_sub S x))),Complex.log_one]
  rw [logZ,← add_sum_erase _ _ i,l,zero_add,logZ]
  refine sum_congr rfl fun y _ => ?_
  have v : upto (S.erase x) y = (upto S y).erase x := filter_erase _ _ _
  rw [incr,incr,v,erase_right_comm,e _ (upto_sub S y),
    e ((upto S y).erase y) ((erase_subset _ _).trans (upto_sub S y))]

lemma Safe.vanish (a : Safe G S z p m w) (i : x ∈ S)
    (h : ∀ T ⊆ S, x ∈ T → w T = 0) : coeff w S = 0 :=
  part_off i fun _ j k => (a.shrink j).no_label k fun _ l => h _ (l.trans j)

/-- The coefficient can only see the labels in its index, and a disconnected
index contributes exactly zero. -/
theorem Safe.linked (a : Safe G S z p m w) (n : coeff w S ≠ 0) : Linked G S := by
  have s : S.Nonempty := nonempty_iff_ne_empty.mpr (fun e => n (by rw [e,coeff_empty]))
  refine ⟨s,?_⟩
  intro A i v k
  by_contra h
  have y : ¬ S ⊆ S \ A := by
    obtain ⟨x,u⟩ := v
    exact fun q => (mem_sdiff.mp (q (i u))).2 u
  have l (T) (j : T ⊆ S) :
      logZ w T = logZ w (T ∩ A) + logZ w (T ∩ (S \ A)) := by
    have u := a.add (inter_subset_left.trans j) (inter_subset_left.trans j)
      (k.remote.shrink (inter_subset_right (s₁ := T)) (inter_subset_right (s₁ := T)))
    rwa [cut_join (by rw [union_sdiff_of_subset i];exact j)] at u
  apply n
  rw [coeff,part_congr (g := fun T => logZ w (T ∩ A) + logZ w (T ∩ (S \ A))) l]
  simp only [Mask.part,smul_add,sum_add_distrib]
  exact (congrArg₂ (· + ·) (part_inter h (logZ w)) (part_inter y (logZ w))).trans (zero_add _)

end Gibbs.Open3.Gas
