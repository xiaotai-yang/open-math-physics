import JointAreaLaws.Paths
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
A cyclic shift is used only to smooth the indicator, never to change the
physical geometry. Any extra jump at the seam is charged to an ordinary
edge on the same coordinate line.
-/
noncomputable section
namespace JointAreaLaws.Box
open Finset
variable {D d : ℕ} (Λ : Box D d)

def shift (i : Fin D) : Equiv.Perm Λ.Point :=
  Equiv.piCongrRight fun j => if j = i then finRotate (Λ.side j + 1) else Equiv.refl _

theorem shift_here (i : Fin D) (x : Λ.Point) :
    Λ.shift i x i = finRotate (Λ.side i + 1) (x i) := by
  change (if i = i then finRotate _ else Equiv.refl _) (x i) = _
  rw [if_pos rfl]

theorem shift_away {i j : Fin D} (h : j ≠ i) (x : Λ.Point) : Λ.shift i x j = x j := by
  change (if j = i then finRotate _ else Equiv.refl _) (x j) = _
  rw [if_neg h]
  rfl

theorem shift_commute (i j : Fin D) : Function.Commute (Λ.shift i) (Λ.shift j) := by
  intro x
  by_cases he : i = j
  · subst j; rfl
  funext k
  by_cases hi : k = i
  · subst k
    rw [shift_here,shift_away _ he,shift_away _ he,shift_here]
  by_cases hj : k = j
  · subst k
    rw [shift_away _ hi,shift_here,shift_here,shift_away _ hi]
  rw [shift_away _ hi,shift_away _ hj,shift_away _ hj,shift_away _ hi]

theorem shift_dist (i : Fin D) (x : Λ.Point) (h : x i ≠ Fin.last (Λ.side i)) :
    Λ.distance x (Λ.shift i x) = 1 := by
  rw [distance,sum_eq_single i,shift_here,coe_finRotate_of_ne_last h]
  · unfold Nat.dist; omega
  · intro j _ hj; rw [Λ.shift_away hj,Nat.dist_self]
  · simp

def light (A : Λ.Region) (x : Λ.Point) : ℝ := if x ∈ A then 0 else 1

def jumps (A : Λ.Region) (i : Fin D) : Λ.Region :=
  univ.filter fun x => Λ.light A x ≠ Λ.light A (Λ.shift i x)

theorem jump_edge (A : Λ.Region) (i : Fin D) (x : Λ.Point)
    (h : Λ.light A x ≠ Λ.light A (Λ.shift i x)) (hx : x i ≠ Fin.last (Λ.side i)) :
    ∃ e ∈ Λ.edges A, (e.1 = x ∧ e.2 = Λ.shift i x) ∨ (e.2 = x ∧ e.1 = Λ.shift i x) := by
  have hd := Λ.shift_dist i x hx
  by_cases ha : x ∈ A
  · have hb : Λ.shift i x ∉ A := fun h' => h (by simp [light,ha,h'])
    exact ⟨(x,Λ.shift i x),mem_filter.mpr ⟨mem_univ _,ha,hb,hd⟩,Or.inl ⟨rfl,rfl⟩⟩
  · have hb : Λ.shift i x ∈ A := by
      by_contra h'
      exact h (by simp [light,ha,h'])
    exact ⟨(Λ.shift i x,x),mem_filter.mpr ⟨mem_univ _,hb,ha,(Λ.distance_symm _ _).trans hd⟩,
      Or.inr ⟨rfl,rfl⟩⟩

theorem seam_edge (A : Λ.Region) (i : Fin D) (x : Λ.Point)
    (h : Λ.light A x ≠ Λ.light A (Λ.shift i x)) (hx : x i = Fin.last (Λ.side i)) :
    ∃ e ∈ Λ.edges A, ∀ j, j ≠ i → e.1 j = x j := by
  let y := fun t : Fin (Λ.side i+1) => Function.update x i t
  have h0 : Λ.shift i x = y 0 := by
    funext j
    by_cases e : j = i
    · subst j; rw [shift_here,hx,finRotate_last]; unfold y; rw [Function.update_self]
    · rw [shift_away _ e]; exact (Function.update_of_ne e _ _).symm
  have he : y (Fin.last (Λ.side i)) = x := by unfold y; rw [← hx,Function.update_eq_self]
  by_contra! hnone
  have hc : ∀ t : ℕ, ∀ ht : t ≤ Λ.side i, Λ.light A (y ⟨t,by omega⟩) = Λ.light A (y 0) := by
    intro t
    induction t with
    | zero => intro ht; rfl
    | succ t ih =>
      intro ht
      let a : Fin (Λ.side i+1) := ⟨t,by omega⟩
      have ha : y a i = a := Function.update_self _ _ _
      have hn : y a i ≠ Fin.last (Λ.side i) := by rw [ha]; simp [a,Fin.ext_iff]; omega
      have hs : Λ.shift i (y a) = y ⟨t+1,by omega⟩ := by
        funext j
        by_cases e : j = i
        · subst j
          rw [shift_here,ha]
          unfold y; rw [Function.update_self]; exact finRotate_of_lt ht
        rw [shift_away _ e]; unfold y; rw [Function.update_of_ne e,Function.update_of_ne e]
      rw [← hs, ← ih (by omega)]
      by_contra h'
      obtain ⟨e,hed,heq⟩ := Λ.jump_edge A i (y a) (Ne.symm h') hn
      obtain ⟨j,hj,hne⟩ := hnone e hed
      apply hne
      rcases heq with h|h
      · rw [h.1]; exact Function.update_of_ne hj _ _
      · rw [h.2,shift_away _ hj]; exact Function.update_of_ne hj _ _
  apply h
  rw [h0,← hc (Λ.side i) le_rfl]
  exact he.symm ▸ rfl

theorem jumps_card (A : Λ.Region) (i : Fin D) :
    (Λ.jumps A i).card ≤ Λ.boundary A * 3 := by
  let Y := ↥(Λ.edges A) × Fin 3
  let source (p : Y) := if p.2 = 0 then p.1.val.1 else
    if p.2 = 1 then p.1.val.2 else Function.update p.1.val.1 i (Fin.last _)
  have h (x : ↥(Λ.jumps A i)) : ∃ p, source p = x.val := by
    have hx := (mem_filter.mp x.property).2
    by_cases e : x.val i = Fin.last (Λ.side i)
    · obtain ⟨f,hf,hs⟩ := Λ.seam_edge A i x.val hx e
      refine ⟨(⟨f,hf⟩,2),?_⟩
      change Function.update f.1 i (Fin.last _) = x.val
      funext j
      by_cases hj : j = i
      · subst j; rw [Function.update_self,e]
      rw [Function.update_of_ne hj,hs j hj]
    · obtain ⟨f,hf,hf'⟩ := Λ.jump_edge A i x.val hx e
      rcases hf' with h|h
      · exact ⟨(⟨f,hf⟩,0),h.1⟩
      · exact ⟨(⟨f,hf⟩,1),h.1⟩
  choose g hg using h
  have inj : Function.Injective g := by
    intro x y e
    exact Subtype.ext ((hg x).symm.trans ((congrArg source e).trans (hg y)))
  have he := Fintype.card_le_of_injective g inj
  unfold Y at he
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at he
  exact he

theorem light_variation (A : Λ.Region) (i : Fin D) :
    ∑ x, |Λ.light A (Λ.shift i x) - Λ.light A x| ≤ (Λ.boundary A:ℝ) * 3 := by
  have h (x : Λ.Point) : |Λ.light A (Λ.shift i x) - Λ.light A x| =
      if Λ.light A x ≠ Λ.light A (Λ.shift i x) then (1:ℝ) else 0 := by
    unfold light; split_ifs <;> norm_num at *
  simp only [h,Finset.sum_boole]
  exact_mod_cast Λ.jumps_card A i

end JointAreaLaws.Box
