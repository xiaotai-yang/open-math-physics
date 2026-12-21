import JointAreaLaws.Input.Source
import JointAreaLaws.Engine.Register

/-! An explicit address for each local basis vector in the padded table. Addresses use exactly the count of smaller sites, even for a disconnected support. -/
noncomputable section
namespace JointAreaLaws.Input
open Bits Code Finset Gibbs Matrix Real Box.Local
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {d : ℕ} {Λ : Box 1 d} {Z : Λ.Region}

def prior (L : List ℕ) (x : ℕ) := (L.filter fun j => decide (j < x)).length

theorem prior_eq (Z : Λ.Region) (x : Λ.Point) :
    prior (sites Z) (pos x) = (Z.filter fun y => pos y < pos x).card := by
  have h := ((Z.image pos).sort_nodup (· ≤ ·)).filter
    (fun j => decide (j < pos x))
  unfold prior sites
  rw [← List.toFinset_card_of_nodup h,List.toFinset_filter,sort_toFinset,
    ← card_image_of_injective _ (pos_injective Λ)]
  congr 1
  ext i;simp only [mem_filter,mem_image,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hv⟩;exact ⟨y,⟨hy,hv⟩,rfl⟩
  rintro ⟨y,⟨hy,hv⟩,rfl⟩;exact ⟨⟨y,hy,rfl⟩,hv⟩

theorem prior_lt (x : ↥Z) : prior (sites Z) (pos x.val) < Z.card := by
  rw [prior_eq]
  apply card_lt_card
  refine ⟨filter_subset _ _,fun h => ?_⟩
  exact lt_irrefl _ (mem_filter.mp (h x.property)).2

theorem prior_mono (x y : ↥Z) (h : pos x.val < pos y.val) :
    prior (sites Z) (pos x.val) < prior (sites Z) (pos y.val) := by
  rw [prior_eq,prior_eq]
  apply card_lt_card
  constructor
  · exact fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.trans h⟩
  intro he
  exact lt_irrefl _ (mem_filter.mp (he (mem_filter.mpr ⟨x.property,h⟩))).2

def position (Z : Λ.Region) : ↥Z ≃ Fin Z.card :=
  Equiv.ofBijective (fun x => ⟨prior _ (pos x.val),prior_lt x⟩)
    (by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      refine ⟨?_,by simp⟩
      intro x y he
      have hh : prior (sites Z) (pos x.val) = prior (sites Z) (pos y.val) := congrArg Fin.val he
      rcases lt_trichotomy (pos x.val) (pos y.val) with h|h|h
      · exact ((prior_mono x y h).ne hh).elim
      · exact Subtype.ext (pos_injective Λ h)
      exact ((prior_mono y x h).ne hh.symm).elim)

def digits (a : Λ.Basis Z) (j : Fin Z.card) : Fin d :=
  let x := (position Z).symm j
  ⟨(a x).val,lt_of_lt_of_le (a x).isLt (Λ.bound _)⟩

def address (a : Λ.Basis Z) : Fin (d^Z.card) := finFunctionFinEquiv (digits a)
def axis (d j k : ℕ) := j / d^k % d

theorem axis_eq (a : Λ.Basis Z) (x : ↥Z) :
    axis d (address a) (prior (sites Z) (pos x.val)) = (a x).val := by
  have he := congrArg (fun z => (z (position Z x):Fin d).val)
    (finFunctionFinEquiv.symm_apply_apply (digits a))
  change axis d (address a) (prior (sites Z) (pos x.val)) = (digits a (position Z x)).val at he
  rw [he];exact congrArg (fun i : ↥Z => (a i).val) ((position Z).symm_apply_apply _)

theorem digit_unique (a : Λ.Basis Z) {j : ℕ} (hj : j < d^Z.card) :
    (∀ x : ↥Z,axis d j (prior (sites Z) (pos x.val)) = (a x).val) ↔
      j = (address a).val := by
  constructor
  · intro h
    have e : finFunctionFinEquiv.symm (⟨j,hj⟩ : Fin (d^Z.card)) = digits a := by
      funext k;obtain ⟨x,rfl⟩ := (position Z).surjective k
      apply Fin.ext
      exact (h x).trans (congrArg (fun i : ↥Z => (a i).val) ((position Z).symm_apply_apply _)).symm
    exact congrArg Fin.val (finFunctionFinEquiv.symm_apply_eq.mp e)
  rintro rfl;exact axis_eq a

theorem config_address (a : Λ.Basis Z) :
    Λ.configAt Z (address a).val = Λ.split Z (a,fun _ => 0) := by
  funext x
  by_cases h : x ∈ Z
  · rw [Box.configAt,if_pos h,Λ.split_in _ _ _ h]
    apply Fin.ext
    have hv := axis_eq a ⟨x,h⟩
    rw [prior_eq] at hv
    exact (congrArg (· % (Λ.spin x+1)) hv).trans (Nat.mod_eq_of_lt (a ⟨x,h⟩).isLt)
  rw [Box.configAt,if_neg h,Λ.split_out _ _ _ h]


end JointAreaLaws.Input
