import JointAreaLaws.Packing.Match
import JointAreaLaws.Packing.Layers

/-! The product of the slab factors represents the entire physical matrix unit, with an identity on every auxiliary factor. -/
noncomputable section
namespace JointAreaLaws.Packing
open Real Finset Gibbs Matrix CkgGap Equiv Rates
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Input Lower
variable {d R k m p : ℕ}

theorem every_layer (P : Fin (k+2) → Prop) :
    (P 0 ∧ P (Fin.last _)) ∧ (∀ i : Fin k,P i.castSucc.succ) ↔ ∀ t,P t := by
  refine ⟨fun h t => ?_,fun h => ⟨⟨h _,h _⟩,fun _ => h _⟩⟩
  refine Fin.cases h.1.1 ?_ t
  intro j
  exact Fin.lastCases h.1.2 h.2 j

theorem every_wing (P : Fin 3 → Prop) : P 1 ∧ P 0 ∧ P 2 ↔ ∀ i,P i := by
  refine ⟨fun h i => ?_,fun h => ⟨h _,h _,h _⟩⟩
  fin_cases i
  · exact h.2.1
  · exact h.1
  exact h.2.2

variable (Λ : Box 1 d) (l : List ℕ) (u : Pairing d p) (j : Fin m) (w : Fin 3)

def activeCell (t : Fin (k+2)) (x y : Letter d R) :=
  ∀ r b,agree Λ l u (j,w,t,r,b) (x r b) (y r b)

theorem plate_entry (t : Fin (k+2)) (x y : Letter d R) :
    plate Λ l u j w t x y = truth (activeCell Λ l u j w t x y) := by
  simp only [plate,tensor_entry,switch_entry,truth_prod,activeCell]

def lit (x y : Cell d R k) (t : Fin (k+2)) :=
  activeCell Λ l u j w (flipAt w t) (layers x t) (layers y t)

theorem section_entry (x y : Cell d R k) : sectionOp Λ l u j w R k x y =
    truth (∀ t,lit Λ l u j w x y t) := by
  rw [← every_layer]
  simp only [sectionOp,series,word,Matrix.of_apply,plate_entry,lit,layers_start,
    layers_end,layers_mid,truth_prod,truth_mul]

def signal (x y : Panel d R k) (w : Fin 3) := ∀ t,lit Λ l u j w (wing x w) (wing y w) t
theorem panel_entry (x y : Panel d R k) : panelOp Λ l u j R k x y =
    truth (∀ i : Local R k, agree Λ l u (j,i) (readAt x i) (readAt y i)) := by
  have he : (∀ i : Local R k, agree Λ l u (j,i) (readAt x i) (readAt y i)) ↔
      ∀ a,signal Λ l u j x y a := by
    constructor
    · intro ht a t r b;simpa only [readAt,flip_twice] using ht (a,flipAt a t,r,b)
    intro ht i
    rcases i with ⟨a,t,r,b⟩
    have hh := ht a (flipAt a t) r b
    rw [flip_twice] at hh;exact hh
  rw [he,← every_wing,panelOp,kroneckerMap_apply,kroneckerMap_apply,section_entry,
    section_entry,section_entry,truth_mul,truth_mul]
  rfl

theorem lift_unit (h : Shape R k Λ.length m) (Z : Λ.Region) :
    onFactor (layout Λ h) (Input.unit Z u) =
      tensor (fun j : Fin m => panelOp Λ (sites Z) u j R k) := by
  classical
  ext x y
  rw [onFactor_apply,submatrix_apply,kroneckerMap_apply,tensor_entry]
  simp only [panel_entry,truth_prod]
  have he : (∀ j,∀ i,agree Λ (sites Z) u (j,i) (readAt (x j) i) (readAt (y j) i)) ↔
      select Z u (layout Λ h x).1 (layout Λ h y).1 ∧ (layout Λ h x).2 = (layout Λ h y).2 :=
    (Prod.forall (p := ok Λ u Z x y)).symm.trans (all_ok Λ u h Z x y)
  rw [he,← truth_mul,Input.unit,Matrix.of_apply,Matrix.one_apply]
  unfold truth;split_ifs <;> rfl


end JointAreaLaws.Packing
