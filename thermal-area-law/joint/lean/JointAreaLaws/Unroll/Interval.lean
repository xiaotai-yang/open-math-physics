import JointAreaLaws.Ribbon.Operators

/-! Consecutive groups partition the list of sites in its original order. The partition is used for both the matrix product and its binary serialization. -/
noncomputable section
namespace JointAreaLaws.Unroll
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine Wiring CkgGap
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Ribbon
variable {d R t : ℕ} {M : Mode} (j : Job M d R t)

variable {A : Type}

theorem concatenate (F : ℕ → ℕ) (hf : Monotone F) (hz : F 0 = 0) (m : ℕ) :
    (List.ofFn fun i : Fin m => List.range' (F i) (F (i.val+1)-F i)).flatten =
      List.range (F m) := by
  induction m with
  | zero => simp [hz]
  | succ m ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.flatten_concat]
    simp only [Fin.val_castSucc,Fin.val_last,ih,List.range_eq_range']
    have he := List.range'_append_1 (s := 0) (m := F m) (n := F (m+1)-F m)
    rwa [Nat.zero_add,Nat.add_sub_of_le (hf (Nat.le_succ m))] at he

def endpoint (x : ℕ) := cut R (width j) j.n (rows j) x
def start (g : Place j) := endpoint j g
def stop (g : Place j) := endpoint j (g.val+1)
def length (g : Place j) := stop j g-start j g

theorem inside (hr : 0 < R) (g : Place j) : start j g < stop j g :=
  (geometry j hr).strict g
theorem length_pos (hr : 0 < R) (g : Place j) : 0 < length j g :=
  Nat.sub_pos_of_lt (inside j hr g)
theorem length_bound (g : Place j) : length j g ≤ 2*span R (width j) :=
  cut_diff R (width j) j.n (rows j) g.val

def location (g : Place j) (i : Fin (length j g)) : Fin j.n :=
  ⟨start j g+i.val,by
    have ht : stop j g ≤ j.n := cut_le _ _ _ _ _
    have hv := i.isLt
    unfold length at hv;omega⟩

def group (hr : 0 < R) (s : Fin j.n) := ((geometry j hr).place s).1

theorem group_eq (hr : 0 < R) (s : Fin j.n) (g : Place j) :
    group j hr s = g ↔ start j g ≤ s.val ∧ s.val < stop j g := (geometry j hr).interval s g

theorem group_location (hr : 0 < R) (g : Place j) (i : Fin (length j g)) :
    group j hr (location j g i) = g := by
  rw [group_eq,location];dsimp only
  have hh := i.isLt;unfold length at hh;omega

theorem is_location (hr : 0 < R) {g : Place j} (s : Fin j.n) (hg : group j hr s = g) :
    ∃ i,location j g i = s := by
  have he := (group_eq j hr s g).mp hg
  exact ⟨⟨s.val-start j g,by unfold length;omega⟩,Fin.ext (Nat.add_sub_of_le he.1)⟩

theorem is_final (g : Place j) (i : Fin (length j g)) :
    (location j g i).val+1 = stop j g ↔ i.val+1 = length j g := by
  change start j g+i.val+1 = _ ↔ _
  have he := i.isLt;unfold length at *;omega

def interval (F : Fin j.n → A) (g : Place j) := List.ofFn fun i => F (location j g i)

theorem intervals (hr : 0 < R) (F : Fin j.n → A) :
    (List.ofFn (interval j F)).flatten = List.ofFn F := by
  let G (s : ℕ) := F ⟨s%j.n,Nat.mod_lt _ j.npos⟩
  have he (g : Place j) :
      interval j F g = (List.range' (start j g) (length j g)).map G := by
    rw [List.range'_eq_map_range,← indices_eq,List.map_ofFn,List.map_ofFn]
    unfold interval
    congr 1
    funext i
    exact congrArg F (Fin.ext (Nat.mod_eq_of_lt (location j g i).isLt).symm)
  have hu := concatenate (endpoint j) (cut_mono ..) (cut_zero ..) (rows j)
  rw [show endpoint j (rows j) = j.n from cut_end _ _ _ _ (geometry j hr)] at hu
  let U := fun g => List.range' (start j g) (length j g)
  change (List.ofFn U).flatten = List.range j.n at hu
  have hv : List.ofFn (interval j F) = (List.ofFn U).map (List.map G) := by
    rw [List.map_ofFn];exact congrArg List.ofFn (funext he)
  rw [hv,← List.map_flatten,hu,← indices_eq,List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => congrArg F (Fin.ext (Nat.mod_eq_of_lt i.isLt)))

theorem interval_product [Monoid A] (hr : 0 < R) (F : Fin j.n → A) :
    (List.ofFn F).prod = (List.ofFn fun g => (interval j F g).prod).prod := by
  rw [← intervals j hr F,List.prod_flatten,List.map_ofFn];rfl


end JointAreaLaws.Unroll
