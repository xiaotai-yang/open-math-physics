import JointAreaLaws.Wiring.Address

/-! Each row carries the dimensions of its occupied sites as index and dimension pairs. The successor is also available for the outgoing coupling. -/
noncomputable section
namespace JointAreaLaws.Wiring
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}

abbrev Labels := List (ℕ × ℕ)

def tag (j : Job M d R t) (s : Fin j.n) := (s.val,j.Λ.spin (j.Λ.site s)+1)
def tagged (j : Job M d R t) := List.ofFn (tag j)
def dest (j : Job M d R t) (a : ℕ × ℕ) := row R (width j) j.n (rows j) a.1
def labels (j : Job M d R t) (g : Place j) := fiber (dest j) (tagged j) g.val

def lookup (L : Labels) (s : ℕ) :=
  ((L.filter fun a => decide (a.1 = s)).headD (0,1)).2

variable (j : Job M d R t)
theorem tag_key (hr : 0 < R) (s : Fin j.n) : dest j (tag j s) =
    ((geometry j hr).place s).1.val := (geometry j hr).row_of s

theorem tag_lt (hr : 0 < R) (a : ℕ × ℕ) (ha : a ∈ tagged j) : dest j a < rows j := by
  obtain ⟨s,rfl⟩ := List.mem_ofFn.mp ha
  rw [tag_key j hr];exact Fin.isLt _

theorem label_mem (g : Place j) {a : ℕ × ℕ} :
    a ∈ labels j g ↔ a ∈ tagged j ∧ dest j a = g.val := by simp [labels,fiber]

theorem label_size (g : Place j) (hr : 0 < R) :
    (labels j g).length ≤ 2 * span R (width j) := by
  have hd : ((tagged j).map Prod.fst).Nodup := by
    rw [tagged,List.map_ofFn,show Prod.fst ∘ tag j = (fun i : Fin j.n => i.val) from rfl,
      indices_eq]
    exact List.nodup_range
  have hh : ((labels j g).map Prod.fst).Nodup :=
    hd.sublist (List.filter_sublist.map _)
  let F := cut R (width j) j.n (rows j)
  have he : ((labels j g).map Prod.fst).toFinset ⊆ Finset.Ico (F g) (F (g.val+1)) := by
    intro s hs
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    obtain ⟨ht,hg⟩ := (label_mem _ _).mp ha
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp ht
    exact mem_Ico.mpr (((geometry j hr).row_iff v.isLt).mp hg)
  have hv := card_le_card he
  rw [List.toFinset_card_of_nodup hh,List.length_map,Nat.card_Ico] at hv
  exact hv.trans (cut_diff ..)

theorem found (g : Place j) (s : Fin j.n)
    (hs : row R (width j) j.n (rows j) s = g.val) :
    lookup (labels j g) s = j.Λ.spin (j.Λ.site s)+1 := by
  let p (a : ℕ × ℕ) := decide (a.1 = s.val)
  have hv : tag j s ∈ (labels j g).filter p :=
    List.mem_filter.mpr ⟨(label_mem _ _).mpr ⟨List.mem_ofFn.mpr ⟨s,rfl⟩,hs⟩,by simp [p,tag]⟩
  have hm : ((labels j g).filter p).headD (0,1) ∈ (labels j g).filter p := by
    generalize (labels j g).filter p = L at hv ⊢
    cases L <;> simp_all
  obtain ⟨hl,he⟩ := List.mem_filter.mp hm
  obtain ⟨v,hv⟩ := List.mem_ofFn.mp ((label_mem _ _).mp hl).1
  rw [← hv] at he
  have hvs : v = s := Fin.ext (of_decide_eq_true he)
  exact (congrArg Prod.snd hv.symm).trans (congrArg (fun i => (tag j i).2) hvs)

theorem found_at (hr : 0 < R) (g : Place j) (l : Packing.Local R (width j)) :
    (if used j.n g l then lookup (labels j g) (source j.n g l) else 1) =
    sizeAt j.Λ (g,l) := by
  split
  · rename_i hu
    rw [used_size j.Λ hu]
    exact found j _ ⟨source j.n g l,hu.2⟩ ((geometry j hr).row_used hu)
  rename_i hu;unfold sizeAt;split
  · rename_i h;exact False.elim (hu h)
  rfl

def previous (n s : ℕ) := (s + n - 1) % n

theorem previous_eq {n : ℕ} (x y : Fin n) :
    previous n x.val = y.val ↔ x.val = (finRotate n y).val := by
  rw [Fold.rotate_mod,previous]
  have hx := x.isLt
  have hy := y.isLt
  by_cases hz : x.val = 0
  · rw [hz,zero_add,Nat.mod_eq_of_lt (by omega : n-1 < n)]
    rcases lt_or_eq_of_le (show y.val+1 ≤ n by omega) with h|h
    · rw [Nat.mod_eq_of_lt h];omega
    rw [h,Nat.mod_self];omega
  rw [show x.val+n-1=x.val-1+n by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega : x.val-1 < n)]
  rcases lt_or_eq_of_le (show y.val+1 ≤ n by omega) with h|h
  · rw [Nat.mod_eq_of_lt h];omega
  rw [h,Nat.mod_self];omega

theorem previous_labels (hr : 0 < R) (g : Place j) :
    fiber (fun a => previous (rows j) (dest j a)) (tagged j) g.val =
      labels j (finRotate _ g) := by
  apply List.filter_congr
  intro a ha
  exact decide_eq_decide.mpr (previous_eq ⟨_,tag_lt j hr _ ha⟩ g)


end JointAreaLaws.Wiring
