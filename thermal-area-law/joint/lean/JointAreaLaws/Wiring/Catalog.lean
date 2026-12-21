import JointAreaLaws.Wiring.Gate
import JointAreaLaws.Code.Flatten

/-! Computing the local list of expanded terms. The alphabet of matrix-unit pairs is fixed for the whole family, and the number of table records in a row is bounded by its spatial width. -/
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
variable {a : ∀ i,Place (f i)} {l : ∀ i,Packing.Local R (width (f i))}

abbrev Label := Table × ℕ × ℕ
def code (x : Item d R) : Label := (x.1,x.2.1.val,x.2.2.val)

theorem expand_items {A : I → List Table} (h : Calc C A) (d R : ℕ) :
    Calc C fun i => (items d R (A i)).map code := by
  let P := (pairs d R).map fun u => (u.1.val,u.2.val)
  have ht := h.flatMap (F := fun _ x => P.map (fun p => (x,p))) (fun _ D _ x _ hx _ =>
    (Calc.const D P).map (F := fun i p => (x i,p)) (fun _ _ _ _ he hp _ => (he.lift hx).pair hp))
  exact ht.congr fun _ => by simp only [items,P,List.map_flatMap,List.map_map];rfl

def portion (j : Job M d R t) (g : Place j) (v : ℕ) := tables j.toSource (width j) (rows j) (6*g.val+v)
def index (j : Job M d R t) (g : Place j) (v : ℕ) := items d R (portion j g v)

theorem portion_eq (j : Job M d R t) (g : Place j) {v : ℕ} (hv : v < 6) (hr : 0 < R) :
    portion j g v = (groupTables j g).filter fun T =>
      decide (bucket R (width j) j.n (rows j) T.1 = 6*g.val+v) := by
  rw [portion,tables,sub_bin _ (geometry j hr),show (6*g.val+v)/6=g.val by omega,
    groupTables,List.filter_map];rfl

theorem index_size (j : Job M d R t) (g : Place j) (v : ℕ) (hr : 0 < R) :
    (index j g v).length ≤ 2*span R (width j)*many R * components d (regionCap R) := by
  rw [index,Packing.items_size,portion,tables,List.length_map]
  exact Nat.mul_le_mul_right _ (bin_max _ (geometry j hr) _)

structure File (C : Context I) (f : I → Job M d R t) (a : ∀ i,Place (f i)) : Prop
    extends Basics C f where
  hr : 0 < R
  record : Calc C fun i => data (f i) (a i)

namespace File
variable (h : File C f a)
include h

theorem lift (he : Extension C D g) : File D (fun j => f (g j)) (fun j => a (g j)) :=
  ⟨h.toBasics.lift he,h.hr,he.lift h.record⟩

theorem here : Directory C f a := main h.toBasics h.hr h.record
theorem next : Directory C f (fun i => finRotate _ (a i)) := successor h.toBasics h.hr h.record

theorem catalog {v : ℕ} (hv : v < 6) :
    Calc C fun i => (index (f i) (a i) v).map code := by
  have ht : Calc C fun i => groupTables (f i) (a i) := h.record.snd.snd.snd
  have hn := ((Calc.const C 6).mul h.here.address).add (Calc.const _ v)
  apply expand_items (A := fun i => portion (f i) (a i) v) _ d R
  exact (ht.filter (p := fun i z => decide (bucket R (width (f i)) (f i).n (rows (f i)) z.1 =
    6*(a i).val+v)) (fun _ _ _ _ he hx _ =>
      ((h.toBasics.lift he).bin hx.fst).eq (he.lift hn))).congr
    fun i => (portion_eq _ _ hv h.hr).symm

theorem size_list (v : ℕ) : Small C.r fun i => (index (f i) (a i) v).length :=
  (((h.size.trans (small_span f)).scale 2).mul (Small.const _ (many R))).mul
    (Small.const _ (components d (regionCap R))) |>.mono fun _ => index_size _ _ _ h.hr
end File


end JointAreaLaws.Wiring
