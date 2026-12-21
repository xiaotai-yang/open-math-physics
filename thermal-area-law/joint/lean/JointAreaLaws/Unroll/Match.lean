import JointAreaLaws.Unroll.Interval

/-! A virtual label holds the two padded configurations of the current group. The physical selectors and the auxiliary equality test are independent. -/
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

abbrev Double (j : Job M d R t) := Face j × Face j
abbrev Bond (j : Job M d R t) (A : Type) := Double j × A

def unpack (hr : 0 < R) := Packing.layout j.Λ (geometry j hr)
def coord (hr : 0 < R) (s : Fin j.n) := ((geometry j hr).place s).2

def matchesAt (hr : 0 < R) (s : Fin j.n) (a b : ℕ) (u : Double j) :=
  (readAt u.1 (coord j hr s)).val % (j.Λ.spin (j.Λ.site s)+1) = a ∧
  (readAt u.2 (coord j hr s)).val % (j.Λ.spin (j.Λ.site s)+1) = b

def matchesGroup (hr : 0 < R) (x y : j.Λ.Config) (g : Place j) (u : Double j) :=
  ∀ i : Fin (length j g),let s := location j g i
    matchesAt j hr s (x (j.Λ.site s)).val (y (j.Λ.site s)).val u

def sameAux (g : Place j) (u : Double j) :=
  ∀ l : Packing.Local R (width j),
    (readAt u.1 l).val / sizeAt j.Λ (g,l) = (readAt u.2 l).val / sizeAt j.Λ (g,l)

def selects (hr : 0 < R) (x y : j.Λ.Config) (g : Place j) (u : Double j) :=
  matchesGroup j hr x y g u ∧ sameAux j g u

theorem digit (hr : 0 < R) (s : Fin j.n) (u : System j) :
    (readAt (u (group j hr s)) (coord j hr s)).val % (j.Λ.spin (j.Λ.site s)+1) =
      ((unpack j hr u).1 (j.Λ.site s)).val := by
  rw [unpack,layout_digit,placed_size];rfl

theorem physical (hr : 0 < R) (x y : j.Λ.Config) (u v : System j) :
    (∀ g,matchesGroup j hr x y g (u g,v g)) ↔
      (unpack j hr u).1 = x ∧ (unpack j hr v).1 = y := by
  have aux (s : Fin j.n) (h : ∀ g,matchesGroup j hr x y g (u g,v g)) :
      (unpack j hr u).1 (j.Λ.site s) = x (j.Λ.site s) ∧
      (unpack j hr v).1 (j.Λ.site s) = y (j.Λ.site s) := by
    obtain ⟨i,hi⟩ := is_location j hr s rfl
    have hv := h _ i
    dsimp only [matchesAt] at hv
    rw [hi,digit,digit] at hv
    exact ⟨Fin.ext hv.1,Fin.ext hv.2⟩
  constructor
  · intro h
    constructor <;> funext p <;>
      obtain ⟨s,rfl⟩ := (Normalize.sitesEquiv j.Λ).surjective p
    · exact (aux s h).1
    exact (aux s h).2
  rintro ⟨rfl,rfl⟩ g i
  dsimp only [matchesAt]
  rw [← digit,← digit,group_location];exact ⟨rfl,rfl⟩

theorem auxiliary (hr : 0 < R) (u v : System j) :
    (∀ g,sameAux j g (u g,v g)) ↔ (unpack j hr u).2 = (unpack j hr v).2 := by
  rw [funext_iff]
  apply forall_congr'
  intro g
  rw [funext_iff]
  unfold sameAux;apply forall_congr';intro l;rw [Fin.ext_iff];rfl

theorem all (hr : 0 < R) (x y : j.Λ.Config) (u v : System j) :
    (∀ g,selects j hr x y g (u g,v g)) ↔
      ((unpack j hr u).1 = x ∧ (unpack j hr v).1 = y) ∧
        (unpack j hr u).2 = (unpack j hr v).2 := by
  rw [← physical j hr,← auxiliary j hr];exact forall_and


end JointAreaLaws.Unroll
