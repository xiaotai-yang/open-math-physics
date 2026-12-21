import JointAreaLaws.Merge.Singleton

/-! Data for open intervals. Closing an endpoint suppresses exactly the outgoing coupling and preserves the original record so a later join can restore it. -/
noncomputable section
namespace JointAreaLaws.Merge
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Rates Engine Walk Code Segment
variable {I J A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Format B]
    {X Y : I → Type} {C : Context I} {L : ℕ} {S : Board C L A X B}
    {i : I} {m n : ℕ} {W : S.Requests}

structure Route (S : Board C L A X B) (Y : I → Type) where
  read : ∀ i,Y i → Bool → X i
  unchanged : ∀ i x b,(S.row i (read i x b)).group = (S.row i (read i x false)).group
  zero : ∀ i x,(S.row i (read i x true)).bond = 0
  setEnd : ∀ (J : Type) (D : Context J) (f : J → I) (x : ∀ j,Y (f j)) (b c : J → Bool),
    Extension C D f → Calc D (fun j => S.call.data (f j) (read (f j) (x j) (b j))) →
    Calc D c → Calc D (fun j => S.call.data (f j) (read (f j) (x j) (c j)))

def ending (j : Fin m) := decide (j.val+1 = m)

theorem not_end (j : Fin m) (h : ending j ≠ true) : j.val+1 < m := by
  unfold ending at h;simp at h;omega

theorem next_val (j : Fin m) (h : ending j ≠ true) :
    (finRotate m j).val = j.val+1 := (Fold.rotate_mod _).trans (Nat.mod_eq_of_lt (not_end _ h))

namespace Route
variable (D : Route S Y)

def restrict (i : I) (y : Fin m → Y i) (j : Fin m) := D.read i (y j) (ending j)
def rows (i : I) (y : Fin m → Y i) (j : Fin m) := S.row i (D.restrict i y j)

theorem end_zero (y : Fin m → Y i) (j : Fin m) (h : ending j = true) :
    (D.rows i y j).bond = 0 := by rw [rows,restrict,h];exact D.zero _ _

theorem end_inter (y : Fin m → Y i) (j : Fin m) (h : ending j = true) :
    (D.rows i y j).inter = 0 := by rw [Row.inter,D.end_zero _ _ h,map_zero]

theorem grouped (i : I) (y : Fin m → Y i) :
    Grouped (D.rows i y) (finRotate m) ((S.a i).link (S.b i)) := by
  refine ⟨fun j => S.valid _ _,⟨?_,?_⟩,(S.a i).link_nn (S.pos i)⟩
  · intro j hj
    rw [Fin.lt_def,next_val j (fun h => hj (D.end_zero _ _ h))]
    omega
  intro j hj k hk
  rw [Fin.le_def,next_val j (fun h => hj (D.end_zero _ _ h))]
  exact hk

def interval (i : I) (y : Fin m → Y i) (hm : 0 < m) (hn : (m:ℝ) ≤ exp (S.a i).prec) :
    S.Interval i m := ⟨D.restrict i y,D.grouped _ _,hm,hn⟩

def system (i : I) (y : Fin m → Y i) := (D.grouped i y).line

theorem site (y : Fin m → Y i) (j : Fin m) :
    (D.system i y).site j = (S.row i (D.read i (y j) false)).group.value :=
  congrArg Field.Group.value (D.unchanged _ _ _)

theorem bond (y : Fin m → Y i) (j : Fin m) :
    (D.system i y).edge j = (S.row i (D.read i (y j) (ending j))).inter := rfl

theorem advance (y : Fin m → Y i) (j : Fin m) (h : (D.system i y).edge j ≠ 0) :
    (finRotate m j).val = j.val+1 := next_val j fun he => h (D.end_inter _ _ he)

end Route


end JointAreaLaws.Merge
