import JointAreaLaws.Boundary.Cuts

/-! A common forced flag in the two copies of a squared transfer permits different physical virtual labels on either side of each cut. -/
noncomputable section
namespace JointAreaLaws.Boundary
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Channel Process Loop
variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X]
    [DecidableEq X]

def broken (p : Perm I) (S : Finset I) (anchor : J) (a b : I → J) (T : I → Op J) (i : I) : Op J :=
  Matrix.of fun j k => if i ∈ S → j = anchor then
    T i (atLabel b S i j) (atLabel a S (p i) k) else 0

abbrev Double (J : Type) := Bool × J × J

def data (T : FlagTile J X) : Op (Double J) :=
  Matrix.of fun a b => pair (T a.1 b.1) (T a.1 b.1) a.2 b.2

def front (a : I → Double J) (i : I) := ((a i).1,(a i).2.1)
def rear (a : I → Double J) (i : I) := ((a i).1,(a i).2.2)
def fixed (j : J) : Double J := (true,j,j)

def masked (p : Perm I) (s S : Finset I) (w : ℝ) (j : J) (a b : I → Double J)
    (T : I → FlagTile J X) (i : I) : Op (Double J) :=
  Matrix.of fun l r => (strength w s i l.1:ℂ) *
    broken p S (fixed j) a b (fun k => data (T k)) i l r

def splitTable (p : Perm I) (S : Finset I) (j : J) (a b : I → Bool × J)
    (T : I → FlagTile J X) (i : I) (l r : Bool) : Tile J X := fun u v =>
  let x := atLabel b S i (l,u)
  let y := atLabel a S (p i) (r,v)
  if i ∈ S → u = j then T i x.1 y.1 x.2 y.2 else 0

def doubled (p : Perm I) (s S : Finset I) (w : ℝ) (j : J) (a b : I → Double J)
    (T : I → FlagTile J X) (i : I) (l r : Bool) : Op (J × J) :=
  (strength w (s ∪ S) i l:ℂ) • pair
    (splitTable p S j (front a) (front b) T i l r)
    (splitTable p S j (rear a) (rear b) T i l r)

omit [Fintype I] [Fintype J] [DecidableEq X] in
theorem masking (p : Perm I) (s S : Finset I) (w : ℝ) (j : J) (a b : I → Double J)
    (T : I → FlagTile J X) (i : I) :
    masked p s S w j a b T i = Matrix.of fun x y : Double J =>
      doubled p s S w j a b T i x.1 y.1 x.2 y.2 := by
  ext ⟨l,u,v⟩ ⟨r,x,y⟩
  by_cases hi : i ∈ S
  · cases l
    · simp [masked,broken,fixed,doubled,strength,hi]
    by_cases hu : u = j
    · by_cases hv : v = j
      · subst u;subst v;by_cases hp : p i ∈ S <;>
          simp [masked,broken,fixed,doubled,strength,splitTable,data,atLabel,hi,hp,front,rear,
            Loop.transfer,pair,Loop.product,adj]
      simp [masked,broken,fixed,doubled,strength,splitTable,data,hi,hu,hv,
        Loop.transfer,pair,Loop.product,adj]
    simp [masked,broken,fixed,doubled,strength,splitTable,data,hi,hu,
      Loop.transfer,pair,Loop.product,adj]
  by_cases hp : p i ∈ S <;>
    simp [masked,broken,doubled,strength,splitTable,data,atLabel,hi,hp,front,rear,
      Loop.transfer,pair,Loop.product,adj]

omit [DecidableEq X] in
theorem masked_value (p : Perm I) (s S : Finset I) (w : ℝ) (j : J) (a b : I → Double J)
    (T : I → FlagTile J X) :
    value p (masked p s S w j a b T) =
      ∑ F ∈ upper (s ∪ S), ((w^F.card)^2:ℝ) •
        trace ((evaluate p (openFlag p S F j (front a) (front b) T))ᴴ *
          evaluate p (openFlag p S F j (rear a) (rear b) T)) := by
  rw [funext (masking p s S w j a b T),products,← (bits I).sum_comp,upper,sum_filter]
  refine sum_congr rfl fun F _ => ?_
  change value p (fun i => (strength w (s ∪ S) i (bits I F i):ℂ) •
    pair (openFlag p S F j (front a) (front b) T i) (openFlag p S F j (rear a) (rear b) T i)) = _
  rw [constants,← Complex.ofReal_prod,strength_prod,evaluate_pair]
  split
  · rw [Complex.real_smul]
  simp


end JointAreaLaws.Boundary
