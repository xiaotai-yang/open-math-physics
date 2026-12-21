import JointAreaLaws.Plan.Lanes
import JointAreaLaws.Plan.Length

/-! Embedding the finite set of coordinates into a genuine square lattice with its graph distance. -/
noncomputable section
namespace JointAreaLaws.Plan
open Tree Clock Equiv Finset Router Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {m n s l r : ℕ}

def size (x : Point) := max x.1 x.2
def Fits (w : ℕ) (x : Point) := size x ≤ w

structure Window (m n s l r : ℕ) where
  w : ℕ
  data : ∀ c : Place m n,Fits w (pos s c)
  output : ∀ a : Port m l,Fits w (tip s a)
  path : ∀ i : PinAt m n s,Fits w (atPin i)
  slack : s+r ≤ w
  high : s < w
  tall : n+1 ≤ s
  wide : N m * (m+1) ≤ s

def fit {I : Type} [Fintype I] (p : I → Point) := ∑ i,size (p i)
theorem fit_all {I : Type} [Fintype I] (p : I → Point) (i : I) : Fits (fit p) (p i) :=
  single_le_sum (f := fun i => size (p i)) (fun _ _ => Nat.zero_le _) (mem_univ i)

def window (hn : n+1 ≤ s) (hw : N m * (m+1) ≤ s) (l r : ℕ) : Window m n s l r where
  w := s+r+1 + fit (pos (m := m) (n := n) s) + fit (tip (m := m) (l := l) s) +
    fit (atPin (m := m) (n := n) (s := s))
  data c := le_trans (fit_all _ c) (by omega)
  output a := le_trans (fit_all _ a) (by omega)
  path i := le_trans (fit_all _ i) (by omega)
  slack := by omega
  high := by omega
  tall := hn
  wide := hw

def squareSide (w : ℕ) : Fin 2 → ℕ := fun _ => w
def xy {b : Fin 2 → ℕ} (x : Site b) : Point := ((x 0).val,(x 1).val)

theorem xy_inj {b : Fin 2 → ℕ} : Function.Injective (xy (b := b)) := by
  intro x y h
  funext i;apply Fin.ext
  fin_cases i
  · exact (Prod.mk.inj h).1
  exact (Prod.mk.inj h).2

def put {w : ℕ} (x : Point) (h : Fits w x) : Site (squareSide w) :=
  fun i => if i = 0 then ⟨x.1,Nat.lt_succ_of_le ((le_max_left _ _).trans h)⟩ else
    ⟨x.2,Nat.lt_succ_of_le ((le_max_right _ _).trans h)⟩

@[simp] theorem xy_put {w : ℕ} (x) (h : Fits w x) : xy (put x h) = x := rfl

theorem xy_dist {d : ℕ} (Λ : Box 2 d) (x y : Λ.Point) :
    Λ.distance x y = dist (xy x) (xy y) := Λ.distance_two _ _

namespace Window
variable (W : Window m n s l r)

def floor : Floor (Copies m) m n l where
  side := squareSide W.w
  cell c := put _ (W.data c)
  lead a := put _ (W.output a)
  cell_inj _ _ h := pos_inj W.tall (congrArg xy h)
  lead_inj _ _ h := tip_inj s (congrArg xy h)
  apart _ _ h := pos_tip W.tall _ _ (congrArg xy h)

theorem cell_xy (c) : xy (W.floor.cell c) = pos s c := rfl
theorem lead_xy (a) : xy (W.floor.lead a) = tip s a := rfl

theorem adjacent : Adjacent W.floor := by
  constructor
  · intro v j;rw [xy_dist];exact pos_step _ _ _
  · intro e h j;rw [xy_dist];exact pos_next W.tall e h j
  · intro a j;rw [xy_dist];exact tip_step _ _ _
  intro a;rw [xy_dist];exact tip_contact _ _

def wires : Paths W.floor.grid (duration (m := m) n s) laneCount where
  place i j := put _ (W.path ⟨i,j⟩)
  space z := le_trans (degree (fun a : PinAt m n s => put _ (W.path a)) colorAt
    (fun a b h => pin_inj W.tall a b (congrArg xy h)) z) laneCount_eq.le
  step i j u h := by
    rw [xy_dist]
    change dist ((route n s i).path j.val) ((route n s i).path u.val) ≤ 1
    rw [h]
    unfold dist
    rw [Nat.dist_comm,Nat.dist_comm (((route n s i).path (u.val+1)).2),← dist]
    exact Route.move _ _

theorem wire_xy (a : PinAt m n s) : xy (W.wires.extra.loc a) = atPin a := rfl

theorem place_xy (i : Trace m) (j : Fin (duration n s i+1)) :
    xy (W.wires.place i j) = (route n s i).path j.val := rfl

theorem start_xy (i : Trace m) :
    xy (W.wires.head i) = pos s (entryPoint n i.1) := by
  rw [Paths.head,place_xy,Fin.val_zero,Route.start];rfl

theorem stop_xy (i : Trace m) :
    xy (W.wires.tail i) = pos s (exitPoint n i.1) := by
  rw [Paths.tail,place_xy,Fin.val_last,duration,Route.stop];rfl

theorem joined : joins W.wires :=
  ⟨fun i => xy_inj ((W.start_xy i).trans (W.cell_xy _).symm),
   fun i => xy_inj ((W.stop_xy i).trans (W.cell_xy _).symm)⟩

end Window

end JointAreaLaws.Plan
