import JointAreaLaws.Interlace.Duration

/-! Install an interleaved array in any sufficiently large common box. Only the source square needs to have a prescribed size. -/
noncomputable section
namespace JointAreaLaws.Interlace
open Real Finset Gibbs CkgGap Equiv Tree Clock Router Cells Plan
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {m n s l D : ℕ}
variable {w r : ℕ} {C : Color m D}

structure Frame (C : Color m D) (n s l w : ℕ) : Prop where
  tall : n+1 ≤ s
  wide : N m * D * D ≤ s
  data : ∀ x : Place m n,Fits w (C.data s x)
  output : ∀ x : Port m l,Fits w (C.output s x)
  path : ∀ x : C.Pin n s,Fits w (C.whereAt n s x)

theorem eventual (C : Color m D) (l : ℕ) (hn : n+1 ≤ s) (hw : N m*D*D ≤ s) :
    ∃ u,∀ w ≥ u,Frame C n s l w := by
  let a := fit (C.data (n := n) s)
  let b := fit (C.output (l := l) s)
  let c := fit (C.whereAt n s)
  refine ⟨a+b+c,fun w hv => ⟨hn,hw,?_,?_,?_⟩⟩
  · exact fun x => le_trans (fit_all (C.data s) x) (show a ≤ w by omega)
  · exact fun x => le_trans (fit_all (C.output s) x) (show b ≤ w by omega)
  exact fun x => le_trans (fit_all (C.whereAt n s) x) (show c ≤ w by omega)

namespace Frame
variable (W : Frame C n s l w)

def floor (W : Frame C n s l w) : Floor (Copies m) m n l where
  side := squareSide w
  cell x := put _ (W.data x)
  lead x := put _ (W.output x)
  cell_inj _ _ h := C.data_inj W.tall (congrArg xy h)
  lead_inj _ _ h := C.output_inj _ (congrArg xy h)
  apart _ _ h := C.apart W.tall _ _ (congrArg xy h)

theorem cell_xy (x) : xy (W.floor.cell x) = C.data s x := rfl
theorem lead_xy (x) : xy (W.floor.lead x) = C.output s x := rfl

theorem adjacent : Adjacent W.floor := by
  constructor
  · intro v j;rw [xy_dist];exact C.horizontal _ _ _
  · intro e h j;rw [xy_dist];exact C.vertical W.tall e h j
  · intro a j;rw [xy_dist];exact C.step _ _ _
  intro a;rw [xy_dist];exact C.contact _ _

def wires (W : Frame C n s l w) : Paths W.floor.grid (C.travel n s) laneCount where
  place i j := put _ (W.path ⟨i,j⟩)
  space z := le_trans (degree (fun a : C.Pin n s => put _ (W.path a)) (C.marking n s)
    (fun a b h => C.pin_inj W.tall a b (congrArg xy h)) z) laneCount_eq.le
  step i j u h := by
    rw [xy_dist]
    change Plan.dist ((C.path n s i).path j.val) ((C.path n s i).path u.val) ≤ 1
    rw [h]
    unfold Plan.dist
    rw [Nat.dist_comm,Nat.dist_comm (((C.path n s i).path (u.val+1)).2),← Plan.dist]
    exact Route.move _ _

theorem wire_xy (a : C.Pin n s) : xy (W.wires.extra.loc a) = C.whereAt n s a := rfl
theorem place_xy (i : Trace m) (j : Fin (C.travel n s i+1)) :
    xy (W.wires.place i j) = (C.path n s i).path j.val := rfl

theorem start_xy (i : Trace m) :
    xy (W.wires.head i) = C.data s (entryPoint n i.1) := by
  rw [Paths.head,place_xy,Fin.val_zero,Route.start];rfl

theorem stop_xy (i : Trace m) :
    xy (W.wires.tail i) = C.data s (exitPoint n i.1) := by
  rw [Paths.tail,place_xy,Fin.val_last,Color.travel,Route.stop];rfl

theorem joined : joins W.wires :=
  ⟨fun i => xy_inj ((W.start_xy i).trans (W.cell_xy _).symm),
   fun i => xy_inj ((W.stop_xy i).trans (W.cell_xy _).symm)⟩

end Frame


end JointAreaLaws.Interlace
