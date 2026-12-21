import JointAreaLaws.Wiring.Program

/-! Uniform numerical queries for every physical row and the three endpoint couplings. The closing flag removes only the outgoing coupling. -/
noncomputable section
namespace JointAreaLaws.Wiring
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 170000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}
variable {a : ∀ i,Place (f i)} {l : ∀ i,Packing.Local R (width (f i))}
variable {p : ℕ} {L : I → List ℕ} {u : I → Pairing d p}
    {G : Shadow.Gauge I} {e : Code.Order (Letter d R)}
    {b : ∀ i,Fin (width (f i)+2)} {w : Fin 3}

namespace File
variable (h : File G.C f a) (sc : Scale G M.L fun i => (f i).plan)
    (e : Code.Order (Letter d R))
include h

theorem block (w : Fin 3) :
    Interior (sc.cell e) (fun i => terms (f i).toSource (6*(a i).val+2*w.val)
      (fun V => Packing.piece V (a i) w)) := by
  apply local_program h sc (by omega : 2*w.val < 6)
  intro J D g l u he hu
  exact section_grid (h.here.lift he) hu (sc.lift he) e w

include sc
theorem west :
    Grid (ends G e) (ends G e) fun i =>
      (circuit (f i).toSource (width (f i)) (a i)).west := by
  let F i : Func d R (width (f i)) (rows (f i)) (Letter d R × Letter d R) :=
    fun V => towardsWest V (a i)
  refine (local_program (S := ends G e) h sc (by decide : 1 < 6) F ?_).assemble
  intro J D g l u he hu
  have ha := h.here.lift he
  have hl := plate_grid (G := G.lift he) ha hu e 1 (b := fun _ => 0) (Calc.const D 0)
  have hr := plate_grid (G := G.lift he) ha hu e 0 (b := fun _ => Fin.last _) ha.k.succ
  have hc := hl.kronecker hr
  exact hc

theorem east :
    Grid (ends G e) (ends G e) fun i =>
      (circuit (f i).toSource (width (f i)) (a i)).east := by
  let F i : Func d R (width (f i)) (rows (f i)) (Letter d R × Letter d R) :=
    fun V => towardsEast V (a i)
  refine (local_program (S := ends G e) h sc (by decide : 3 < 6) F ?_).assemble
  intro J D g l u he hu
  have ha := h.here.lift he
  have hl := plate_grid (G := G.lift he) ha hu e 1 (b := fun _ => Fin.last _) ha.k.succ
  have hr := plate_grid (G := G.lift he) ha hu e 2 (b := fun _ => 0) (Calc.const D 0)
  have hc := hl.kronecker hr
  exact hc

theorem bond :
    Grid (ends G e) (ends G e) fun i =>
      (circuit (f i).toSource (width (f i)) (a i)).bond := by
  let F i : Func d R (width (f i)) (rows (f i)) (Letter d R × Letter d R) :=
    fun V => bridge V (a i)
  refine (local_program (S := ends G e) h sc (by decide : 5 < 6) F ?_).assemble
  intro J D g l u he hu
  have ha := h.here.lift he
  have hl := plate_grid (G := G.lift he) ha hu e 2 (b := fun _ => Fin.last _) ha.k.succ
  have hr := plate_grid (G := G.lift he) (h.next.lift he) hu e 0 (b := fun _ => 0) (Calc.const D 0)
  have hc := hl.kronecker hr
  exact hc

theorem present {close : I → Bool} (hb : Calc G.C close) :
    Presented sc e (fun i => localRow (f i) (a i) (close i)) :=
  ⟨h.block sc e 0,h.block sc e 1,h.block sc e 2,h.west sc e,h.east sc e,
    grid_ite hb (Grid.zero _ _) (h.bond sc e)⟩
end File

namespace Setup
variable (h : Setup C T f) (hm : Packing.Suitable M d R t)
include h

theorem readable : (h.board hm).Readable := by
  let S := h.board hm
  let project (i : (Σ i,Site (f i)) × ℕ) := i.1.1
  let x (i : (Σ i,Site (f i)) × ℕ) := i.1.2
  have hr := (Engine.zero (S.call.budget S.hc)).ext
  have he : Extension C S.bare.station.C project := S.call.outer.trans hr
  have hd : Calc S.bare.station.C (fun i => symbol (f (project i)) (x i)) := hr.lift S.call.arg
  have ht : File S.bare.station.C (fun i => f (project i)) (fun i => (x i).1) :=
    ⟨h.toBasics.lift he,hm.radius,hd.fst⟩
  exact ht.present (G := S.bare.station) S.bare.each S.e hd.snd

theorem layout : Output.Layout T (h.board hm) (h.direction hm) (fun i => height (f i)) (fun _ => id) :=
  h.uniform hm (h.readable hm)

end Setup


end JointAreaLaws.Wiring
