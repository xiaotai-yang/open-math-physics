import JointAreaLaws.Shadow.Matrices
import JointAreaLaws.Shadow.Leg

/-! Polynomial-precision evaluation of a complete buffer by doubling. The bit machine never enumerates the time histories. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Channel
variable {I J : Type} {G : Gauge I} {D : Context J} {f : J → I}
    {X Y : I → Type} [∀ i,Fintype (X i)] [∀ i,Fintype (Y i)]
    {S : Shape G X} {T : Shape G Y} {n d : I → ℕ}
    {N : Shape G (fun i => Fin (n i))} {F : Shape G (fun i => Fin (d i))}
    {E : ∀ i,Leg (d i) (X i)} {H : ∀ i,Leg (d i) (Y i)}
    {B : ∀ i,Op (X i × Y i)} {u v t b : I → ℝ}

structure Wing (N : Shape G (fun i => Fin (n i))) (F : Shape G (fun i => Fin (d i)))
    (S : Shape G X) (E : ∀ i,Leg (d i) (X i)) : Prop where
  weight : Values F (fun i j => (E i).weight j)
  gate : Matrices F S S (fun i => (E i).gate)
  levels : Stored N F (fun i => (E i).level)
  index : F.index fun i => (E i).index

theorem Wing.lift (h : Wing N F S E) (he : Extension G.C D f) :
    Wing (N.lift he) (F.lift he) (S.lift he) (fun j => E (f j)) :=
  ⟨h.weight.lift he,h.gate.lift he,h.levels.lift he,h.index.lift he⟩

theorem Wing.idle [∀ i,NeZero (d i)] [∀ i,DecidableEq (X i)]
    (N : Shape G (fun i => Fin (n i))) {hd : Calc G.C d} {hs : Small G.w d} (S : Shape G X) :
    Wing N (Shape.interval hd hs) S (fun i => Leg.idle (d i) (X i)) := by
  let F := Shape.interval (G := G) hd hs
  have hz : F.index (fun _ => 0) := Calc.const G.C (0:ℕ)
  constructor
  · apply Values.intro
    intro J D f j he hj
    exact (Near.ite (hj.eq (hz.lift he)) (Near.one _) (Near.zero _)).congr
      fun _ => by simp [Leg.idle,apply_ite Complex.ofReal]
  · apply Matrices.intro
    exact fun _ _ _ _ he _ => Grid.one _
  · apply Values.intro
    intro J D f p he hp
    let L := F.lift he
    have hh : ((N.lift he).prod ((L.prod L).prod L)).index p := hp
    have hu := hz.lift he
    exact (Near.ite ((hh.snd.fst.eq (hu.pair hu)).and (hh.snd.snd.eq hu))
      (Near.one _) (Near.zero _)).congr fun _ => by simp [entry,Leg.idle]
  exact hz

theorem Wing.initial (he : Wing N F S E) (hh : Wing N F T H)
    (hb : Grid (S.prod T) (S.prod T) B) :
    Cube F F (S.prod T) (fun i => Leg.table (B i) (E i) (H i) 0) := by
  have ha : Cube F F (S.prod T) (fun i => bondStep (B i) (E i).gate (H i).gate) := by
    apply Cube.intro
    intro J D f a b x y h hx hy hu hv
    have hl := (he.gate.lift h).get hx
    have hr := (hh.gate.lift h).get hy
    have hm : Grid ((S.lift h).prod (T.lift h)) ((S.lift h).prod (T.lift h))
        (fun i => B (f i)) := hb.lift h
    have hu' : ((S.lift h).prod (T.lift h)).index x := hu
    have hv' : ((S.lift h).prod (T.lift h)).index y := hv
    exact (hm.mul (hl.kronecker hr)).get hu' hv'
  exact ha.scale he.weight hh.weight

theorem Wing.tables [∀ i,DecidableEq (X i)] [∀ i,DecidableEq (Y i)]
    {hn : Calc G.C n} {hs : Small G.w n}
    (he : Wing (Shape.interval hn hs) F S E) (hh : Wing (Shape.interval hn hs) F T H)
    (hb : Grid (S.prod T) (S.prod T) B)
    (hle : ∀ i,LegBound (n i) (E i) (u i)) (hlh : ∀ i,LegBound (n i) (H i) (v i))
    (ht : ∀ i,‖B i‖ ≤ exp (t i)) (hc : ∀ i,0 ≤ u i+v i+t i)
    (hm : Moderate G.w fun i => exp (Kernel.ticks (n i)*(u i+v i+t i))) :
    Cube F F (S.prod T) (fun i => Leg.table (B i) (E i) (H i) (n i)) := by
  let V := S.prod T
  have hw := (Moderate.nat V.small).mul hm (fun _ => (exp_pos _).le)
  let P (i : I) k := Leg.table (B i) (E i) (H i) k
  apply Values.repeat (F.cube F V) hn hs (fun i k => vector (P i k)) hw _ (he.initial hh hb)
  · intro J D f k p hg hp hl V' hk hc' hP
    let U := (F.lift hg).atBits hp ((hg.small G.digits).mono hl)
    let A := (V.lift hg).atBits hp ((hg.small G.digits).mono hl)
    let j (l : J) := (⟨k l,hk l⟩ : Fin (n (f l)))
    have hQ : Cube U U A (fun i => P (f i) (k i)) := hP
    have h₁ := ((he.levels.lift hg).lower hp hl).get (j := j) hc'
    have h₂ := ((hh.levels.lift hg).lower hp hl).get (j := j) hc'
    have ha : Grid (U.prod U) U (fun i => (E (f i)).level (k i)) := h₁
    have hb' : Grid (U.prod U) U (fun i => (H (f i)).level (k i)) := h₂
    have hw := (hQ.join hQ).push ha.adjoint hb'.adjoint
    have eq (i : J) : P (f i) (k i+1) = Scan.compress
        (Kernel.join (P (f i) (k i)) (P (f i) (k i))) ((E (f i)).level (k i))
          ((H (f i)).level (k i)) := by unfold P Leg.table;rw [Channel.chain]
    have hz : Cube U U A (fun i => P (f i) (k i+1)) := hw.congr fun i => (eq i).symm
    exact hz
  intro i k hk j
  exact (entry_size _ _ _ _ _).trans (table_size (hle i) (hlh i) (ht i) (hc i) hk)

theorem Wing.bridge [∀ i,DecidableEq (X i)] [∀ i,DecidableEq (Y i)]
    {hn : Calc G.C n} {hs : Small G.w n}
    (he : Wing (Shape.interval hn hs) F S E) (hh : Wing (Shape.interval hn hs) F T H)
    (hb : Grid (S.prod T) (S.prod T) B)
    (hle : ∀ i,LegBound (n i) (E i) (u i)) (hlh : ∀ i,LegBound (n i) (H i) (v i))
    (ht : ∀ i,‖B i‖ ≤ exp (t i)) (hc : ∀ i,0 ≤ u i+v i+t i)
    (hm : Moderate G.w fun i => exp (Kernel.ticks (n i)*(u i+v i+t i))) :
    Grid (S.prod T) (S.prod T)
      (fun i => Leg.table (B i) (E i) (H i) (n i) (E i).index (H i).index) :=
  (he.tables hh hb hle hlh ht hc hm).grid he.index hh.index


end JointAreaLaws.Shadow
