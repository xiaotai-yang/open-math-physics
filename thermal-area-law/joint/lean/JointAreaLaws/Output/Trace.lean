import JointAreaLaws.Output.Physical

/-! Uniformly computing a Gaussian approximation to the trace of two regularized words from four product insertions. -/
noncomputable section
namespace JointAreaLaws.Output
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Engine Segment Channel
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Format B]
    {X K : I → Type} [∀ i,Fintype (K i)] [∀ i,DecidableEq (K i)]
    {C : Context I} {L : ℕ} {D : Context J} {f : J → I} {T : Tape I}
    {P : Pool C L A X B} {z y : I → ℂ} {soft : Bool} {m : I → ℕ}
    {x : ∀ i,Fin (m i) → X i} {V : Shape (Engine.zero P.hc) K} {j : ∀ i,K i}
variable {Y Z Y' Z' : P.Probes}
namespace Line

def slots (P : Pool C L A X B) (x : ∀ i,Fin (m i) → X i) (Y : P.Probes)
    (i : I) (k : Fin (m i)) := Y i (x i k) (x i (finRotate (m i) k))

def observable (P : Pool C L A X B) (x : ∀ i,Fin (m i) → X i) (Y : P.Probes)
    (i : I) := relocate (finRotate (m i)) (slots P x Y i)

structure Suitable (P : Pool C L A X B) (x : ∀ i,Fin (m i) → X i) (Y : P.Probes) : Prop where
  compute : P.OnEdge Y
  norm : ∀ i k,‖slots P x Y i k‖ ≤ 1

theorem Suitable.bound (h : Suitable P x Y) (i : I) : ‖observable P x Y i‖ ≤ 1 :=
  relocate_norm _ (h.norm i)

theorem unit (P : Pool C L A X B) (x : ∀ i,Fin (m i) → X i) :
    Suitable P x (fun _ _ _ => 1) := ⟨P.empty,fun _ _ => norm_one.le⟩

def goal (h : Line T P soft V j x) (z y : I → ℂ) (Y Z Y' Z' : P.Probes) (i : I) :=
  Rates.target (h.E i) (z i) (y i) (observable P x Y i) (observable P x Z i)
    (observable P x Y' i) (observable P x Z' i)

variable (h : Line T P soft V j x)

theorem numerator (hz : Can P soft V z) (hy : Can P soft V y)
    (hz' : ∀ i,(z i).re = 1/4) (hy' : ∀ i,(y i).re = 1/4)
    (hY : Suitable P x Y) (hZ : Suitable P x Z) (hY' : Suitable P x Y') (hZ' : Suitable P x Z') :
    ∃ G : ∀ i, Numeric.Block (Pool.Four (K i)),
      Local C T (fun i => Code.pack ((Pool.four V).e i) (G i)) ∧
      ∀ i, (G i).Small (4*(P.a i).size) ∧
        ‖Matrix.trace (G i).value-((h.E i).Z:ℂ)*h.goal z y Y Z Y' Z' i‖ ≤
          (P.a i).tolerance*(h.E i).Z := by
  obtain ⟨h₁,_,_,ha,hs⟩ := hz
  obtain ⟨h₂,_,_,hb,ht⟩ := hy
  obtain ⟨U,R,F,hu,hr,hf⟩ := ha.products hb h.available h₁ h₂ h.known
    hY.compute hZ.compute hY'.compute hZ'.compute
  letI : ∀ i,Nonempty (K i) := fun i => ⟨j i⟩
  have hw := Fold.trace hf
  let G := Fold.closeAll F (Fold.cost P) x
  refine ⟨G,⟨hw.final (x := x) h.context (Fold.trace_cap hf) h.size h.letters,
    hw.size (Fold.trace_cap hf) h.size x⟩,?_⟩
  intro i
  have hU := hs U hu i _ (x i) (h.path i) (h.bound i) (P.legal_fields i (x i))
  have hR := ht R hr i _ (x i) (h.path i) (h.bound i) (P.legal_fields i (x i))
  have ho := (Fold.forward_correct (F i) (Fold.cost P i) (List.ofFn (x i))).finish
  rw [Fold.circle] at ho
  exact hU.numerator hR (h.nonempty i) (P.ha i) (hz' i) (hy' i) (h.total i)
    (hY.norm i) (hZ.norm i) (hY'.norm i) (hZ'.norm i) (j i) (j i)
    (fun k => F i (x i k) (x i (finRotate (m i) k)))
    (fun k => hf.accurate i _ _) ho

theorem trace (hz : Can P soft V z) (hy : Can P soft V y)
    (hz' : ∀ i,(z i).re = 1/4) (hy' : ∀ i,(y i).re = 1/4)
    (hY : Suitable P x Y) (hZ : Suitable P x Z) (hY' : Suitable P x Y') (hZ' : Suitable P x Z') :
    ∃ q : I → Gaussian,Local C T q ∧ ∀ i,
      ‖Bits.value (q i)-h.goal z y Y Z Y' Z' i‖ ≤ (P.a i).precisionGoal := by
  obtain ⟨U,hu,ht⟩ := h.numerator hz hy hz' hy' hY hZ hY' hZ'
  obtain ⟨D,hd,he⟩ := h.reference
  have hr (i) := (he i).read (h.E i).Z_pos ((h.cap i).trace (h.cap i)) (ht i).1
    (target_norm (h.E i) (hz' i) (hy' i) (hY.bound i) (hZ.bound i) (hY'.bound i)
      (hZ'.bound i)) (ht i).2
  refine ⟨fun i => Numeric.rational (8*(P.a i).size) (U i) (D i),
    (hu.pair hd).apply h.context ?_,fun i => (hr i).2⟩
  intro J E f hg hx
  have ha : Packed E (fun j => (Pool.four V).e (f j)) (fun j => U (f j)) := hx.fst
  have hb : Packed E (fun j => (Engine.score V).e (f j)) (fun j => D (f j)) := hx.snd
  have hv := (Engine.score V).width.pull hg
  have hm := (P.sc.lift hg).size
  exact ha.rational hb ((Pool.four V).width.pull hg) hv (hm.scale 8).known (hm.scale 8).size
    ((hv.size.add (hm.scale 4).size).add_right 4) fun i => (hr _).1

end Line


end JointAreaLaws.Output
