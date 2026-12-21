import JointAreaLaws.Serialize.Write

/-! Producing trains together with their dimension bounds and physical approximation errors. The cost includes each physical and virtual entry of every site. -/
noncomputable section
namespace JointAreaLaws.Serialize
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine Wiring CkgGap Ribbon Unroll
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}
variable {X K : I → Type} {B : Type} [Format B] [∀ i,Fintype (K i)]
    [∀ i,DecidableEq (K i)] {U : Device C T f X B} {soft : Bool}
    {V : Shadow.Shape (Engine.zero U.setup.known) K} {seed : ∀ i,K i}

variable {q : I → ℚ}

omit [(i : I) → DecidableEq (K i)] in
theorem write_chain (H : U.Ready soft V seed) {Y : I → Type}
    [∀ i,Fintype (Y i)] [∀ i,DecidableEq (Y i)] [∀ i,Nonempty (Y i)]
    {S : Shadow.Shape (Engine.zero U.setup.known) Y}
    {F : ∀ i,Ribbon.Chain (f i) (Y i)} (hf : Ribbon.Readable U S F) (hq : Output.Local C T q) :
    ∃ L : ∀ i,Train (f i).Λ,Emits T (fun i => (L i).bits) ∧
      Code.Small T.r (fun i => (L i).bond) ∧ ∀ i,(L i).amplitude =
        Normalize.output (f i) U.ok.radius (q i) (result (f i) (F i)) := by
  refine ⟨make U S F q,emits H hf hq,?_,fun _ => represented _⟩
  rw [← U.setup.context.size]
  exact size

theorem heat (H : U.Ready soft V seed) (hq : Output.Local C T q)
    (hs : ∀ i,Normalize.Close (f i) (q i)) :
    ∃ L : ∀ i,Train (f i).Λ,Emits T (fun i => (L i).bits) ∧
      Code.Small T.r (fun i => (L i).bond) ∧ ∀ i,
      matHsNorm ((L i).amplitude - (f i).H.root) ≤ (f i).ε/64 := by
  obtain ⟨W,hw,hv⟩ := Normalize.half_output H hs
  letI : ∀ i,Nonempty (K i) := fun i => ⟨seed i⟩
  have ht := from_give (U := U) (V := V) (W := W) hw
  obtain ⟨L,hL,hb,he⟩ := write_chain H ht hq
  refine ⟨L,hL,hb,fun i => ?_⟩
  rw [he i]
  exact hv i

theorem word (H : U.Ready soft V seed) (hq : Output.Local C T q)
    (hs : ∀ i,Normalize.Close (f i) (q i)) {s r : I → ℝ}
    (ht : Output.Can U.pool soft V (fun i => Perturb.step (r i)))
    (hh : ∀ i,Perturb.Small (f i).H.E (f i).energy (s i) (r i) (f i).slack)
    (O : ∀ i,Observable (f i).Λ t)
    (ho : ∀ i,Perturb.Change (O i).V (fixedProbe t (f i).p (O i).support (O i).V) (f i).slack)
    (hc : Calc C fun i => (O i).table (f i).p) :
    ∃ L : ∀ i,Train (f i).Λ,Emits T (fun i => (L i).bits) ∧
      Code.Small T.r (fun i => (L i).bond) ∧ ∀ i,
      matHsNorm ((L i).amplitude - (f i).H.probeWord (s i) (O i).V) ≤ (f i).ε := by
  obtain ⟨W,hw,hv⟩ := Normalize.probe_output H hs ht hh O ho
  letI : ∀ i,Nonempty (Ribbon.Index d t (Pool.Virtual (K i))) := fun i => by
    have hd : 0 < d := by exact_mod_cast Input.dim (f i).Λ
    let k : Fin (d^t) := ⟨0,pow_pos hd _⟩
    exact ⟨((k,k),(false,seed i),(false,seed i))⟩
  have ht' := from_give (U := U) (V := V) (W := W) hw
  have hn := decorate_read (O := O) ht' hc
  obtain ⟨L,hL,hb,he⟩ := write_chain H hn hq
  refine ⟨L,hL,hb,fun i => ?_⟩
  rw [he i,Ribbon.Source.inserted_eq]
  exact (hv i).trans (by linarith [(f i).ask.eps])

theorem first (H : U.Ready soft V seed) (hp : Wiring.Probes C f) (hq : Output.Local C T q)
    (hs : ∀ i,Normalize.Close (f i) (q i)) :
    ∃ L : ∀ i,Train (f i).Λ,Emits T (fun i => (L i).bits) ∧
      Code.Small T.r (fun i => (L i).bond) ∧ ∀ i,
      matHsNorm ((L i).amplitude - (f i).H.staticWord (f i).left.V) ≤ (f i).ε := by
  obtain ⟨L,hL,hb,he⟩ := word H hq hs (s := fun _ => 0) (r := fun _ => 0)
    H.static (fun i => ((f i).compared U.ok.enough).static)
    (fun i => (f i).left) (fun i => (f i).changeV U.ok.enough) hp.left
  refine ⟨L,hL,hb,fun i => ?_⟩
  simpa only [Trains.static] using he i

theorem second (H : U.Ready soft V seed) (hp : Wiring.Probes C f) (hq : Output.Local C T q)
    (hs : ∀ i,Normalize.Close (f i) (q i)) :
    ∃ L : ∀ i,Train (f i).Λ,Emits T (fun i => (L i).bits) ∧
      Code.Small T.r (fun i => (L i).bond) ∧ ∀ i,
      matHsNorm ((L i).amplitude - (f i).H.probeWord (f i).s (f i).right.V) ≤ (f i).ε :=
  word H hq hs (s := fun i => (f i).s) (r := fun i => (f i).relTime)
    (H.dynamic hp) (fun i => (f i).compared U.ok.enough)
    (fun i => (f i).right) (fun i => (f i).changeW U.ok.enough) hp.right


end JointAreaLaws.Serialize
