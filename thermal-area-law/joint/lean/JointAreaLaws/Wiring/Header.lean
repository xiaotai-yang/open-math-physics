import JointAreaLaws.Packing.Scale
import JointAreaLaws.Code.Deliver
import JointAreaLaws.Input.Bridge

/-! Common local information retained while traversing the chain. Heat inputs have no time or probe fields. -/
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

def common (j : Job M d R t) := (j.n,j.chain.2.1)

structure Basics (C : Context I) (f : I → Job M d R t) : Prop where
  size : Small C.r fun i => (f i).r
  n : Calc C fun i => (f i).n
  p : Calc C fun i => (f i).p
  B : Calc C fun i => (f i).B
  u : Calc C fun i => (f i).u

structure Setup (C : Context I) (T : Tape I) (f : I → Job M d R t) : Prop extends Basics C f where
  rate : C.r = fun i => (f i).r
  count : T.n = fun i => (f i).n
  context : Supply C T
  input : Reads T fun i => (f i).chain

structure Probes (C : Context I) (f : I → Job M d R t) : Prop where
  time : Calc C fun i => (f i).T
  left : Calc C fun i => (f i).left.table (f i).p
  right : Calc C fun i => (f i).right.table (f i).p

theorem Basics.lift (h : Basics C f) (he : Extension C D g) : Basics D (fun j => f (g j)) :=
  ⟨he.1.trans (h.size.reindex _),he.lift h.n,he.lift h.p,he.lift h.B,he.lift h.u⟩

theorem Setup.pull (h : Setup C T f) (g : J → I) :
    Setup (C.pull g) (T.pull g) fun j => f (g j) :=
  ⟨h.toBasics.lift (Extension.pull _ g),congrArg (fun z : I → ℕ => z ∘ g) h.rate,
    congrArg (fun z : I → ℕ => z ∘ g) h.count,h.context.pull g,h.input.pull g⟩

theorem Probes.lift (h : Probes C f) (he : Extension C D g) : Probes D fun j => f (g j) :=
  ⟨he.lift h.time,he.lift h.left,he.lift h.right⟩

theorem readLength {A : Type} [Format A] {L : I → List A} (h : Reads T L)
    (hi : Items T.r L) (hs : Size T.r fun i => (L i).length) :
    Reads T fun i => (L i).length :=
  (h.scan hi (fun _ k => k) (fun _ _ => ([] : List Unit)) (Reads.const T 0)
    (Sized.bounded hs (fun _ _ he => he)) fun _ _ _ _ _ hx _ =>
      (Calc.const _ []).pair hx.succ).snd

theorem common_read (hr : T.r = (fun i => (f i).r))
    (h : Reads T fun i => (f i).chain) : Reads T fun i => common (f i) := by
  have hi := (chain_valid f).addresses
  have hs := size_n f
  rw [← hr] at hi hs
  have he : (fun i => (f i).chain.1.length) = (fun i => (f i).n) :=
    funext fun _ => dimensions_length _
  exact ((readLength h.fst hi (he.symm ▸ hs)).congr (congrFun he)).pair h.snd.fst

theorem common_size (f : I → Job M d R t) :
    Size (fun i => (f i).r) (fun i => common (f i)) :=
  (size_n f).prod (chain_valid f).header

def basic (f : I → Job M d R t) := Context.encoded _ _ (common_size f)
def complete (f : I → Job M d R t) :=
  Context.encoded _ _ ((common_size f).prod (job_valid f).probes)

theorem beta_calc (hr : C.r = fun i => (f i).r) (h : Calc C fun i => common (f i)) :
    Calc C fun i => (f i).B :=
  calc_raised h.snd.fst (by rw [hr];exact small_p f) h.snd.snd.snd

theorem setup_basic (f : I → Job M d R t) (hf : M.fast = true) :
    Setup (basic f) (heatTape f) f := by
  have ht : Reads (heatTape f) (fun i => (f i).chain) := Reads.input _
  have hc := Calc.input (common_size f)
  have hb := beta_calc (f := f) rfl hc
  have hp : Calc (basic f) (fun i => (f i).p) := hc.snd.fst
  have he (i : I) : choose true (f i).p (f i).B 0 = (f i).u := by
    unfold Job.u;rw [hf]
    have eq : Input.test true (f i).p (f i).B 0 = Input.test true (f i).p (f i).B (f i).T :=
      funext fun _ => by simp [Input.test]
    unfold Input.choose;rw [eq]
  have hs : Small (basic f).r (fun i => choose true (f i).p (f i).B 0) :=
    (small_u f).mono fun i => (he i).le
  refine ⟨⟨Small.bound _,hc.fst,hp,hb,?_⟩,rfl,rfl,
    Supply.typed (common_size f) (common_read (f := f) rfl ht),ht⟩
  apply (calc_choose true hp hb (Calc.const _ 0) hs ?_).congr he
  intro i;rw [he]
  simpa only [Ready,hf,if_true] using (f i).search.1

theorem setup_complete (f : I → Job M d R t) :
    Setup (complete f) (raw f) f ∧ Probes (complete f) f := by
  have ht : Reads (raw f) (fun i => (f i).run) := Reads.input _
  have hc := Calc.input ((common_size f).prod (job_valid f).probes)
  have hb := beta_calc (f := f) rfl hc.fst
  have hp : Calc (complete f) (fun i => (f i).p) := hc.fst.snd.fst
  have hz : Calc (complete f) (fun i => (f i).T) :=
    calc_readReal hp (small_p f) hc.snd.fst
  exact ⟨⟨⟨Small.bound _,hc.fst.fst,hp,hb,
    calc_choose M.fast hp hb hz (small_u f) (fun i => (f i).search.1)⟩,
    rfl,rfl,Supply.typed _ ((common_read (f := f) rfl ht.fst).pair ht.snd),ht.fst⟩,
    hz,hc.snd.snd.fst,hc.snd.snd.snd⟩


end JointAreaLaws.Wiring
