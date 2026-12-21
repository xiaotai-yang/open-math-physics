import JointAreaLaws.Normalize.Window

/-! Computing a per-group exponential as a rational, with an absolute binary error target requested before the chain is traversed. -/
noncomputable section
namespace JointAreaLaws.Normalize
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine Wiring CkgGap
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}

variable {p b : I → ℕ} {z : I → ℚ}

theorem compute_exp (hc : Calc C C.r) (hz : Calc C z)
    (hb : Small C.r b) (hp : Small C.r p) (hu : ∀ i,|(z i:ℝ)| ≤ b i) :
    ∃ q : I → ℚ,Calc C q ∧ ∀ i,|(q i:ℝ)-exp (z i)| ≤ tiny (p i) := by
  let G := working hc
  have ha : Acc G (fun j => (z j.1:ℝ)) :=
    Acc.exactRat ((Engine.zero hc).ext.lift hz) ((moderate_rat hz.size).pull Prod.fst)
  have he := ha.exp (b := fun j => (b j.1:ℝ)) (fun j => hu j.1)
    (Moderate.exp (n := fun j => b j.1) (fun _ => le_rfl) (hb.reindex Prod.fst))
  obtain ⟨k,q,hq,ht⟩ := he.extract (hp.reindex Prod.fst)
  exact ⟨_,(onDemand hc k).lift hq,fun i => ht _ (working_high hc k i)⟩

theorem extend_calc {A : Type} [Format A] {x : I → A} (hx : Size C.r x)
    (he : Extension C D g) (hy : Calc D (fun j => x (g j))) :
    Extension (C.add x hx) D g :=
  ⟨he.1,Executes.pair hy he.2 D.scan D.small (scanner _)⟩

theorem local_exp (ht : Supply C T) (hc : Calc C C.r) (hz : Output.Local C T z)
    (hb : Small C.r b) (hp : Small C.r p) (hu : ∀ i,|(z i:ℝ)| ≤ b i) :
    ∃ q : I → ℚ,Output.Local C T q ∧ ∀ i,|(q i:ℝ)-exp (z i)| ≤ tiny (p i) := by
  let E := C.add z hz.size
  have he : Calc E E.r := (C.extendsBy _ hz.size).lift hc
  obtain ⟨q,hq,hy⟩ := compute_exp he (C.read _ hz.size) hb hp hu
  exact ⟨q,hz.apply ht (fun _ _ _ he hx => (extend_calc hz.size he hx).lift hq),hy⟩

def extra (j : Job M d R t) := 2*(window j+4*j.plan.prec)

theorem scale_value (h : Setup C T f) (hm : Packing.Suitable M d R t)
    (hz : Output.Local C T z) (he : ∀ i,|(z i:ℝ)-log (f i).energy.Z| ≤ 2*(f i).plan.delta) :
    ∃ q : I → ℚ,Output.Local C T q ∧ ∀ i,
      |(q i:ℝ)-exp (power (f i) (z i))| ≤ tiny (extra (f i)) := by
  have hx : Output.Local C T (fun i => power (f i) (z i)) :=
    hz.apply h.context fun _ _ _ hf hy =>
      hy.qneg.qdiv ((Calc.const _ 2).qmul (hf.lift h.number).toRat)
  have hs := window_size h.toBasics
  have hp := (hs.add ((h.scale h.known).prec.small.scale 4)).scale 2
  exact local_exp h.context h.known hx hs hp (fun i => power_bound _ hm (he i))


end JointAreaLaws.Normalize
