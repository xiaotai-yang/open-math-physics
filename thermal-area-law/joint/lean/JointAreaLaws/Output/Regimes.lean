import JointAreaLaws.Output.Trace

/-! Producing the grouped simulation interface in both regimes. The high-temperature case needs no optimization. The other case uses the calibrated tree. -/
noncomputable section
namespace JointAreaLaws.Output
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Engine Segment Channel
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Walk Merge Kernel
variable {I A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Format B]
    {X Y : I → Type} {C : Context I} {L : ℕ} {T : Tape I}
    {S : Board C L A X B} {m N : I → ℕ}

structure Layout (T : Tape I) (S : Board C L A X B) (D : Route S Y)
    (N : I → ℕ) (x : ∀ i,Fin (ticks (N i)) → Y i) : Prop where
  context : Supply C T
  data : S.Readable
  small : Small C.r N
  known : Calc C N
  bound : ∀ i, Route.fits S i (N i)
  long : Linear T.r T.n fun i => ticks (N i)
  read : Reads T fun i => List.ofFn (fun j => D.raw i (x i j))

namespace Layout
variable {D : Route S Y} {x : ∀ i,Fin (ticks (N i)) → Y i}
    (h : Layout T S D N x)

def warm (D : Route S Y) (x : ∀ i,Fin (ticks (N i)) → Y i) (i : I) :=
  D.restrict i (x i)
def cold (D : Route S Y) (x : ∀ i,Fin (ticks (N i)) → Y i)
    (v : ∀ i,S.State i (ticks (N i))) (i : I) (k : Fin (ticks (N i))) : S.Letter i :=
  (D.restrict i (x i) k,v i k)

include h

theorem count : Calc C (fun i => ticks (N i)) :=
  ((Calc.const _ 2).pow h.known h.small).congr fun _ => (ticks_eq _).symm

theorem cool (hs : S.Strong) :
    ∃ v : ∀ i,S.State i (ticks (N i)),
      Line T S.pool true S.sc.filtered (fun _ => (0,0,0)) (cold D x v) := by
  obtain ⟨v,hv,hR⟩ := D.calibrate h.context h.data hs h.small h.known h.bound h.long x h.read
  have he (i) := (S.a i).disk_size (zero_lt_one.trans_le (hs.one i))
  refine ⟨v,h.context,S.pool_ok h.data,S.filtered_index,fun i => (S.a i).grid_fit,
    sampled (S.pool_ok h.data) hs.range hs.disk hs.accept he,?_,h.count.size,
    fun _ => ticks_pos _,h.bound,fun i => D.grouped i (x i),?_⟩
  · apply hR.congr
    intro i
    rw [← D.encoded (hm := ticks_pos _) (hn := h.bound i)];rfl
  intro i
  have ht := (hv i).2
  rw [Conditioning.weight_eq _ _ (Board.fields_h (v i)),Flags.weight_empty] at ht
  exact ht

theorem warm_input :
    Reads T (fun i => List.ofFn
      (Fold.inputs (Fold.flag S.bare) (fun i => Fold.mark (warm D x i) ∅) i)) := by
  let U i j := D.raw i (x i j)
  let R i := Fold.inputs (Fold.flag S.bare) (fun i => Fold.mark (warm D x i) ∅) i
  apply (h.context.indexed U R (fun _ _ => ()) h.read (D.uniform.inputs x)
    h.count.size (Reads.const _ ()) (Sized.const _ (Size.const _ ())) ?_).fst
  intro J E f k he hk _ hv
  have hd : Calc E (fun j => ending (k j)) := hk.succ.eq (he.lift h.count)
  have ha := D.setEnd J E f (fun j => x (f j) (k j)) (fun _ => false)
    (fun j => ending (k j)) he hv hd
  apply ((ha.pair (Calc.const _ false)).pair (Calc.const _ ())).congr
  intro j;simp [R,Fold.inputs,Fold.flag,Fold.mark,warm,Route.restrict];rfl

theorem heat (hs : ∀ i,S.b i ≤ 1) :
    Line T S.bare false S.sc.direct (fun _ => (0,0)) (warm D x) := by
  have hz : S.bare.Range false (Fold.HalfTime I) := by
    refine ⟨S.half,(Near.rat _ (1/2)).congr (by intro;norm_num [Fold.HalfTime]),?_,fun _ _ => rfl⟩
    intro i
    exact (mul_le_of_le_one_left (S.pos i) (by norm_num [Fold.HalfTime])).trans
      ((hs i).trans (by linarith [(S.bare.a i).base_min]))
  refine ⟨h.context,S.bare_ok h.data,S.direct_index,fun i => (S.a i).direct_fit,
    direct (S.bare_ok h.data) hz,h.warm_input,h.count.size,fun _ => ticks_pos _,h.bound,
    fun i => D.grouped i (x i),?_⟩
  intro i E
  let H := D.grouped i (x i)
  have hg := H.layout
  have ht := H.line.total_upper (soft := false) Field.legal_zero
    (b := 3*(2*(S.a i).link (S.b i))) (fun j => by
      simpa using hg.tag_norm Field.legal_zero hg.limit_weak j) (S.a i).weight
  rw [Fintype.card_fin] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right ((S.a i).weak_total (h.bound i) (hs i))
    (E ∅).Z_pos.le)

end Layout


end JointAreaLaws.Output
