import JointAreaLaws.Normalize.Multiplicity

/-! Subtracting the spectator entropy. Precision includes the binary length of the slot count and site count so that all multiplicity errors add up to at most delta. -/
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
variable {X K : I → Type} {B : Type} [Format B] [∀ i,Fintype (K i)]
    [∀ i,DecidableEq (K i)] {U : Device C T f X B} {soft : Bool}
    {V : Shadow.Shape (Engine.zero U.setup.known) K} {seed : ∀ i,K i}

open Output
variable (j : Job M d R t)
def bitsNeeded (j : Job M d R t) := 6*j.plan.prec + (slots j + j.n).size
def correction (j : Job M d R t) :=
  (slots j:ℚ) * logNat (bitsNeeded j) d.factorial -
    ∑ a : Fin d,(count j.Λ a:ℚ) * logNat (bitsNeeded j) (a.val+1)

theorem allowance :
    ((slots j:ℝ)+j.n)*tiny (bitsNeeded j) ≤ j.plan.delta := by
  have he : ((slots j:ℝ)+j.n) ≤ (2:ℝ)^(slots j+j.n).size := by
    exact_mod_cast (Nat.size_le.mp (le_refl (slots j+j.n).size)).le
  apply (mul_le_mul_of_nonneg_right he (tiny_pos _).le).trans
  rw [bitsNeeded,tiny,pow_add,_root_.mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  exact tiny_upper (n := 6*j.plan.prec) (x := 3*j.plan.prec) (by push_cast;linarith)

theorem correction_error (hr : 0 < R) : |(correction j:ℝ) -
    log (Fintype.card (Aux j.Λ R (width j) (rows j)))| ≤ j.plan.delta := by
  rw [log_spare j hr,correction,Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast,
    Rat.cast_sum,sub_sub_sub_comm,← Finset.sum_sub_distrib]
  apply (abs_sub _ _).trans
  apply le_trans _ (allowance j)
  rw [add_mul]
  apply add_le_add
  · rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (logNat_error _ (Nat.factorial_pos d)) (Nat.cast_nonneg _)
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (g := fun a => (count j.Λ a:ℝ)*tiny (bitsNeeded j)) ?_).trans
  · rw [← sum_mul,total_count];exact le_rfl
  intro a _
  rw [Rat.cast_mul,Rat.cast_natCast,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (logNat_error _ (Nat.succ_pos _)) (Nat.cast_nonneg _)

theorem qsum {A : Type} (h : Supply C T) (s : Finset A) (F : I → A → ℚ)
    (hc : ∀ a,Output.Local C T fun i => F i a) :
    Output.Local C T fun i => ∑ a ∈ s,F i a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have ht : Calc C (fun i => ∑ a ∈ (∅:Finset A),F i a) :=
      (Calc.const _ 0).congr fun _ => by simp
    exact ⟨h.read ht,ht.size⟩
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact ((hc a).pair ih).apply h fun _ _ _ _ hx => hx.fst.qadd hx.snd

namespace Setup
variable (h : Setup C T f)
include h

theorem slot_count : Calc C fun i => slots (f i) :=
  (h.number.mul h.step).mul (Calc.const _ 2)

theorem bit_count : Calc C fun i => bitsNeeded (f i) :=
  ((h.scale h.known).prec.scale 6).known.add ((slot_count h).add h.n).bitSize

theorem bit_cost : Small C.r fun i => bitsNeeded (f i) :=
  ((h.scale h.known).prec.small.scale 6).add ((slot_count h).add h.n).size.nat

theorem multiplicity (a : Fin d) : Output.Local C T fun i => count (f i).Λ a := by
  let P (_ : I) (x : ℕ) := decide (x = a.val+1)
  have ht := h.dims.filter h.context P (fun _ _ _ _ _ hx _ => hx.eq (Calc.const _ _))
  have hs : Size C.r (fun i => count (f i).Λ a) := h.n.size.below fun i =>
    (List.length_filter_le _ _).trans (dimensions_length _).le
  exact ⟨readLength ht.read ht.size (h.context.size ▸ hs),hs⟩

theorem correct : Output.Local C T fun i => correction (f i) := by
  have hlog := calc_logNat (bit_count h) (bit_cost h) (Calc.const _ d.factorial)
  have hl := (slot_count h).toRat.qmul hlog
  have hl' : Output.Local C T (fun i => (slots (f i):ℚ)*logNat (bitsNeeded (f i)) d.factorial) :=
    ⟨h.context.read hl,hl.size⟩
  have ht := qsum h.context univ (fun i (a : Fin d) =>
    (count (f i).Λ a:ℚ)*logNat (bitsNeeded (f i)) (a.val+1))
    (fun a => (multiplicity h a).apply h.context fun _ _ _ he hx =>
      hx.toRat.qmul (he.lift (calc_logNat (bit_count h) (bit_cost h) (Calc.const _ _))))
  exact (hl'.pair ht).apply h.context fun _ _ _ _ hx => hx.fst.qsub hx.snd
end Setup

theorem logZ (h : U.Ready soft V seed) :
    ∃ z : I → ℚ,Output.Local C T z ∧ ∀ i,|(z i:ℝ)-log (f i).energy.Z| ≤ 2*(f i).plan.delta := by
  obtain ⟨q,hq,he⟩ := h.line.logZ
  refine ⟨fun i => q i-correction (f i),(hq.pair (Setup.correct U.setup)).apply U.setup.context
    (fun _ _ _ _ hx => hx.fst.qsub hx.snd),?_⟩
  intro i
  have hv := he i
  rw [Remove.log_partition (h.base i)] at hv
  have hc := correction_error (f i) U.ok.radius
  rw [Rat.cast_sub,abs_le]
  rw [abs_le] at hv hc
  change -(f i).plan.delta ≤ _ ∧ _ ≤ (f i).plan.delta at hv
  constructor <;> linarith


end JointAreaLaws.Normalize
