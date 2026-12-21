import JointAreaLaws.Shadow.Repeat

/-! Running a local subcomputation at higher precision. The new digit count is chosen after obtaining a uniform error bound for all requested precisions. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Rates
variable {I J A : Type} [Format A] {G : Gauge I} {x : I → A} {X : I → Type}
    [∀ i,Fintype (X i)] {S : Shape G X} {F : ∀ i,X i → ℂ}

theorem Moderate.enlarge {w v : I → ℕ} {x : I → ℝ} (h : Moderate w x) (hg : Small v w) :
    Moderate v x := let ⟨k,hk,he⟩ := h;⟨k,hg.trans hk,he⟩

namespace Gauge
variable (G : Gauge I)

def larger (i : I) := G.w i+G.p i

theorem larger_small : Small G.C.r G.larger := G.budget.add G.digits
theorem larger_calc : Calc G.C G.larger := G.width.add G.precision

def budgetAt (j : I × ℕ) := G.C.r j.1+j.2
theorem old : Small G.budgetAt (fun j => G.C.r j.1) :=
  (Small.bound _).mono fun _ => Nat.le_add_right _ _
theorem freshSize : Small G.budgetAt Prod.snd := (Small.bound _).mono fun _ => Nat.le_add_left _ _

def caller : Context (I × ℕ) :=
  ⟨G.budgetAt,fun j => G.C.data j.1,G.C.scan.reindex Prod.fst,
    G.old.trans (G.C.small.reindex Prod.fst)⟩
def inner : Context (I × ℕ) := G.caller.add Prod.snd G.freshSize.encoded
theorem ext : Extension G.C G.inner Prod.fst :=
  ⟨G.old,(G.caller.extendsBy _ G.freshSize.encoded).2⟩
theorem ask : Calc G.inner Prod.snd := G.caller.read _ _
def fresh : Gauge (I × ℕ) :=
  ⟨G.inner,_,_,G.ext.small G.larger_small,G.freshSize,G.ext.lift G.larger_calc,G.ask⟩

theorem widen : Small G.fresh.w (fun j => G.w j.1) :=
  (Small.bound _).mono fun _ => Nat.le_add_right _ _
theorem allow : Small G.fresh.w (fun j => G.p j.1) :=
  (Small.bound _).mono fun _ => Nat.le_add_left _ _

def raised (k : ℕ) (i : I) := (i,(G.larger i+2)^k+G.p i)
theorem restore (k : ℕ) : Extension G.inner G.C (G.raised k) := by
  have hu := ((G.larger_small.add_right 2).pow k).add G.digits
  have hv := ((G.larger_calc.add (Calc.const _ 2)).pow_const k).add G.precision
  exact ⟨(Small.bound _).add hu,hv.carry⟩
theorem raised_high (k : ℕ) (i : I) : G.fresh.high k (G.raised k i) := Nat.le_add_right _ _

end Gauge

def Shape.fresh (S : Shape G X) : Shape G.fresh (fun j => X j.1) :=
  ⟨fun j => S.e j.1,G.widen.trans (S.small.reindex Prod.fst),G.ext.lift S.known⟩

theorem Values.refresh (h : Values S.fresh (fun j => F j.1)) :
    ∃ v : ∀ i,X i → Gaussian, Calc G.C (fun i => table (S.e i) (v i)) ∧
      ∀ i x,‖value (v i x) - F i x‖ ≤ tiny (G.p i) := by
  obtain ⟨v,hv,he⟩ := h.compute
  obtain ⟨k,hk⟩ := Moderate.limit he
  refine ⟨fun i => v (G.raised k i),(G.restore k).lift hv,?_⟩
  intro i x
  have hu := (loss_iff (G.raised_high k i)).mp (hk ⟨G.raised k i,x⟩)
  have eq : G.fresh.p (G.raised k i) - G.fresh.limit k (G.raised k i) = G.p i :=
    Nat.add_sub_cancel_left _ _
  rw [eq] at hu;exact hu

theorem Near.refresh {z : I → ℂ} (h : Near G.fresh (fun j => z j.1)) :
    ∃ v : I → Gaussian, Calc G.C v ∧ ∀ i,‖value (v i) - z i‖ ≤ tiny (G.p i) := by
  obtain ⟨v,hv,he⟩ := h.compute
  obtain ⟨k,hk⟩ := Moderate.limit he
  refine ⟨fun i => v (G.raised k i),(G.restore k).lift hv,?_⟩
  intro i
  have hu := (loss_iff (G.raised_high k i)).mp (hk (G.raised k i))
  have eq : G.fresh.p (G.raised k i) - G.fresh.limit k (G.raised k i) = G.p i :=
    Nat.add_sub_cancel_left _ _
  rw [eq] at hu;exact hu


end JointAreaLaws.Shadow
