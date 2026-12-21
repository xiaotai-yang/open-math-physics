import JointAreaLaws.Wiring.Regimes
import JointAreaLaws.Remove.Trace

/-! A product observable in circuit order, built from one matrix-unit pair. The two outer cells come from neighboring records. -/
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
variable {X K : I → Type} {B : Type} [Format B] [∀ i,Fintype (K i)]
    [∀ i,DecidableEq (K i)] {U : Device C T f X B} {soft : Bool}
    {V : Shadow.Shape (Engine.zero U.setup.known) K} {seed : ∀ i,K i}

open Lower

theorem rotate_prod {A N : Type} [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A]
    (s : Equiv.Perm N) (M L R : N → Op A) :
    relocate s (fun j => M j ⊗ₖ (R j ⊗ₖ L (s j))) =
      tensor (fun j => M j ⊗ₖ (L j ⊗ₖ R j)) := by
  ext x y
  change (∏ i, M i (x i).1 (y i).1 *
    (R i (x i).2.2 (y i).2.2 * L (s i) (x (s i)).2.1 (y (s i)).2.1)) =
    ∏ i, M i (x i).1 (y i).1 *
      (L i (x i).2.1 (y i).2.1 * R i (x i).2.2 (y i).2.2)
  simp only [Finset.prod_mul_distrib]
  rw [Equiv.prod_comp s (fun i => L i (x i).2.1 (y i).2.1),mul_comm (∏ i,R i _ _)]

def insertion (j : Job M d R t) (l : List ℕ) (u : Pairing d t) (a b : Place j) :=
  sectionOp j.Λ l u a 1 R (width j) ⊗ₖ
    (sectionOp j.Λ l u a 2 R (width j) ⊗ₖ sectionOp j.Λ l u b 0 R (width j))

theorem insertion_small (j : Job M d R t) (l : List ℕ) (u : Pairing d t) (a b : Place j) :
    ‖insertion j l u a b‖ ≤ 1 :=
  kron_small (section_small ..) (kron_small (section_small ..) (section_small ..))

theorem insertion_eq (j : Job M d R t) (Z : j.Λ.Region) (u : Pairing d t) (hr : 0 < R) :
    relocate (finRotate (rows j)) (fun a => insertion j (sites Z) u a (finRotate _ a)) =
      onFactor (Packing.layout j.Λ (geometry j hr)) (Input.unit Z u) := by
  rw [lift_unit]
  exact rotate_prod _ (fun i => sectionOp j.Λ (sites Z) u i 1 R (width j))
    (fun i => sectionOp j.Λ (sites Z) u i 0 R (width j))
    (fun i => sectionOp j.Λ (sites Z) u i 2 R (width j))

namespace Device
variable (U : Device C T f X B) (O : ∀ i,Observable (f i).Λ t)
    (u : Pairing d t)

def insert : U.pool.Probes := fun i x y =>
  insertion (f i) (sites (O i).support) u (U.site i x).1 (U.site i y).1

theorem exact_insert (i : I) :
    Output.Line.observable U.pool U.input (U.insert O u) i =
      onFactor (U.packing i) (Input.unit (O i).support u) := by
  have he : Output.Line.slots U.pool U.input (U.insert O u) i =
      (fun a => insertion (f i) (sites (O i).support) u a (finRotate _ a)) := by
    funext a;simp only [Output.Line.slots,insert,U.valid]
  rw [Output.Line.observable,he]
  exact insertion_eq (f i) (O i).support u U.ok.radius

theorem available (ho : Calc C fun i => (O i).table (f i).p) :
    U.pool.OnEdge (U.insert O u) := by
  let P := U.pool
  let proj (j : Edge X × ℕ) := j.1.1
  let x (j : Edge X × ℕ) := j.1.2.1.1
  let y (j : Edge X × ℕ) := j.1.2.1.2
  have hr := (Engine.zero (P.call.line.budget P.hc)).ext
  have he : Extension C P.junction.C proj := P.call.line.outer.trans hr
  have ht := hr.lift P.call.line.arg
  have hl := U.extract he (x := x) ht.fst.fst
  have hd := U.extract he (x := y) ht.fst.snd
  have hu : UnitCode P.junction.C (fun i => sites (O (proj i)).support) (fun _ => u) :=
    ⟨he.lift ho.fst,Calc.const _ _,Calc.const _ _⟩
  have h₁ := section_grid (G := P.junction) hl.here hu P.edges P.e 1
  have h₂ := section_grid (G := P.junction) hl.here hu P.edges P.e 2
  have h₃ := section_grid (G := P.junction) hd.here hu P.edges P.e 0
  exact h₁.kronecker (h₂.kronecker h₃)

theorem suitable (ho : Calc C fun i => (O i).table (f i).p) :
    Output.Line.Suitable U.pool U.input (U.insert O u) :=
  ⟨U.available O u ho,fun _ _ => insertion_small ..⟩

def coeff (i : I) := ((O i).table (f i).p).probe d (f i).p u

include U in
theorem coeff_code (ho : Calc C fun i => (O i).table (f i).p) :
    Calc C (coeff O u) :=
  probe_code (u := fun _ => u) ho U.setup.p U.setup.p_small
    (Calc.const _ u.1.val) (Calc.const _ u.2.val)

def obs (i : I) := onFactor (U.packing i)
  (fixedProbe t (f i).p (O i).support (O i).V)

def expanded (ho : Calc C fun i => (O i).table (f i).p) :
    Output.Expansion T U.pool U.input (Pairing d t) (U.obs O) where
  c i a := coeff O a i
  localCoeff a := ⟨U.setup.context.read (U.coeff_code O a ho),(U.coeff_code O a ho).size⟩
  small i a := probe_norm (Z := (O i).support) _ (O i).bound a
  term a := U.insert O a
  valid a := U.suitable O a ho
  eq i := by
    rw [obs,observable_expansion _ (O i).limited,map_sum,Output.expand]
    exact sum_congr rfl fun a _ => by rw [map_smul,U.exact_insert];rfl
end Device


end JointAreaLaws.Wiring
