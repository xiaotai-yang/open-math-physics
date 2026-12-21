import JointAreaLaws.Engine.Size

/-! Physical and virtual indexing conventions. The internal slab coordinates are the base-cardinality digits, with the first coordinate least significant. -/
noncomputable section
namespace JointAreaLaws.Engine
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I A : Type} [Fintype A] {G : Shadow.Gauge I} {a : I → Plan} {L : ℕ}

def alphabet (A : Type) [Fintype A] : Code.Order A := Fintype.equivFin A

def tuple (e : Code.Order A) (k : ℕ) : Code.Order (Fin k → A) :=
  ((Equiv.arrowCongr (Equiv.refl _) e).trans finFunctionFinEquiv).trans
    (finCongr (by rw [Fintype.card_fun,Fintype.card_fin]))

theorem tuple_digit (e : Code.Order A) {k : ℕ} (x : Fin k → A) (j : Fin k) :
    (e (x j)).val = (tuple e k x).val / Fintype.card A ^ j.val % Fintype.card A := by
  let y (j : Fin k) := e (x j)
  exact (congrArg (fun z => (z j : Fin (Fintype.card A)).val)
    (finFunctionFinEquiv.symm_apply_apply y)).symm

theorem tuple_sum (e : Code.Order A) {k : ℕ} (x : Fin k → A) :
    (tuple e k x).val = ∑ j,(e (x j)).val * Fintype.card A ^ j.val :=
  finFunctionFinEquiv_apply (fun j => e (x j))

def wire (a : Plan) (ha : Plan.Alphabet A a) [Nonempty A] :=
  embedding (alphabet (Step.Side.Alpha A)) ha.capacity

namespace Scale
variable (h : Scale G L a)

def layer (h : Scale G L a) (e : Code.Order A) :
    Shape G (fun i => Layer ((a i).Inner A)) where
  e i := tuple e (a i).k
  small := (h.exponential (Fintype.card A) 16).small.mono fun i => by
    simp only [Layer,Plan.Inner,Fintype.card_fun,Fintype.card_fin,Plan.k]
    exact le_of_eq (by congr 1;ring)
  known := ((Calc.const _ (Fintype.card A)).pow h.k.known h.k.size).congr
    fun i => by simp [Layer,Plan.Inner]

def cell (h : Scale G L a) (e : Code.Order A) : Shape G fun i => (a i).Register A :=
  (Shape.fixed G e).core (h.layer e)
def physical (h : Scale G L a) (e : Code.Order A) : Shape G fun i => (a i).Physical A :=
  (h.cell e).prod ((h.cell e).prod (h.cell e))

def direct (h : Scale G L a) : Shape G (fun i => (a i).Direct) :=
  h.dim.indices.prod h.dim.indices
def nodes (h : Scale G L a) : Shape G (fun i => Fin (2*(a i).degree+1)) :=
  samples G h.degree.known h.degree.small
def filtered (h : Scale G L a) : Shape G (fun i => (a i).Grid) :=
  h.nodes.prod h.direct

theorem component {e : Code.Order A} {x : ∀ i,Layer ((a i).Inner A)}
    {j : ∀ i,Fin (a i).k} (hx : (h.layer e).index x) (hj : Calc G.C (fun i => (j i).val)) :
    (Shape.fixed G e).index (fun i => x i (j i)) :=
  ((hx.calc.div ((Calc.const _ (Fintype.card A)).pow hj
    (h.k.size.mono fun i => (j i).isLt.le))).mod (Calc.const _ (Fintype.card A))).congr
      fun _ => (tuple_digit e _ _).symm

include h
theorem rule [Nonempty A] (ha : ∀ i,Plan.Alphabet A (a i)) :
    Recipe G (fun i => (a i).schedule (wire _ (ha i))) := by
  have hg : Moderate G.w (fun i => (a i).gate⁻¹) := by
    refine h.area.huge.mono ?_
    intro i
    exact inv_anti₀ (tiny_pos _) (le_mul_of_one_le_left (tiny_pos _).le
      (by linarith [(a i).base_min] : 1 ≤ ((a i).base:ℝ)))
  exact ⟨h.dim.known,h.dim.small,h.levels.known,h.levels.small,
    known_embedding G _ (fun i => (ha i).capacity),known_embedding G _ (fun i => (ha i).capacity),
    h.gate,hg,(h.area.scale 50).tiny,(h.area.scale 50).huge,h.bulk,h.duration⟩

end Scale


end JointAreaLaws.Engine
