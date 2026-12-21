import JointAreaLaws.Shadow.Matrices
import JointAreaLaws.Step.Build

/-! Building the core energy and the ordered elementary evolution from the same list of local terms. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Step
variable {I J : Type} {G : Gauge I} {D : Context J} {f : J → I}
    {X : I → Type} [∀ i,Fintype (X i)] {S : Shape G X}
    {L : ∀ i,Step.Terms (X i)} {z : I → ℂ} {b : I → ℝ} {n : I → ℕ}

def coeff {X : Type} (L : Step.Terms X) (j : Fin L.length) := (L.get j).1
def term {X : Type} (L : Step.Terms X) (j : Fin L.length) := (L.get j).2

structure Interior (S : Shape G X) (L : ∀ i,Step.Terms (X i)) : Prop where
  count : Calc G.C fun i => (L i).length
  length : Small G.w fun i => (L i).length
  factors : Values (Shape.interval (G := G) count length) (fun i => coeff (L i))
  terms : Matrices (Shape.interval count length) S S (fun i => term (L i))

namespace Interior
theorem lift (h : Interior S L) (he : Extension G.C D f) :
    Interior (S.lift he) (fun j => L (f j)) :=
  ⟨he.lift h.count,h.length.reindex f,h.factors.lift he,h.terms.lift he⟩

theorem lower (h : Interior S L) (hc : Calc G.C n) (hn : ∀ i,n i ≤ G.p i) :
    Interior (S.atBits hc (G.digits.mono hn)) L :=
  ⟨h.count,h.length,h.factors.lower hc hn,h.terms.lower hc hn⟩

theorem assemble (h : Interior S L) : Grid S S fun i => Step.mat (L i) := by
  let U := Shape.interval (G := G) h.count h.length
  apply (Grid.sum (S := S) (T := S) U (fun i j => coeff (L i) j • term (L i) j) ?_).congr
  · intro i
    rw [← List.sum_ofFn,Step.mat]
    conv_rhs => rw [← List.ofFn_get (L i),List.map_ofFn]
    rfl
  intro J D f j he hj
  exact ((h.terms.lift he).get hj).smul (h.factors.visit he hj)

theorem mass_take {A : Type} (L : Step.Terms A) (k : ℕ) : Step.mass (L.take k) ≤ Step.mass L := by
  have h : Step.mass (L.take k) + Step.mass (L.drop k) = Step.mass L := by
    unfold Step.mass
    rw [← List.sum_append,← List.map_append,List.take_append_drop]
  exact (le_add_of_nonneg_right (mass_pos _)).trans_eq h

variable [∀ i,DecidableEq (X i)] [∀ i,Nonempty (X i)]

theorem evolution (h : Interior S L) (hz : Near G z)
    (ht : ∀ i,∀ w ∈ L i,‖w.2‖ ≤ 1) (ha : ∀ i,‖z i‖*Step.mass (L i) ≤ b i)
    (hb : Moderate G.w (fun i => exp (b i))) : Grid S S fun i => Step.interior (L i) (z i) := by
  let P (i : I) k := Step.interior ((L i).take k) (z i)
  have hn (i) (k : ℕ) (_ : k ≤ (L i).length) (x y) : ‖P i k x y‖ ≤ exp (b i) := by
    have he := Step.interior_expansion (L := (L i).take k)
      (fun w hw => ht i w (List.mem_of_mem_take hw)) (z i)
    exact ((entry_le_norm _ _ _).trans he.value).trans
      (exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (mass_take _ _) (norm_nonneg _)).trans (ha i)))
  apply (Grid.repeat S S h.count h.length P hb hn
    ((Grid.one S).congr (fun _ => by simp [P,Step.interior])) ?_).congr fun _ => by simp [P]
  intro J D f k p he hc hl U V hk hu hv
  let t j : Fin (L (f j)).length := ⟨k j,hk j⟩
  have hx := ((h.factors.visit he (x := t) hu).lower hc hl)
  have ht := (((h.terms.lift he).get (j := t) hu).lower hc hl)
  have hw := (hz.lift he).lower hc hl
  apply (hv.mul ((Grid.one U).add (ht.smul (hw.mul hx)))).congr
  intro i
  dsimp only [P,Step.interior]
  rw [List.take_succ_eq_append_getElem (hk i),List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]
  rfl

end Interior


end JointAreaLaws.Shadow
