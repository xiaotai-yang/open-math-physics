import Magnets.Lee.Wire

/-! # The Lee–Yang property for a matrix and its linear tests -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {ι : Type} [DecidableEq ι] {Λ S T : Finset ι}
  {x y : Λ} {A B C D : Op (Bits Λ)} {s : ι → ℝ} {z w : ℂ} {u v r t : ℝ}
open Filter Topology
variable {F G : Λ → Op Bool}

def Signs (s : ι → ℝ) := ∀ i, UnitSign (s i)
def Interior (s : ι → ℝ) (F : Λ → Op Bool) := ∀ i, Pure (s i.val) (F i)
def Nonvanishing (s : ι → ℝ) (L : Op (Bits Λ) →ₗ[ℂ] ℂ) :=
  ∀ F, Interior s F → L (weave F) ≠ 0

def test (A : Op (Bits Λ)) : Op (Bits Λ) →ₗ[ℂ] ℂ where
  toFun G := trace (A*G)
  map_add' _ _ := by rw [Matrix.mul_add,trace_add]
  map_smul' _ _ := by rw [Matrix.mul_smul,trace_smul];rfl

lemma test_apply (A B : Op (Bits Λ)) : test A B = trace (A*B) := rfl

def Stable (s : ι → ℝ) (A : Op (Bits Λ)) := Nonvanishing s (test A)
def Closed (s : ι → ℝ) (A : Op (Bits Λ)) := A ∈ closure {B | Stable s B}

lemma Stable.one (s : ι → ℝ) : Stable (Λ:=Λ) s 1 := by
  intro F h
  rw [test_apply,one_mul,weave_trace]
  exact prod_ne_zero_iff.mpr fun i _ => (h i).ne

lemma Stable.closed (p : Stable s A) : Closed s A := subset_closure p

def damp (s : ι → ℝ) (Λ : Finset ι) (r : ℝ) := weave fun i : Λ => wire (s i.val) r

omit [DecidableEq ι] in
lemma damp_one (p : Signs s) (Λ : Finset ι) : damp s Λ 1 = 1 := by
  simp only [damp,wire_limit (p _),weave_one]

omit [DecidableEq ι] in
lemma damp_cont (s : ι → ℝ) (Λ : Finset ι) : Continuous (damp s Λ) :=
  weave_cont.comp (continuous_pi fun _ => wire_cont _)

variable {L : Op (Bits Λ) →ₗ[ℂ] ℂ}

lemma Nonvanishing.partial (p : Nonvanishing s L) (g : Signs s)
    (h : r ∈ Set.Ico (0:ℝ) 1) (I : Finset Λ)
    (q : ∀ i ∈ I, F i = wire (s i.val) r) (k : ∀ i ∉ I, Pure (s i.val) (F i)) :
    L (weave F) ≠ 0 := by
  induction I using Finset.induction_on generalizing F with
  | empty => exact p F fun i => k i (notMem_empty _)
  | @insert a I u ih =>
    have m : ∀ Z, Pure (s a.val) Z → (L.comp (weaveAt F a)) Z ≠ 0 := by
      intro Z d
      apply ih (F:=Function.update F a Z)
      · intro j b
        rw [Function.update_of_ne (show j ≠ a by rintro rfl;contradiction)]
        exact q _ (mem_insert_of_mem b)
      intro j b
      by_cases e : j = a
      · rwa [e,Function.update_self]
      rw [Function.update_of_ne e]
      exact k _ (by simpa [e] using b)
    have y := wire_nonzero (g _) _ m h
    change L (weave (Function.update F a (wire (s a.val) r))) ≠ 0 at y
    rwa [← q a (mem_insert_self _ _),Function.update_eq_self] at y

lemma Nonvanishing.join (p : Nonvanishing s L) (g : Signs s)
    (h : r ∈ Set.Ico (0:ℝ) 1) : L (damp s Λ r) ≠ 0 :=
  p.partial g h univ (fun _ _ => rfl) (fun i k => (k (mem_univ i)).elim)

end Magnets.Lee
