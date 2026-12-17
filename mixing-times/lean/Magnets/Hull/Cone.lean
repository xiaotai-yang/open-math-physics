import Magnets.Flow.Source

/-! # Positive linear combinations and symmetric perturbation intervals -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open scoped Kronecker
open Filter Topology
variable {a b c d u v w x y z t m h r f g δ ε : ℝ}
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {A B X Y : Op μ} {P Q V : Op μ → Prop}

inductive Cone {μ : Type} (P : Op μ → Prop) : Op μ → Prop where
  | gen {A} : P A → Cone P A
  | add {A B} : Cone P A → Cone P B → Cone P (A+B)
  | scale {A} {t : ℝ} : Cone P A → 0 ≤ t → Cone P ((t:ℂ) • A)

omit [Fintype μ] [DecidableEq μ] in
lemma Cone.mono (h : Cone P A) (v : ∀ ⦃X⦄, P X → Q X) : Cone Q A := by
  induction h with
  | gen p => exact .gen (v p)
  | add _ _ i j => exact i.add j
  | scale _ e i => exact i.scale e

omit [Fintype μ] [DecidableEq μ] in
lemma Cone.avg (h : Cone P A) (k : Cone P B) : Cone P ((1/2:ℂ) • (A+B)) := by
  simpa using (h.add k).scale (by norm_num : (0:ℝ) ≤ 1/2)

omit [Fintype μ] [DecidableEq μ] in
lemma Cone.linear (f : Op μ → ℝ) (g : Op μ → ℝ)
    (fa : ∀ X Y, f (X+Y) = f X + f Y) (ga : ∀ X Y, g (X+Y) = g X + g Y)
    (fm : ∀ (t : ℝ) X, f ((t:ℂ) • X) = t*f X) (gm : ∀ (t : ℝ) X, g ((t:ℂ) • X) = t*g X)
    (k : ∀ X, P X → f X ≤ g X) (h : Cone P A) : f A ≤ g A := by
  induction h with
  | gen p => exact k _ p
  | add _ _ i j => rw [fa,ga];exact add_le_add i j
  | scale _ e i => rw [fm,gm];exact mul_le_mul_of_nonneg_left i e

def Allows (P : Op μ → Prop) (r : ℝ) (A : Op μ) :=
  ∀ t : ℝ, |t| ≤ r → Cone P (1 + (t:ℂ) • A)

omit [Fintype μ] in
lemma Allows.weaken (h : Allows P r A) (e : b ≤ r) : Allows P b A :=
  fun t k => h t (k.trans e)

omit [Fintype μ] in
lemma Allows.avg (h : Allows P r A) (g : Allows P r B) :
    Allows P r ((1/2:ℂ) • (A+B)) := by
  intro t e
  have k := (h t e).avg (g t e)
  convert k using 1
  module

omit [Fintype μ] in
lemma Allows.sign (h : Allows P r A) (u : |b| = 1) : Allows P r ((b:ℂ) • A) := by
  intro t e
  rw [smul_smul,← Complex.ofReal_mul]
  exact h _ (by rw [abs_mul,u,mul_one];exact e)

omit [Fintype μ] in
lemma Allows.neg (h : Allows P r A) : Allows P r (-A) := by
  simpa using h.sign (show |(-1:ℝ)| = 1 by norm_num)

end Magnets.Lee.Flow
