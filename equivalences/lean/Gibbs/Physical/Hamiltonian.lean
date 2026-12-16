import Gibbs.Physical.Labels
import Gibbs.Geometry.Assembly
import Gibbs.Merge.Perturbation

/-! # The physical interaction and its support and norm bounds -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Tiles Gibbs.Placement
open Gibbs.Parity hiding zero_add add_zero add_self
open scoped Classical symmDiff
namespace Gibbs.Physical
local notation "𝔹" => ZMod 2
local infixl:64 " ⊻ " => combine
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f u : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ} {P : Pruning.Pane}
  {X Y Λ : Region 2} {s v : Bits Λ} {m : Site 2} {R : Rule} {G : Pt → Gate}
variable {q₀ : Site 2} {o : ℕ}
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {K : ℝ} {S : Sample 2}

def cost (G : Pt → Gate) (K : ℝ) (l : Label k) : Op (Bits (support l)) :=
  diagonal fun s => ((if check G s (cell l) l.2 ≠ 0 then K else 0 : ℝ) : ℂ)

def table (k : ℕ) (G : Pt → Gate) (K : ℝ) : Interaction 2 :=
  Assembly.make (support (k := k)) (cost G K)

def limit (K : ℝ) := (count:ℝ)*K

lemma cost_norm (h : 0 ≤ K) (l : Label k) : ‖cost G K l‖ ≤ K := by
  apply norm_diagonal_bound h
  intro s
  rw [Complex.norm_real,Real.norm_eq_abs]
  split
  · rw [abs_of_nonneg h]
  rw [abs_zero];exact h

lemma hermitian : HermitianOn Λ (table k G K) :=
  Assembly.hermitian _ _ (fun _ => real_diagonal _) _

lemma finite_range : RangeOn Λ (table k G K) stride :=
  Assembly.finite_range _ _ (fun _ => foot_size _) _

lemma norm_limit (h : 0 ≤ K) : Incident Λ (table k G K) (limit K) :=
  Assembly.incident _ _ h (fun _ => cost_norm h _) (counted k) _

lemma one_diagonal (l : Label k) (X : Region 2) :
    ∃ f, Assembly.single (support l) (cost G K l) X = diagonal f := by
  by_cases e : X = support l
  · subst X
    rw [Assembly.at_support,cost]
    exact ⟨_,rfl⟩
  rw [Assembly.away e]
  exact ⟨fun _ => 0,diagonal_zero.symm⟩

lemma diagonal_term (a : X ⊆ Λ) : ∃ v, term Λ (table k G K) X = diagonal v := by
  choose v u using fun l : Label k => one_diagonal (G := G) (K := K) l X
  rw [term_eq a,table,Assembly.make,Finset.sum_apply]
  simp_rw [u]
  rw [sum_diagonal,localOp_diagonal]
  exact ⟨_,rfl⟩

end Gibbs.Physical
