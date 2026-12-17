import Magnets.Twin.Parameters

/-!
# Cutwidth bound for the exact rate-one CKG sampler

The graph can be disconnected. The result is uniform over all finite
subsets, all axial bond strengths of either sign, and the transverse field.
There is no commuting or high-temperature hypothesis.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

variable {I W : Region d} {F : Finset (Edge d)} {b B : ℝ}

open Twin Wave
variable {V : Interaction d} {w : Coupling d} {h : ℝ}

def LocalWeights (E : Finset (Edge d)) (w : Coupling d) (h J : ℝ) :=
  (∀ e ∈ E, ∀ a, |w e a| ≤ J) ∧ |h| ≤ J

def load (d R : ℕ) (J : ℝ) := strength d R J + J

lemma load_nonneg (d R : ℕ) (p : 0 ≤ J) : 0 ≤ load d R J := by
  unfold load strength
  positivity

lemma load_ok (Λ : Region d) (q : Short R E) (p : 0 ≤ J)
    (k : LocalWeights E w h J) :
    RangeOn Λ (exchange E w + field Λ h) R ∧
    Incident Λ (exchange E w + field Λ h) (load d R J) := by
  constructor
  · simpa only [max_self] using (exchange_range (Λ:=Λ) q w).add (field_range Λ h R)
  · intro i m
    exact (((exchange_cost q p k.1).add (field_cost Λ h)) i m).trans
      (add_le_add le_rfl k.2)

def widthRate (C : ℝ) (m : ℕ) (b : ℝ) := exp (-C*(1+log (2+(m:ℝ))+b))

theorem width_gap (d R : ℕ) (p : 0 ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ : Region d} {E : Finset (Edge d)}
      {w : Coupling d} {h b : ℝ} {D : Energy (Bits Λ)},
      Internal Λ E → Short R E → LocalWeights E w h J →
      D.mat = total Λ (exchange E w + field Λ h) → 0 ≤ b → Width Λ E b →
      GapAt (CKG.generator D (onsite Λ)) D.gibbs (widthRate C Λ.card b) := by
  let K := load d R J
  have k : 0 ≤ K := load_nonneg _ _ p
  let r := Rows.width d R K
  have f : 0 < r := Rows.width_pos _ _ k
  obtain ⟨n,s,l,o,q,v⟩ := pick_step f
  refine ⟨price n r J,price_pos n f p,?_⟩
  intro Λ E w h b D m a c e u t
  obtain ⟨g,z⟩ := load_ok Λ a p c
  have j : Scan (Safe D s (sizeCost n Λ.card (b*(48*J)))) Λ :=
    safe_scan m c.1 p e t (by linarith) (scale_low _ _ _) fun y yv i =>
      Rows.seed_strip e g z k i (yv.trans v)
  have w₀ := gap_of_safe e g z k l o q (scale_size _ _ (by positivity)) j
  exact fun A z₀ ha hm hl => (price_bound n _ f p u).trans (w₀ A z₀ ha hm hl)

end Magnets
