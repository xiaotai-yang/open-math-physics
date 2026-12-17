import Magnets.Block.Complete
import Magnets.Rare.Square

/-! # Translating a deterministic pattern to a continuous exchange event -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

namespace Chiral
open AxisOrder Contour Filter
variable {n k m N M L : ℕ} {ε B p β c : ℝ} {a : Site 2}


local instance box_nonempty (d n : ℕ) : Nonempty (box d n) := (box_cube d n).nonempty.to_subtype

/-- The prescribed coefficients multiply XX + YY + ZZ, with inverse
temperature already included. Only retained edges need a prescription. -/
def Pattern (n M L : ℕ) (B ε : ℝ) : Prop :=
  ∀ (k : ℕ), L*(n+1) ≤ k → ∀ (N : ℕ) (a : Site 2), cube a k ⊆ box 2 N →
    ∃ E ⊆ axial (cube a k), ∃ w : Edge 2 → ℝ, (∀ e ∈ E, |w e| ≤ B) ∧
      ∀ (β : ℝ) (F : Finset (Edge 2)), F ⊆ axial (box 2 N) →
      F ∩ axial (cube a k) = E →
      ∀ j : Edge 2 → ℝ, (∀ e ∈ E, |β*j e/4 - w e| ≤ ε) →
        OrderedIsland (Λ:=box 2 N) (squareSample N β F j).energy n M

def regular (β : ℝ) := uniform 2 1 (Magnets.strength 2 1 (|β|/4)+|β|/4)

lemma regular_bounds (β : ℝ) : Bounds (regular β) 1 (Magnets.strength 2 1 (|β|/4)+|β|/4) :=
  uniform_bounds _ _ (by unfold Magnets.strength;positivity)

lemma square_reg (β : ℝ) {F : Finset (Edge 2)} {j : Edge 2 → ℝ}
    (f : F ⊆ axial (box 2 N)) (t : ∀ e, |j e| ≤ 1) : squareSample N β F j ∈ regular β :=
  ⟨magnet_range _ (sub_short f) _ _, (magnet_cost _ (sub_short f) (by positivity : 0 ≤ |β|/4)
    (isotropic_weights β _ t).1 _).mono (add_le_add le_rfl (isotropic_weights β F t).2)⟩

lemma prescribed {w j : ℝ} (v : 0 < β) (b : 4*(B+ε) ≤ β) (h : |w| ≤ B) :
    |4*w/β|+4*ε/β ≤ 1 ∧
    (|j-4*w/β| ≤ 4*ε/β → |β*j/4-w| ≤ ε) := by
  constructor
  · rw [abs_div,abs_mul,abs_of_pos v,abs_of_pos (by norm_num : (0:ℝ) < 4),←add_div,
      div_le_iff₀ v]
    linarith
  intro a
  rw [←mul_div_cancel_right₀ j v.ne',←sub_div,abs_div,abs_of_pos v,
    div_le_div_iff_of_pos_right v] at a
  obtain ⟨r,s⟩ := abs_le.mp a
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma Pattern.probability (u : Pattern n M L B ε) (b : 0 ≤ B) (v : 0 < β) (t : 4*(B+ε) ≤ β)
    (f : L*(n+1) ≤ k) (y : ∀ S ∈ regular β, ∀ [Nonempty S.sites],
      OrderedIsland S.energy n M → Lower S (exp (c*area 2 n)))
    {c' : ℝ} (w : c'*area 2 k ≤ c*area 2 n) : Rare.obstruct β (4*ε/β) c' k := by
  intro N a i
  obtain ⟨E,e,g,m,r⟩ := u k f N a i
  refine ⟨E,e,(fun x => if x ∈ E then 4*g x/β else 0),?_,?_⟩
  · intro x _
    dsimp only
    split
    · exact (prescribed (j:=0) v t (m _ ‹_›)).1
    rw [abs_zero,zero_add,div_le_iff₀ v];linarith
  intro F l j h q z d
  have k := r β F l q j (fun x H => (prescribed v t (m x H)).2
    (by simpa only [if_pos H] using z x (e H)))
  exact d ((@y _ (square_reg β l h) (box_nonempty 2 N) k).mono (exp_le_exp.mpr w))

end Chiral
end Magnets
