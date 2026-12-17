import Magnets.Percolation.Rise

/-! # Finite-size criterion strictly below the threshold

We use the unexplored-set argument for Bernoulli sharpness. All
probabilities and differentiations are finite-volume ones.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Percolation
variable {I Q W U V T : Region d} {F G K L : Finset (Edge d)}
  {p q a b z : ℝ} {n r : ℕ}

def frame (d r : ℕ) := axial (ball (0 : Site d) (r+1))

def Witness (d : ℕ) (p : ℝ) : Prop :=
  ∃ (r : ℕ) (Q : Region d), Q ⊆ ball 0 r ∧ 0 ∈ Q ∧ expect p (frame d r) (children Q 0) < 1

lemma ball_bound (v : 0 ≤ p) (k : p < q) (l : q < 1) (a : ¬ Witness d p) (r : ℕ) :
    (q-p)/(1+(q-p)) ≤ chance q (frame d r) (arm r) := by
  let Λ := ball (0 : Site d) (r+1)
  let W := Λ \ ball 0 r
  have i : (0 : Site d) ∈ Λ := mem_ball.mpr (near_self _ _)
  have f : ∀ Q ⊆ ball (0 : Site d) r, 0 ∈ Q → 1 ≤ expect p (frame d r) (children Q 0) :=
    fun Q m h => le_of_not_gt fun e => a ⟨r,Q,m,h,e⟩
  have z : q ∈ Set.Icc (0:ℝ) 1 := ⟨v.trans k.le,l.le⟩
  refine le_trans (integrated (K:=frame d r) v k l (connects_mono W 0) ?_)
    (chance_mono z ?_)
  · intro t m
    have j : t ∈ Set.Icc (0:ℝ) 1 := ⟨v.trans m.1.le,(m.2.trans l).le⟩
    apply score_estimate (axial_internal Λ) (sdiff_subset : W ⊆ Λ) i j
    intro Q u w
    have b : Q ⊆ ball 0 r := by
      intro y g
      obtain ⟨c,o⟩ := mem_sdiff.mp (u g)
      exact of_not_not fun n => o (mem_sdiff.mpr ⟨c,n⟩)
    exact (f Q b w).trans (children_mono ⟨v,k.le.trans l.le⟩ j m.1.le _ _ _)
  intro F _
  rintro ⟨y,m,c⟩
  exact ⟨y,c,fun b => (mem_sdiff.mp m).2 (mem_ball.mpr b)⟩

theorem finite_criterion (v : 0 ≤ p) (u : p < pc d) : Witness d p := by
  obtain ⟨q,k,l⟩ := exists_between u
  by_contra a
  have r := sub_pos.mpr k
  exact no_percolation (v.trans k.le) l
    ⟨_,by exact div_pos r (by positivity),ball_bound v k (l.trans_le (pc_le_one _)) a⟩

lemma frame_contains (o : Q ⊆ ball (0 : Site d) r)
    (a : ∃ i, e.2 = step e.1 i) (t : touches Q e) : e ∈ frame d r := by
  have q : Near 1 e.1 e.2 := by obtain ⟨i,j⟩ := a;rw [j];exact step_near _ _
  apply mem_axial.mpr
  refine ⟨?_,a⟩
  simp only [mem_ball]
  rcases t with m|m
  · have f := mem_ball.mp (o m)
    exact ⟨f.mono (by omega),f.trans q⟩
  have f := mem_ball.mp (o m)
  exact ⟨f.trans q.symm,f.mono (by omega)⟩

end Percolation
end Magnets
