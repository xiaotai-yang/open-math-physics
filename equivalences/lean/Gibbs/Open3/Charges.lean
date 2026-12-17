import Gibbs.Open3.Background

/-! # Simultaneous estimates for a fixed transverse field and a new interaction -/
noncomputable section
open Finset Gibbs.Mask Gibbs.Dilute Gibbs.Marked Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical
namespace Gibbs.Open3
variable {d r R k b : ℕ} {Λ X U : Region d} {D V W : Interaction d}
  {J q t : ℝ} {box : Region d → Region d}

def rate (J q : ℝ) (b : ℕ) := Real.exp (2*(J*b)) * boxCost q b
def allowance (d k r : ℕ) (J q : ℝ) := tolerance J (volume d k r) q / 2

lemma rate_pos (J : ℝ) (b : ℕ) (p : 0 < q) : 0 < rate J q b := by
  unfold rate boxCost
  positivity

lemma allowance_pos (d k r : ℕ) (J : ℝ) (p : 0 < q) : 0 < allowance d k r J q :=
  half_pos (tolerance_pos _ _ p)

lemma rate_mono (h : 0 ≤ J) (p : 0 < q) (e : q ≤ 1) :
    Monotone (rate J q) := by
  intro i j a
  unfold rate boxCost
  rw [← div_pow,← div_pow]
  have v : 1 ≤ 2 / q := (one_le_div p).mpr (by linarith)
  gcongr
  exact v

lemma exact_rate (d k r : ℕ) (J : ℝ) (p : 0 < q) :
    rate J q (volume d k r) * allowance d k r J q = 1/4 := by
  let b := volume d k r
  have x := (rate_pos J b p).ne'
  change rate J q b * ((1/2) / rate J q b / 2) = 1/4
  field_simp
  ring

lemma insertion_charge (g : Cover Λ k box) (a : Background Λ D k J)
    (p : 0 < q) (e : q ≤ 1) (i : X ∈ supports Λ) (u : RangeOn Λ V r) :
    rate J q (box X).card * ‖V X‖ ≤ rate J q (volume d k r) * ‖V X‖ := by
  by_cases v : V X = 0
  · simp [v]
  exact mul_le_mul_of_nonneg_right (rate_mono a.nonneg p e (g.size _ i _ (u _ i v)))
    (norm_nonneg _)

lemma charge_pair (g : Cover Λ k box) (a : Background Λ D k J)
    (p : 0 < q) (e : q ≤ 1) (i : X ∈ supports Λ) (u : RangeOn Λ W R)
    (v : RangeOn Λ V r) (w : t ∈ Set.Icc (0:ℝ) 1) :
    ‖insertion Λ D (W+V) t X‖ * boxCost q (box X).card ≤
      rate J q (volume d k R) * ‖W X‖ + rate J q (volume d k r) * ‖V X‖ := by
  have z : |t-1/2| ≤ 1 := abs_le.mpr (by constructor <;> linarith [w.1,w.2])
  have m := rate_pos J (box X).card p
  have j : 0 ≤ boxCost q (box X).card := by unfold boxCost; positivity
  rw [insertion,norm_neg]
  apply (mul_le_mul_of_nonneg_right (a.cost g i z) j).trans
  rw [mul_right_comm,← rate,Pi.add_apply]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) m.le).trans
  rw [mul_add]
  exact add_le_add (insertion_charge g a p e i u) (insertion_charge g a p e i v)

lemma charge_sum (p : 0 < q) (v : Incident Λ V (allowance d k r J q))
    {T : Finset (Region d)} (s : U ⊆ Λ) (i : T ⊆ supports Λ)
    (t : ∀ X ∈ T, ¬ Disjoint X U) :
    ∑ X ∈ T, rate J q (volume d k r) * ‖V X‖ ≤ (U.card : ℝ) / 4 := by
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (v.budget s T i t)
    (rate_pos J (volume d k r) p).le).trans
  rw [← mul_assoc,exact_rate d k r J p]
  exact le_of_eq (by ring)

theorem combined_limit (g : Cover Λ k box) (a : Background Λ D k J)
    (p : 0 < q) (e : q ≤ 1) (u : RangeOn Λ W R) (v : RangeOn Λ V r)
    (h : Incident Λ W (allowance d k R J q)) (j : Incident Λ V (allowance d k r J q)) :
    WeightedLimit Λ (Active Λ (W+V)) box (insertion Λ D (W+V)) q := by
  intro U i t w
  let T := eligible (Active Λ (W+V)) box U
  have f : T ⊆ supports Λ := (filter_subset _ _).trans active_sub
  have y : ∀ X ∈ T, ¬ Disjoint X U := by
    intro X o
    obtain ⟨_,s,x,m⟩ := box_terms active_sub (fun _ l => (g.boxes (W+V)).contain l) o
    exact not_disjoint_iff.mpr ⟨x,m,s m⟩
  apply (sum_le_sum (s := T) (fun X m => charge_pair g a p e (f m) u v w)).trans
  rw [sum_add_distrib]
  linarith [charge_sum p h i f y,charge_sum p j i f y]

end Gibbs.Open3
