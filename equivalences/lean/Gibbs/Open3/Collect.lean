import Gibbs.Open3.TubeBound

/-! # Summing the field flags with fixed mask and syndrome -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Parity Gibbs.Bicolor Gibbs.Polymer
open scoped Classical
namespace Gibbs.Open3
variable {d k n R L a c : ℕ} {Λ X Y A B D P T F G Ω : Region d}
  {U V : Flags d} {Z : Code Λ} {s t : Bits Λ} {x : Site d}
local infixl:64 " ⊻ " => combine
variable {M : Sensor Λ} {p : Site d → ℂ} {μ : ℂ} {γ : ℝ} {ε : Bool}
  {b : Bits Λ}

lemma avg_sum {ι : Type} (V : Finset ι) (f : ι → Bits Λ → ℂ) (Z : Code Λ) (F : Region d) :
    (∑ i ∈ V, avg Z F (f i)) = avg Z F (fun s => ∑ i ∈ V, f i s) := by
  simp only [avg,tally,div_eq_mul_inv]
  rw [← sum_mul,sum_comm]

lemma marked_sum (j : (γ:ℂ) ≠ 1) (μ : ℂ) (s : Bits Λ) (P : Region d) :
    (1-(γ:ℂ))^P.card * (∑ Y ∈ P.powerset, ∏ x ∈ Y, marked γ μ s x) =
      Tube.product P μ (phase s) := by
  rw [← prod_one_add,← prod_const,← prod_mul_distrib,Tube.product]
  exact prod_congr rfl fun x _ => by rw [mark_sum j,mul_div_cancel₀ _ (sub_ne_zero.mpr j.symm)]

lemma collect_one (j : (γ:ℂ) ≠ 1) (d' : Disjoint F P) (v : X ⊆ P) :
    (1-(γ:ℂ))^X.card * (∑ Y ∈ X.powerset,
      (normal Z R c n D P p γ μ b).weight (shifted M b) (Bicolor.join (F ∪ Y) T)) =
    fee Z R c n D p F * Tube.opposite Z F X b (M T) μ := by
  have w (Y) (e : Y ∈ X.powerset) :
      (normal Z R c n D P p γ μ b).weight (shifted M b) (Bicolor.join (F ∪ Y) T) =
      fee Z R c n D p F * avg Z F
        (translate b (fun s => M T s * ∏ x ∈ Y, marked γ μ s x)) := by
    have l := (mem_powerset.mp e).trans v
    rw [normal_eval,syndrome_make d' l,selected_make d' l,pick_right]
  rw [sum_congr rfl w,← mul_sum,mul_left_comm,avg_sum,← avg_mul_left]
  refine congrArg (_ * ·) (same_avg ?_)
  intro s _
  simp only [translate,← mul_sum,Tube.integrand]
  rw [mul_left_comm,marked_sum j]

lemma collect_normal (j : (γ:ℂ) ≠ 1) :
    (1-(γ:ℂ))^(Ω ∩ P).card * Dilute.Z
      ((normal Z R c n D P p γ μ b).weight (shifted M b)) (flags Ω) =
    ∑ F ∈ (Ω \ P).powerset, ∑ T ∈ Ω.powerset,
      fee Z R c n D p F * Tube.opposite Z F (Ω ∩ P) b (M T) μ := by
  rw [joint_three,mul_sum]
  refine sum_congr rfl fun F i => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ =>
    collect_one j (disjoint_left.mpr fun _ l q => (mem_sdiff.mp (mem_powerset.mp i l)).2 q)
      inter_subset_right

lemma collect_bias_one (d' : Disjoint F P) (v : X ⊆ P) :
    (∑ Y ∈ X.powerset,
      (bias ε Z x b R c n D P p μ).weight M (Bicolor.join (F ∪ Y) T)) =
    priced ε Z R c n D P p F * Tube.integral (relax Z x b) F X (M T) μ := by
  rw [Tube.integral_sum,mul_sum]
  refine sum_congr rfl fun Y i => ?_
  have l := (mem_powerset.mp i).trans v
  rw [bias_weight,syndrome_make d' l,selected_make d' l,pick_right]

lemma collect_bias (j : P ⊆ Ω) :
    Dilute.Z ((bias ε Z x b R c n D P p μ).weight M) (flags Ω) =
    ∑ F ∈ (Ω \ P).powerset, ∑ T ∈ Ω.powerset,
      priced ε Z R c n D P p F * Tube.integral (relax Z x b) F P (M T) μ := by
  rw [joint_three,inter_eq_right.mpr j]
  exact sum_congr rfl fun _ i => sum_congr rfl fun _ _ =>
    collect_bias_one (disjoint_left.mpr fun _ l q => (mem_sdiff.mp (mem_powerset.mp i l)).2 q)
      (Subset.refl _)

lemma opposite_zero (Z : Code Λ) (F P : Region d) (w : Bits Λ → ℂ) (μ : ℂ) :
    Tube.opposite Z F P (zeros Λ) w μ = Tube.integral Z F P w μ :=
  shift_avg Z.zero _ _

end Gibbs.Open3
