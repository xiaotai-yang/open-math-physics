import ThermalSeparability.Small.Resources

/-! The small-volume branch. A neighborhood around the reference
provides both recovery and the local motion on the far side. -/
noncomputable section
namespace ThermalSeparability.Small
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Locality Analysis
open Bridge
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d R r : ℕ} {Λ : Box D d} {A G C : Λ.Region} {b L T t ξ : ℝ}
  {ρ : State Λ.Config} (g : C ⊆ G)

open JointAreaLaws.Box.Window
variable {i j n N : ℕ} {c K U q : ℝ}


theorem total {B ε : ℝ} (hB : 1 ≤ B) (hq : 0 < q) (hs : q ≤ 1) (he : ε ≤ B*q) :
    5*B*q + 8*√(2*(5*B*q)) + 4*√(4*ε) ≤ 64*B*√q := by
  have a : √B ≤ B := sqrt_le_iff.mpr (by constructor <;> nlinarith)
  have b : q ≤ √q := le_sqrt_of_sq_le (by nlinarith)
  have x : √(2*(5*B*q)) ≤ 4*B*√q := by
    rw [show (2*(5*B*q)) = 10*B*q by ring,sqrt_mul (by positivity),sqrt_mul (by norm_num)]
    have t : √(10:ℝ) ≤ 4 := sqrt_le_iff.mpr (by norm_num)
    gcongr
  have y : √(4*ε) ≤ 2*B*√q := by
    apply (sqrt_le_sqrt (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4))).trans
    rw [sqrt_mul (by norm_num),sqrt_mul (by positivity),show √(4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,sqrt_sq (by norm_num)] ]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a (sqrt_nonneg q))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  linarith only [x,y,mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ B),
    show 0 ≤ B*√q by positivity]

theorem outside (H : Λ.Local R b) (hb : 1 ≤ b) (hR : 1 ≤ R)
    (h : Remote D d R N) (hc : 0 < c) (hU : 0 < U) (he : Decay H.σ b U c)
    (dis : Disjoint A C) (gap : Λ.Gap A C r) (far : N*A.card ≤ r)
    (ht : 1 ≤ T) (e : Bridge.scale D d R c*b*T = r) :
    Approx (joint Λ H.σ dis) (64*(factor d U*A.card)*√(exp (-T/2))) := by
  obtain ⟨x,hx,_,_,_⟩ := gap.1
  have hn : 1 ≤ A.card := card_pos.mpr ⟨x,hx⟩
  have hn' := h.base.trans ((Nat.le_mul_of_pos_right _ hn).trans far)
  obtain ⟨G,i,j,hag,g,ga,gc,hi,hj,bd⟩ := neighborhood dis gap hn'
  obtain ⟨hb',hr,ti,ts,ta⟩ := timing hR Λ.size_pos hb hc e ht hi hj
  let B := factor d U * A.card
  let q := exp (-T/2)
  let L := sizeRate d A.card
  have ha : 0 ≤ L := size_pos _ Λ.size_pos
  obtain ⟨hB,u,f,k⟩ := volume_cost Λ.size_pos hU hn
  obtain ⟨a,d₀⟩ := fees ha ht k
  have hq : 0 < q := exp_pos _
  have hs : q ≤ 1 := exp_le_one_iff.mpr (by linarith)
  rcases le_total (Analysis.guard T L) 1 with hg|hg
  · have v := single_ppt hag g hB hq hs f (read_error hag ga he hb hU ta ht hB u)
    have w := repair v (by positivity)
    have nn : A.card ≤ r := (Nat.le_mul_of_pos_left _ (by linarith [h.base] : 0 < N)).trans far
    have acc : (Fintype.card (Λ.Basis A):ℝ)^2*travel H G j ≤ exp (-2*T) := by
      apply le_trans _ (h.absorb hR Λ.size_pos hn far hj ti)
      have hv := speed_pos D R Λ.size_pos
      have hv' := zero_lt_one.trans_le (volume_one D R)
      exact mul_le_mul (dim _ _) (boundary_price H hb hb' nn bd)
        (by unfold travel;positivity) (exp_pos _).le
    have l := locality g H hR (by linarith) gc hr ts
    have t := local_estimate g H.E.faithful hag l ht ha hg (dim _ _) acc
    exact ((convert_pair w t (surcharge_pos _ ha)).congr
      (original H.σ hag g dis)).mono (total hB hq hs d₀)
  · apply (approx_two _).mono
    have t : 1 ≤ B*√q := (hg.trans a).trans
      (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le (by nlinarith : q^2 ≤ q)) (by positivity))
    change 2 ≤ 64*B*√q
    linarith only [t]

end ThermalSeparability.Small
