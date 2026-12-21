import JointAreaLaws.Distill.Cold
import JointAreaLaws.Distill.Supply
import JointAreaLaws.Distill.Midpoint

/-! A chain with a single cut edge. The same Hamiltonians as in
Theorem 3(i) suffice at a colder constant temperature scale. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Gibbs Finset Real
open JointAreaLaws.Distill.Slots
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 65536
variable {m n k : ℕ} [NeZero m]

omit [NeZero m] in
theorem supply_size (b : ℝ) (hb : budgetFor 40 ≤ b) :
    ∃ m,40 ≤ m ∧ budgetFor m ≤ b ∧ b < budgetFor (m+1) := by
  have mono : Monotone budgetFor := by
    intro x y h
    unfold budgetFor
    gcongr
    norm_num
  obtain ⟨m,_,hl,hu⟩ := choose_size b ((mono (by decide : 8 ≤ 40)).trans hb)
  exact ⟨m, by
    by_contra! h
    exact hu.not_ge ((mono (show m+1 ≤ 40 from h)).trans hb),hl,hu⟩

omit [NeZero m] in
theorem supply_rate (b : ℝ) (hm : 40 ≤ m) (hk : 2*k=2^m)
    (hl : budgetFor m ≤ b/100000000) (hu : b/100000000 < budgetFor (m+1)) :
    lineRate b (1/100000000000000000000) ≤ (k:ℝ)/512*log 2 := by
  have hb : 0 < b := by
    have hh := (budget_floor m (by omega)).trans hl
    linarith [show (0:ℝ) < 2^m by positivity]
  have hlog : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [log_inv] at h;linarith
  have hm' : (2:ℝ)^m=2*k := by exact_mod_cast hk.symm
  have hscale := cost_to_rate _ m (by omega) hl hu
  have he : √(b/100000000) = √b/10000 := by
    rw [sqrt_div hb.le,show √(100000000:ℝ) = 10000 from by
      exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
  rw [lineRate,he,hm'] at hscale
  have hd : 0 < log (2+b/100000000) := log_pos (by linarith)
  rw [lineRate]
  apply le_trans (div_le_div_of_nonneg_left (by positivity)
    (by positivity : 0 < log (2+b/100000000)^(3/2:ℝ))
    (rpow_le_rpow hd.le (log_le_log (by positivity) (by linarith : 2+b/100000000 ≤ 2+b))
      (by norm_num)))
  rw [div_le_iff₀ (by positivity)] at hscale ⊢
  have ht := mul_le_mul_of_nonneg_left hlog
    (by positivity : 0 ≤ (k:ℝ) * log (2+b/100000000)^(3/2:ℝ))
  linarith [show 0 ≤ (k:ℝ) * log (2+b/100000000)^(3/2:ℝ) by positivity]

def threshold : ℝ := 100000000 * budgetFor 40
theorem threshold_pos : 0 < threshold := by
  unfold threshold budgetFor; positivity

theorem chain_supply (b : ℝ) (hb : threshold ≤ b) :
    ∃ (Λ : Box 1 128) (H : Λ.Local 2 b) (l : ℕ),
      (∃ W : Distill.Width Λ,2*W.start l=W.total) ∧ Λ.boundary (Λ.initial l) = 1 ∧
      Distill.Supply (Λ.onCut (Λ.initial l) H.σ).mat (lineRate b (1/100000000000000000000)) := by
  obtain ⟨m,hm,hl,hu⟩ := supply_size (b/100000000) (by unfold threshold at hb;linarith)
  letI : NeZero m := ⟨by omega⟩
  let n := 2^m-1
  let k := 2^(m-1)
  have hn : n+1=2^m := Nat.sub_add_cancel (by positivity : 0<(2:ℕ)^m)
  have hk : n+1=2*k := by rw [hn,show m = m-1+1 by omega,pow_succ']
  have hL : 100000000000 ≤ k := le_trans (by decide : 100000000000 ≤ (2:ℕ)^39)
    (Nat.pow_le_pow_right (by decide) (by omega))
  haveI : NeZero k := ⟨by omega⟩
  have hR : (n+1:ℝ) = 2^m := by exact_mod_cast hn
  have h : 132*cold m n ≤ b := by
    have hc : 132*cold m n = 100000000*budgetFor m := by
      unfold cold cooling rate cube budgetFor
      rw [hR];ring
    rw [hc];linarith
  obtain ⟨H,hH⟩ := ham_local m n (cold_pos m n).le h
  obtain ⟨D,hD⟩ := cold_decoder hn hk hL H.E hH
  refine ⟨chain m n,H,k*m,⟨widths m n,mid hk⟩,cut_size m hk,?_⟩
  have hs : Distill.Supply (mix k H.E.gibbs).mat (lineRate b (1/100000000000000000000)) :=
    .mk _ D (by rw [ZMod.card];exact hL) (by rw [ZMod.card];exact hD)
      (by rw [ZMod.card];exact supply_rate b hm (hk.symm.trans hn) hl hu)
  rw [mix,Distill.present_mat] at hs
  exact hs

end JointAreaLaws.Lower.Tape
