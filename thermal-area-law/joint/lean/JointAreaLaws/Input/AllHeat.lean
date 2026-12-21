import JointAreaLaws.Input.FullHeader
import JointAreaLaws.Train.DoubleLayer

/-! Gibbs simulation for every positive chain length and every tolerance strictly between zero and one. A constant in the exponent covers the finite regime where log(n/ε) tends to zero. -/
noncomputable section
namespace JointAreaLaws.Input
open Bits Code Finset Gibbs Matrix Real Box.Local
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open CkgGap
variable {d R : ℕ} {b ε : ℝ} {Λ : Box 1 d}

theorem inputs (H : Λ.Local R b) (h : H.term ∅ = 0) (p q : ℕ) :
    ∃ w,H.Input p q w := by
  classical
  let l := univ.filter (fun Z => H.term Z ≠ 0)
  exact ⟨_,h,l.toList,l.nodup_toList,fun _ => by simp [l],rfl⟩

theorem probe_inputs {k : ℕ} {V : Op Λ.Config} (h : Λ.Probe k V) (p : ℕ) :
    ∃ w,ProbeInput k p V w := by
  obtain ⟨hV,Z,hZ,he⟩ := h
  exact ⟨_,hV,Z,hZ,he,rfl⟩

def HeatAtAll (d R : ℕ) : Prop :=
  ∃ (P : Machine) (a : ℕ) (K : ℝ),0 < K ∧
    ∀ b : ℝ,0 < b → ∀ (Λ : Box 1 d) (H : Λ.Local R b) (ε : ℝ),0 < ε → ε < 1 →
    ∀ w,H.Input (precision a Λ.length b 0 ε) (accuracy ε) w →
    ∃ (T : Train Λ) (z : ℚ) (n : ℕ),
      let u := K*(1+fastScale b (accuracyScale Λ.length ε))
      let Φ := Train.contract T.zeroIndex T.mps
      let σ := Train.contract (T.zeroIndex,T.zeroIndex) T.mpo
      P.Runs w (T.bits ++ rat z) n ∧ BitBudget Λ.length n u ∧
      log T.bond ≤ u ∧ log (Fintype.card (Fin T.bond × Fin T.bond)) ≤ u ∧
      matHsNorm Φ = 1 ∧ matHsNorm (Φ-H.root) ≤ ε/2 ∧
      σ.PosSemidef ∧ σ.trace = 1 ∧ trNorm (σ-H.σ.mat) ≤ ε ∧
      |(z:ℝ)-log H.E.Z| ≤ ε

theorem run_heat_all {M : Mode} (hf : M.fast = true) (h : Heat M d R) : HeatAtAll d R := by
  obtain ⟨T,z,ht,hs,he⟩ := h
  obtain ⟨P,K,hK,hp⟩ := compile_heat_full (id : Job M d R 0 → _) ht (hs.add (hs.pow 2))
  refine ⟨P,M.a+1,2*K,by positivity,?_⟩
  intro b hb Λ H ε hε hu w hw
  have hn : 1 ≤ Λ.length := Nat.succ_pos _
  have hg := half_tolerance hn hε hu
  rw [← full_bits M.a hn hb 0 hε hu,← full_accuracy hε hu,← mul_zero b] at hw
  obtain ⟨h₀,l,hl,hz,rfl⟩ := hw
  let j := fromList M hb hg (s := 0) (fun _ => by rw [abs_zero];exact M.hc)
    (dummy Λ) (dummy Λ) H h₀ l hl hz
  obtain ⟨t,hP,hB,hL⟩ := hp j
  have hrate : K*j.scale ≤ 2*K*(1+fastScale b (accuracyScale Λ.length ε)) := by
    have hx := mul_le_mul_of_nonneg_left (all_fast hb hn hε hu) hK.le
    simp only [Job.scale,Mode.rate,hf,if_true]
    exact hx.trans_eq (by ring)
  simp only [id_eq,Source.wire] at hP hB hL
  have hh := hL.trans hrate
  have ht' := he j
  have hT := Trains.normalize H (T := T j) (ε := ε/2) ht'.1 hg.2.1
  have hb₀ : 0 < (T j).bond := Nat.succ_pos _
  have h₁ := (log_le_log (Nat.cast_pos.mpr hb₀) (Nat.cast_le.mpr (Nat.le_add_right _ _))).trans hh
  have h₂ := (log_le_log (Nat.cast_pos.mpr (pow_pos hb₀ 2))
    (Nat.cast_le.mpr (Nat.le_add_left _ _))).trans hh
  have ho := Train.output H (T j) hT.1 h₁ hT.2
  refine ⟨T j,z j,t,?_⟩
  dsimp only
  rw [Train.mps_eq,Train.mpo_eq,Train.mpo_bond]
  exact ⟨hP,budget_mono hB hrate,h₁,h₂,ho.2.1,hT.2.trans (by linarith),
    ho.2.2.1,ho.2.2.2.1,ho.2.2.2.2.trans (by linarith),ht'.2.trans
      (show ε/2 ≤ ε by linarith)⟩

theorem full_heat (d R : ℕ) (hr : 1 ≤ R) : HeatAtAll d R := by
  obtain ⟨M,hf,_,hs⟩ := Packing.settings d 0 hr true (le_refl (0:ℝ))
  exact run_heat_all hf (Serialize.heat_all hf hs)


end JointAreaLaws.Input
