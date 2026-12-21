import JointAreaLaws.Input.AllHeat

/-! The two correlator regimes for the full range of accuracies. In the arbitrary-time regime the existing square root already covers the constant overhead. -/
noncomputable section
namespace JointAreaLaws.Input
open Bits Code Finset Gibbs Matrix Real Box.Local
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open CkgGap
variable {d R k : ℕ} {M : Mode}

def ProbesAtAll (d R k : ℕ) (allowed : ℝ → Prop) (rate : ℝ → ℝ → ℝ → ℝ) :=
  ∃ (P : Machine) (a : ℕ) (K : ℝ),0 < K ∧
    ∀ b : ℝ,0 < b → ∀ (Λ : Box 1 d) (H : Λ.Local R b) (ε s : ℝ),
      0 < ε → ε < 1 → allowed s →
      let p := precision a Λ.length b (b*s) ε
      ∀ (V W : Op Λ.Config) (w v₁ v₂ : Word), H.Input p (accuracy ε) w →
      ProbeInput k p V v₁ → ProbeInput k p W v₂ →
      ∃ (X Y : Train Λ) (u v : Gaussian) (n : ℕ),
        let l := K * rate b s (accuracyScale Λ.length ε)
        P.Runs (w ++ fixed p (b*s) ++ v₁ ++ v₂)
          (X.bits ++ Y.bits ++ gaussian u ++ gaussian v) n ∧
        BitBudget Λ.length n l ∧ log X.bond ≤ l ∧ log Y.bond ≤ l ∧
        matHsNorm (X.amplitude - H.staticWord V) ≤ ε ∧
        matHsNorm (Y.amplitude - H.probeWord s W) ≤ ε ∧
        ‖value u - H.otoc s V W‖ ≤ ε ∧ ‖value v - H.twoPoint s V W‖ ≤ ε

def Mode.allRate (M : Mode) (b s x : ℝ) :=
  if M.fast then 1+fastScale b x else timeScale b s+x

theorem all_rate (M : Mode) {b ε : ℝ} (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n)
    (he : 0 < ε) (hu : ε < 1) (s : ℝ) :
    M.rate b s (accuracyScale n (ε/2)) ≤ 2*M.allRate b s (accuracyScale n ε) := by
  cases hf : M.fast
  · have ht : (1:ℝ) ≤ timeScale b s := by
      unfold timeScale;exact le_add_of_le_of_nonneg (one_le_sqrt.mpr (by linarith)) (by positivity)
    unfold Mode.rate Mode.allRate
    simp only [hf,Bool.false_eq_true,if_false,whole]
    linarith [(full_scale hn he hu).1,(full_scale hn he hu).2]
  simpa only [Mode.rate,Mode.allRate,hf,if_true] using all_fast hb hn he hu

theorem run_probes_all (h : Probes M d R k) :
    ProbesAtAll d R k M.accepts M.allRate := by
  obtain ⟨X,Y,f,g,hp,hx,hy,he⟩ := h
  obtain ⟨P,K,hK,hh⟩ := compile_run_full (id : Job M d R k → _) hp (hx.add hy)
  refine ⟨P,M.a+1,2*K,by positivity,?_⟩
  intro b hb Λ H ε s hε hu hs p V W w v v' hw hv hw'
  have hn : 1 ≤ Λ.length := Nat.succ_pos _
  have ht := half_tolerance hn hε hu
  have hprec : precision M.a Λ.length b (b*s) (ε/2) = p := full_bits M.a hn hb _ hε hu
  rw [← hprec,← full_accuracy hε hu] at hw
  rw [← hprec] at hv hw'
  obtain ⟨U,rfl,rfl⟩ := observable hv
  obtain ⟨V,rfl,rfl⟩ := observable hw'
  obtain ⟨h₀,l,hl,ht',rfl⟩ := hw
  let j := fromList M hb ht hs U V H h₀ l hl ht'
  obtain ⟨n,hP,hB,hL⟩ := hh j
  simp only [id_eq,Experiment.wire,Source.wire] at hP
  have hrate : K*j.scale ≤ 2*K*M.allRate b s (accuracyScale Λ.length ε) :=
    (mul_le_mul_of_nonneg_left (all_rate M hb hn hε hu s) hK.le).trans_eq (by ring)
  have hb₀ : 0 < (X j).bond := Nat.succ_pos _
  have hb₁ : 0 < (Y j).bond := Nat.succ_pos _
  have h₁ := (log_le_log (Nat.cast_pos.mpr hb₀) (Nat.cast_le.mpr (Nat.le_add_right _ _))).trans hL
  have h₂ := (log_le_log (Nat.cast_pos.mpr hb₁) (Nat.cast_le.mpr (Nat.le_add_left _ _))).trans hL
  have hd : j.ε ≤ ε := show ε/2 ≤ ε by linarith
  obtain ⟨h₃,h₄,h₅,h₆⟩ := he j
  refine ⟨X j,Y j,f j,g j,n,?_,budget_mono hB hrate,h₁.trans hrate,h₂.trans hrate,
    h₃.trans hd,h₄.trans hd,h₅.trans hd,h₆.trans hd⟩
  rw [← hprec];exact hP

theorem full_correlators (d R k : ℕ) (hr : 1 ≤ R) :
    (∀ c : ℝ,0 < c → ProbesAtAll d R k (fun s => |s| ≤ c)
      (fun b _ x => 1+fastScale b x)) ∧
    ProbesAtAll d R k (fun _ => True) (fun b s x => timeScale b s+x) := by
  constructor
  · intro c hc
    obtain ⟨m,hf,he,hs⟩ := Packing.settings d k hr true hc.le
    have hh := run_probes_all (Serialize.probes_all hs)
    unfold Mode.accepts Mode.allRate at hh
    simpa only [hf,true_implies,he,if_true] using hh
  obtain ⟨m,hf,_,hs⟩ := Packing.settings d k hr false (le_refl (0:ℝ))
  have hh := run_probes_all (Serialize.probes_all hs)
  unfold Mode.accepts Mode.allRate at hh
  simpa only [hf,Bool.false_eq_true,false_implies,if_false] using hh


end JointAreaLaws.Input
