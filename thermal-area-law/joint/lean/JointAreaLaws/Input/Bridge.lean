import JointAreaLaws.Input.Cost
import JointAreaLaws.Train.Gibbs

/-! Instantiating the indexed family on every legal external input. One machine must handle all allowed probe supports and all orders of the list of terms. -/
noncomputable section
namespace JointAreaLaws.Input
open Bits Code Finset Gibbs Matrix Real Box.Local
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open CkgGap
variable {d R k : ℕ} {Λ : Box 1 d} {b s ε : ℝ} (M : Mode)
    {H : Λ.Local R b} {w v v' : Word} {V W : Op Λ.Config}

theorem observable {p : ℕ} (h : ProbeInput k p V v) :
    ∃ O : Observable Λ k,O.V = V ∧ Λ.localBits p O.support O.V = v := by
  obtain ⟨hv,Z,hk,hV,rfl⟩ := h
  exact ⟨⟨V,hv,Z,hk,hV⟩,rfl,rfl⟩

def dummy (Λ : Box 1 d) : Observable Λ 0 :=
  ⟨1,norm_one.le,∅,by simp,Box.Supported.one _⟩

def fromList (hb : 0 < b) (hε : Tolerance Λ.length ε) (hs : M.accepts s)
    (U V : Observable Λ k) (H : Λ.Local R b) (h₀ : H.term ∅ = 0) (l : List Λ.Region)
    (hl : l.Nodup) (hp : ∀ Z,Z ∈ l ↔ H.term Z ≠ 0) : Job M d R k :=
  let h : Requested M.a Λ.length b (b*s) ε (precision M.a Λ.length b (b*s) ε) (accuracy ε) :=
    ⟨hb,hε,rfl,rfl⟩
  ⟨⟨⟨Λ,b,hb,H,h₀,l,hl,hp,_,_,h.accuracy_le,h.length_le,h.b_le⟩,s,h.time_le,U,V⟩,ε,h,hs⟩

def Heat (d R : ℕ) :=
  ∃ (T : ∀ j : Job M d R 0,Train j.Λ) (z : Job M d R 0 → ℚ),
    let C := heatTape (id : Job M d R 0 → _)
    Pass C.r C.n C.data (fun j => (T j).bits ++ rat (z j)) ∧
    Small C.r (fun j => (T j).bond) ∧
    ∀ j, matHsNorm ((T j).amplitude - j.H.root) ≤ j.ε/64 ∧
      |(z j:ℝ)-log j.H.E.Z| ≤ j.ε

def Probes (d R k : ℕ) :=
  ∃ (X Y : ∀ j : Job M d R k,Train j.Λ) (f g : Job M d R k → Gaussian),
    let C := raw (id : Job M d R k → _)
    Pass C.r C.n C.data (fun j => (X j).bits ++ (Y j).bits ++ gaussian (f j) ++ gaussian (g j)) ∧
    Small C.r (fun j => (X j).bond) ∧ Small C.r (fun j => (Y j).bond) ∧
    ∀ j, matHsNorm ((X j).amplitude - j.H.staticWord j.left.V) ≤ j.ε ∧
      matHsNorm ((Y j).amplitude - j.H.probeWord j.s j.right.V) ≤ j.ε ∧
      ‖value (f j) - j.H.otoc j.s j.left.V j.right.V‖ ≤ j.ε ∧
      ‖value (g j) - j.H.twoPoint j.s j.left.V j.right.V‖ ≤ j.ε

theorem toGibbs (h : ∀ d R : ℕ,1 ≤ R → ∃ M : Mode,M.fast = true ∧ Heat M d R) :
    GibbsSimulation := by
  intro d R hr
  obtain ⟨m,hm,T,z,hp,hs,hg⟩ := h d R hr
  obtain ⟨P,K,hK,hh⟩ := compile_heat (id : Job m d R 0 → _) hp (hs.add (hs.pow 2))
  refine ⟨P,m.a,K,hK,?_⟩
  intro b hb Λ H ε hε w hw
  rw [← mul_zero b] at hw
  obtain ⟨h₀,l,hl,ht,rfl⟩ := hw
  let j := fromList m hb hε (s := 0) (fun _ => by rw [abs_zero];exact m.hc)
    (dummy Λ) (dummy Λ) H h₀ l hl ht
  obtain ⟨t,hP,hB,hL⟩ := hh j
  have hrate : j.scale = fastScale b (accuracyScale Λ.length ε) := by
    simp only [Job.scale,Mode.rate,hm,if_true];rfl
  simp only [id_eq,hrate,Source.wire] at hP hB hL
  have he := hg j
  have hn := Trains.normalize H (T := T j) (ε := ε) he.1 hε.2.1
  have hb₀ : 0 < (T j).bond := Nat.succ_pos _
  have h₁ := (log_le_log (Nat.cast_pos.mpr hb₀) (Nat.cast_le.mpr (Nat.le_add_right _ _))).trans hL
  have h₂ := (log_le_log (Nat.cast_pos.mpr (pow_pos hb₀ 2))
    (Nat.cast_le.mpr (Nat.le_add_left _ _))).trans hL
  have ho := Train.output H (T j) hn.1 h₁ hn.2
  exact ⟨T j,z j,t,hP,hB,h₁,h₂,ho.2.1,hn.2,ho.2.2.1,ho.2.2.2.1,ho.2.2.2.2,he.2⟩

theorem toRun (h : Probes M d R k) :
    CorrelatorRun d R k M.accepts M.rate := by
  obtain ⟨X,Y,f,g,hp,hx,hy,he⟩ := h
  obtain ⟨P,K,hK,hh⟩ := compile_run (id : Job M d R k → _) hp (hx.add hy)
  refine ⟨P,M.a,K,hK,?_⟩
  intro b hb Λ H ε s hε hs p V W w v v' hw hv hw'
  obtain ⟨U,rfl,rfl⟩ := observable hv
  obtain ⟨V,rfl,rfl⟩ := observable hw'
  obtain ⟨h₀,l,hl,ht,rfl⟩ := hw
  let j := fromList M hb hε hs U V H h₀ l hl ht
  obtain ⟨t,hP,hB,hL⟩ := hh j
  simp only [id_eq,Experiment.wire,Source.wire] at hP
  have hb₀ : 0 < (X j).bond := Nat.succ_pos _
  have hb₁ : 0 < (Y j).bond := Nat.succ_pos _
  have h₁ := (log_le_log (Nat.cast_pos.mpr hb₀) (Nat.cast_le.mpr (Nat.le_add_right _ _))).trans hL
  have h₂ := (log_le_log (Nat.cast_pos.mpr hb₁) (Nat.cast_le.mpr (Nat.le_add_left _ _))).trans hL
  exact ⟨X j,Y j,f j,g j,t,hP,hB,h₁,h₂,he j⟩

theorem toCorrelators (h : ∀ d R k : ℕ,1 ≤ R → ∀ f : Bool,∀ c : ℝ,0 ≤ c →
    ∃ M : Mode, M.fast = f ∧ M.c = c ∧ Probes M d R k) : CorrelatorSimulation := by
  intro d R k hr
  constructor
  · intro c hc
    obtain ⟨m,hm,hc',hg⟩ := h d R k hr true c hc.le
    have he := toRun m hg
    unfold Mode.accepts Mode.rate at he
    simpa only [hm,true_implies,hc',if_true] using he
  obtain ⟨m,hm,_,hg⟩ := h d R k hr false 0 le_rfl
  have he := toRun m hg
  unfold Mode.accepts Mode.rate at he
  simpa only [hm,Bool.false_eq_true,false_implies,if_false,whole] using he


end JointAreaLaws.Input
