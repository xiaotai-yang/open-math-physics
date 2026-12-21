import JointAreaLaws.Normalize.Product

/-! Removing the auxiliary identity and distributing the one common scale across the groups. The bounds here are on amplitudes before the final normalization of the heat output. -/
noncomputable section
namespace JointAreaLaws.Normalize
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine Wiring CkgGap
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}
variable {X K : I → Type} {B : Type} [Format B] [∀ i,Fintype (K i)]
    [∀ i,DecidableEq (K i)] {U : Device C T f X B} {soft : Bool}
    {V : Shadow.Shape (Engine.zero U.setup.known) K} {seed : ∀ i,K i}

open Output
def output (j : Job M d R t) (hr : 0 < R) (q : ℚ) (P : Op (System j)) :=
  (q:ℂ)^rows j • Remove.average (Packing.layout j.Λ (geometry j hr)) P

variable (j : Job M d R t)

theorem root_eq : cp j.H.E.gibbs (1/2) = j.H.root := by
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,cp_real _ _ (by norm_num)]
  unfold Box.Local.root
  exact congrArg j.H.σ.eval (funext fun p => (sqrt_eq_rpow p).symm)

theorem rescale {q : ℚ} (hq : Close j q) (A N : Op j.Λ.Config)
    (ha : matHsNorm A ≤ 1) (h : matHsNorm (normed j.energy N-A) ≤ 3*j.slack) :
    matHsNorm ((q:ℂ)^rows j • N-A) ≤ 15*j.slack := by
  let y := (q:ℝ)^rows j/Rates.scalar j.energy
  let W := normed j.energy N
  have h₁ : matHsNorm W ≤ 2 := by
    have he := hs_triangle (W-A) A
    rw [sub_add_cancel] at he
    change matHsNorm (W-A) ≤ _ at h
    linarith [j.slack_small]
  have h₂ : (q:ℂ)^rows j • N - A = ((y-1:ℝ):ℂ) • W + (W-A) := by
    have he : (y:ℂ) • W = (q:ℂ)^rows j • N := by
      unfold W normed y
      rw [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ratCast,smul_smul,
        div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (scalar_pos j.energy).ne')]
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,he,one_smul];abel
  rw [h₂]
  apply (hs_triangle _ _).trans
  rw [hs_smul,Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul (show |y-1| ≤ _ from hq) h₁ (matHsNorm_nonneg _)
    (by linarith [j.slack_pos])) h).trans_eq (by ring)

theorem physical (hm : Packing.Suitable M d R t) (P : Op (System j)) {q : ℚ} (hq : Close j q)
    {F : Energy (System j)} (hf : F.mat = onFactor (Packing.layout j.Λ (geometry j hm.radius))
      j.energy.mat)
    {A W : Op j.Λ.Config}
    (ha : matHsNorm A ≤ 1) (hw : matHsNorm (A-W) ≤ 7*j.slack)
    (hp : matHsNorm (normed F P - Remove.lift (Packing.layout j.Λ (geometry j hm.radius)) A)
      ≤ 3*j.plan.error) :
    matHsNorm (output j hm.radius q P - W) ≤ j.ε/64 := by
  have hr := (Remove.transfer hf P A).trans
    (hp.trans (mul_le_mul_of_nonneg_left (error_small j hm.enough) (by norm_num)))
  have he := rescale j hq A _ ha hr
  rw [← sub_add_sub_cancel (output j hm.radius q P) A W]
  apply (hs_triangle _ _).trans
  exact (add_le_add he hw).trans (by unfold Job.slack;linarith [j.ask.eps])

theorem half_output (h : U.Ready soft V seed) {q : I → ℚ}
    (hq : ∀ i,Close (f i) (q i)) :
    ∃ W : U.pool.Arrays K, Line.Give U.pool V W ∧ ∀ i,
      matHsNorm (output (f i) U.ok.radius (q i) (Line.material U.pool U.input W i)
        - (f i).H.root) ≤ (f i).ε/64 := by
  obtain ⟨W,hw,he⟩ := h.line.half
  refine ⟨W,hw,fun i => ?_⟩
  have hm := (f i).compared U.ok.enough
  apply physical _ U.ok _ (hq i) (h.base i) (half_bound _)
  · rw [← root_eq];exact ((Perturb.root _ _).trans hm.heat).trans (by linarith [(f i).slack_pos])
  have hi := he i
  rw [Remove.half (h.base i)] at hi
  exact hi.trans (by change (f i).plan.error ≤ _;linarith [(f i).plan.error_pos])

theorem probe_output (h : U.Ready soft V seed) {q : I → ℚ}
    (hq : ∀ i,Close (f i) (q i)) {s r : I → ℝ}
    (ht : Can U.pool soft V (fun i => Perturb.step (r i)))
    (hh : ∀ i,Perturb.Small (f i).H.E (f i).energy (s i) (r i) (f i).slack)
    (O : ∀ i,Observable (f i).Λ t)
    (ho : ∀ i,Perturb.Change (O i).V (fixedProbe t (f i).p (O i).support (O i).V) (f i).slack) :
    ∃ W : U.pool.Arrays K, Line.Give U.pool V W ∧ ∀ i,
      let N : Op (System (f i)) := Line.material U.pool U.input W i
      matHsNorm (output (f i) U.ok.radius (q i) (N * U.obs O i * Nᴴ) -
        (f i).H.probeWord (s i) (O i).V) ≤ (f i).ε/64 := by
  obtain ⟨W,hw,he⟩ := h.line.probe ht (fun _ => Perturb.step_re _)
  refine ⟨W,hw,fun i => ?_⟩
  have hv := ho i
  have hu : ‖U.obs O i‖ ≤ 1 := (embed_norm _ _).trans hv.new
  apply physical _ U.ok _ (hq i) (h.base i) (word_bound _ (Perturb.step_re (r i)) hv.new)
  · rw [← Perturb.word];exact (hh i).word hv.old hv.distance
  have hi := he i (U.obs O i) hu
  unfold Wiring.Device.obs at hi
  erw [Remove.inserted (h.base i) (Perturb.step_re (r i))
    (fixedProbe t (f i).p (O i).support (O i).V)] at hi
  exact hi


end JointAreaLaws.Normalize
