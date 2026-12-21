import ThermalSeparability.Repetition.Laboratories

/-! The repeated bound and analytic transfer together bound the
advantage of every single PPT test on an extension. -/
noncomputable section
namespace ThermalSeparability.Repetition
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Transfer
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {U V E F : Type}
  [Fintype U] [Fintype V] [Fintype E] [Fintype F]
  [DecidableEq U] [DecidableEq V] [DecidableEq E] [DecidableEq F]

def overhead (E F : Type) [Fintype E] [Fintype F] :=
  log ((Fintype.card E : ℝ) * Fintype.card F)

theorem mixed_memory [Nonempty E] [Nonempty F] :
    ∃ (α : State (Unit × E)) (β : State (Unit × F)),
    ∀ Z : Op (E × F), Z.trace.re =
      exp (overhead E F) * ((α.prod β).mean (together (1:Op (Unit × Unit)) Z)).re := by
  have h (X : Type) [DecidableEq X] [Fintype X] [Nonempty X] :
      ∃ ρ : State (Unit × X), (1 : Op (Unit × X)) = (Fintype.card X:ℂ) • ρ.mat := by
    obtain ⟨ρ,he,_⟩ := density_scale (PosSemidef.one (n := Unit × X) (R := ℂ)) one_ne_zero
    refine ⟨ρ,?_⟩
    rw [trace_one,Fintype.card_prod,Fintype.card_unit,one_mul, Complex.natCast_re] at he
    exact he.trans (by rw [← Complex.ofReal_natCast]; exact (Complex.coe_smul _ _).symm)
  obtain ⟨α,ha⟩ := h E
  obtain ⟨β,hb⟩ := h F
  refine ⟨α,β,fun Z => ?_⟩
  have hh : ((1: Op (Unit × E)) ⊗ₖ (1 : Op (Unit × F))) =
      (↑((Fintype.card E:ℝ)*Fintype.card F):ℂ) • (α.prod β).mat := by
    rw [ha,hb,smul_kronecker,kronecker_smul,smul_smul,State.prod_mat]
    push_cast
    rfl
  rw [one_kronecker_one] at hh
  rw [overhead,exp_log (by positivity),State.mean,←Complex.re_ofReal_mul,← smul_eq_mul,
    ←trace_smul,←Matrix.smul_mul,← hh, one_mul,together,trace_relabel,trace_kronecker]
  simp

theorem product_columns {P : Op (U × E)} {Q : Op (V × F)}
    (hP : matPtrace1 (Pᴴ*P) = 1) (hQ : matPtrace1 (Qᴴ*Q) = 1)
    [Nonempty E] [Nonempty F] {σ : State (U × V)} {M : Op (U × V)}
    {t z h : ℝ} (hm : Admissible M) (hh : productBound M h) (ht : 0 < t)
    (hg : Weak σ M t z) (n : ℕ) :
    (trace ((score σ (together P Q))^[n] 1)).re ≤ exp (overhead E F+n*rate h t z) := by
  obtain ⟨α,β,he⟩ := mixed_memory (E := E) (F := F)
  obtain ⟨A,B,fa,fb,da,db,τ,ω,L,hL,hs⟩ := simulate hP hQ σ n
    (Copies.idle (A := Unit) (B := Unit)) α β
  rw [zero_add] at hL
  rw [he,hs,exp_add]
  exact mul_le_mul_of_nonneg_left (pressure hm hh ht hg hL τ ω) (exp_pos _).le

theorem gap_faithful {ρ : State ((U × E) × (V × F))} (hρ : ρ.Faithful)
    {M : Op (U × V)} (hm : Admissible M) {h : ℝ} (hh : productBound M h)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    t * (((left (regroup ρ)).mean M).re - h) ≤ delta ρ + exp 1*t^2 + 2*t*√(160*t) := by
  letI : Nonempty (U × V) := nonempty_state (left (regroup ρ))
  letI : Nonempty E := (nonempty_state ρ).map (fun i => i.1.2)
  letI : Nonempty F := (nonempty_state ρ).map (fun i => i.2.2)
  obtain ⟨σ,z,hg⟩ := weak_test hm.1 hm.2.1 ht ht'
  have hp := local_pressure hρ hg.faithful (C := overhead E F) (a := rate h t z)
    (fun n _ hu => product_columns (joint_isometry (faithful_left hρ) hu)
      (joint_isometry (faithful_right hρ) hu) hm hh ht hg n)
  rw [hg.log,rate] at hp
  linarith

end ThermalSeparability.Repetition
