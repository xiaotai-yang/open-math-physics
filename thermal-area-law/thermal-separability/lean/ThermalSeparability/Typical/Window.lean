import ThermalSeparability.Typical.Spectral

/-! A spectral window and a bound on the mass of every low-rank
projection, without any commutation requirement on the tested projection. -/
noncomputable section
namespace ThermalSeparability.Typical
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] {X Y : Op A} {ρ : State A}

variable {a b δ k : ℝ}

theorem eval_product (ρ : State A) (f g : ℝ → ℝ) :
    ρ.eval f * ρ.eval g = ρ.eval (fun x => f x * g x) := by
  rw [spectral_eval,spectral_eval,spectral_eval,hermFn_mul]

theorem eval_le (ρ : State A) {f g : ℝ → ℝ} (h : ∀ i, f (ρ.p i) ≤ g (ρ.p i)) :
    ρ.eval f ≤ ρ.eval g := by
  rw [Matrix.le_iff,State.eval,State.eval,←Matrix.sub_mul,←Matrix.mul_sub,diagonal_sub]
  apply PosSemidef.mul_mul_conjTranspose_same
  exact PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr
    ⟨by simpa using h i,by simp⟩

theorem eval_const (ρ : State A) (t : ℝ) : ρ.eval (fun _ => t) = (t:ℂ) • 1 := by
  rw [spectral_eval,hermFn_const]

theorem eval_scale (ρ : State A) (t : ℝ) :
    ρ.eval (fun x => t*x) = (t:ℂ) • ρ.mat := by
  rw [show ρ.mat = ρ.eval id from rfl]
  exact (eval_product ρ (fun _ => t) id).symm.trans
    (by rw [eval_const,Matrix.smul_mul,one_mul])

def band (a b x : ℝ) := if exp (-b) ≤ x ∧ x ≤ exp (-a) then (1:ℝ) else 0

def miss (ρ : State A) (a b : ℝ) :=
  ∑ i, ρ.p i * (1 - band a b (ρ.p i))

structure Window (ρ : State A) (a b δ : ℝ) (E : Op A) : Prop where
  proj : Projection E
  rank : E.trace.re ≤ exp b
  covered : E ≤ (exp b : ℂ) • ρ.mat
  upper : E * ρ.mat * E ≤ (exp (-a) : ℂ) • (1 : Op A)
  commute : E * ρ.mat = ρ.mat * E
  small : (ρ.mean (1-E)).re ≤ δ

theorem window (ρ : State A) (a b : ℝ) : Window ρ a b (miss ρ a b) (ρ.eval (band a b)) := by
  let f := band a b
  have hf : ∀ x, f x * f x = f x := by intro x;unfold f band;split <;>simp
  have hp : Projection (ρ.eval f) := by
    refine ⟨by rw [spectral_eval];exact hermFn_isHermitian _ _,?_⟩
    rw [eval_product,show (fun x => f x*f x) = f from funext hf]
  have h₁ : ρ.eval f ≤ (exp b : ℂ) • ρ.mat := by
    rw [←eval_scale]
    apply eval_le
    intro i
    unfold f band
    split
    · rename_i hi
      simpa only [←exp_add,add_neg_cancel,exp_zero] using
        mul_le_mul_of_nonneg_left hi.1 (exp_pos b).le
    · exact mul_nonneg (exp_pos b).le (ρ.pos i)
  have hr := trace_mono_re h₁
  rw [trace_smul,State.trace_mat,smul_eq_mul,mul_one,Complex.ofReal_re] at hr
  refine ⟨hp,hr,h₁,?_,?_,?_⟩
  · rw [State.mat,eval_product,eval_product,←eval_const]
    apply eval_le
    intro i
    unfold band
    split
    · rename_i h
      simpa using h.2
    · simp only [mul_zero,zero_mul];exact (exp_pos _).le
  · rw [State.mat,eval_product,eval_product]
    congr 1
    exact funext fun x => mul_comm _ _
  · rw [State.mean_diff,State.mean_one,Complex.sub_re,Complex.one_re,State.mean,State.mat,
      eval_product,State.trace_eval,Complex.ofReal_re,miss]
    simp only [id, mul_sub,mul_one,sum_sub_distrib,ρ.sum,le_refl]

theorem Window.congr {σ : State A} (h : Window ρ a b δ X)
    (e : ρ.mat = σ.mat) : Window σ a b δ X :=
  ⟨h.proj,h.rank,e ▸ h.covered,by rw [←e]; exact h.upper,by rw [←e];exact h.commute,
    by rw [State.mean,←e];exact h.small⟩

theorem Window.mono (h : Window ρ a b δ X) {d : ℝ} (e : δ ≤ d) : Window ρ a b d X :=
  ⟨h.proj,h.rank,h.covered,h.upper,h.commute,h.small.trans e⟩

theorem Window.low_mass (h : Window ρ a b δ X) (hy : Projection Y)
    (hk : Y.trace.re ≤ exp k) : (ρ.mean Y).re ≤ δ + exp (k-a) := by
  have hv := trace_mono_re (sandwich_mono h.upper Y)
  rw [hy.herm.eq,Matrix.mul_smul,mul_one,Matrix.smul_mul,hy.sq,trace_smul,
    smul_eq_mul,Complex.re_ofReal_mul,trace_mul_cycle,hy.sq,trace_mul_comm Y] at hv
  have g := h.proj.compl
  have hx : (1-X)*ρ.mat = ρ.mat*(1-X) := by rw [Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one,h.commute]
  have he : X*ρ.mat*X = ρ.mat*X := by rw [h.commute,Matrix.mul_assoc,h.proj.sq]
  have e := mean_mono_re ρ (sandwich_mono hy.le_one (1-X))
  rw [g.herm.eq,mul_one,g.sq] at e
  have lim := e.trans h.small
  rw [State.mean,← Matrix.mul_assoc,← Matrix.mul_assoc,←hx,trace_mul_comm,←Matrix.mul_assoc,
    ←Matrix.mul_assoc (1-X) (1-X),g.sq] at lim
  rw [he] at hv
  have j : ρ.mean Y = trace ((1-X) * ρ.mat * Y) + trace (ρ.mat*X*Y) := by
    rw [hx,Matrix.mul_sub,mul_one, Matrix.sub_mul,trace_sub,sub_add_cancel];rfl
  rw [j,Complex.add_re,sub_eq_add_neg k,exp_add,mul_comm]
  exact add_le_add lim (hv.trans (mul_le_mul_of_nonneg_left hk (exp_pos _).le))

end ThermalSeparability.Typical
