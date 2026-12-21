import JointAreaLaws.Shadow.Interpolate
import JointAreaLaws.Rates.Optimize

/-! Uniform computation of the integer schedule. The local work parameter may be as small as two to the spatial width. -/
noncomputable section
namespace JointAreaLaws.Engine
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {G : Shadow.Gauge I} {D : Context J} {f : J → I}
    {n m : I → ℕ} {a : I → Plan} {L : ℕ}

structure Known (G : Shadow.Gauge I) (m : I → ℕ) : Prop where
  known : Calc G.C m
  small : Small G.w m

namespace Known
theorem size (h : Known G n) : Small G.C.r n := G.base h.small
theorem lift (h : Known G n) (he : Extension G.C D f) :
    Known (G.lift he) fun j => n (f j) := ⟨he.lift h.known,h.small.reindex f⟩
theorem const (G : Shadow.Gauge I) (n : ℕ) : Known G (fun _ => n) :=
  ⟨Calc.const _ _,Small.const _ _⟩
theorem add (h : Known G n) (g : Known G m) : Known G (fun i => n i+m i) :=
  ⟨h.known.add g.known,h.small.add g.small⟩
theorem mul (h : Known G n) (g : Known G m) : Known G (fun i => n i*m i) :=
  ⟨h.known.mul g.known,h.small.mul g.small⟩
theorem pow (h : Known G n) (k : ℕ) : Known G (fun i => n i^k) :=
  ⟨h.known.pow_const k,h.small.pow k⟩
theorem scale (h : Known G n) (k : ℕ) : Known G (fun i => k*n i) := (const _ k).mul h
theorem congr (h : Known G n) (he : ∀ i,n i = m i) : Known G m := by rwa [← funext he]
theorem real (h : Known G n) : Acc G (fun i => n i) := Acc.nat h.known h.small
theorem tiny (h : Known G n) : Acc G (fun i => Rates.tiny (n i)) := Acc.tiny h.known h.size
theorem huge (h : Known G n) : Moderate G.w fun i => (Rates.tiny (n i))⁻¹ :=
  (Moderate.power h.small).mono fun _ => by simp [Rates.tiny]
def indices (h : Known G n) := Shape.interval (G := G) h.known h.small
end Known

structure Scale (G : Shadow.Gauge I) (L : ℕ) (a : I → Plan) : Prop where
  fixed : ∀ i,(a i).L = L
  input : Calc G.C fun i => (a i).p
  width : Calc G.C fun i => (a i).u
  space : Small G.w fun i => 2^(a i).u

namespace Scale
variable (h : Scale G L a)

theorem lift (h : Scale G L a) (he : Extension G.C D f) :
    Scale (G.lift he) L (fun j => a (f j)) :=
  ⟨fun _ => h.fixed _,he.lift h.input,he.lift h.width,h.space.reindex f⟩

include h
theorem u : Known G (fun i => (a i).u) :=
  ⟨h.width,h.space.mono fun _ => Nat.lt_two_pow_self.le⟩
theorem p : Known G (fun i => (a i).p) :=
  ⟨h.input,(h.u.small.pow 2).mono fun _ => (a _).accuracy⟩
theorem large : Known G (fun i => (a i).L) :=
  (Known.const G L).congr fun _ => (h.fixed _).symm
theorem base : Known G (fun i => (a i).base) := h.large.mul h.u
theorem prec : Known G (fun i => (a i).prec) := h.large.mul (h.u.add h.p)
theorem length : Known G (fun i => (a i).length) := (h.large.pow 10).mul h.u
theorem area : Known G (fun i => (a i).area) := h.length.mul h.u
theorem levels : Known G (fun i => (a i).levels) := h.area.scale 2
theorem degree : Known G (fun i => (a i).degree) := (h.large.pow 6).mul (h.u.pow 2)
theorem size : Known G (fun i => (a i).size) := (h.large.pow 14).mul (h.u.pow 4)
theorem k : Known G (fun i => (a i).k) := (h.u.scale 2).scale 8
theorem pen : Known G (fun i => (a i).pen) := h.prec.scale 10
theorem scans : Known G (fun i => (a i).scans) := (h.base.pow 3).scale 100

theorem exponential (b l : ℕ) : Known G (fun i => b^(l*(a i).u)) := by
  refine ⟨(Calc.const G.C b).pow (h.u.scale l).known (h.u.scale l).size,?_⟩
  apply (h.space.pow (b*l)).mono
  intro i
  rw [← pow_mul,mul_comm (a i).u, mul_assoc,pow_mul 2 b]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem dim : Known G (fun i => (a i).dim) :=
  (h.exponential 2 (24*L^10)).congr fun i => by rw [Plan.dim,Plan.length,h.fixed,mul_assoc]

theorem steps : Known G (fun i => (a i).steps) :=
  (h.exponential 2 (4*L)).congr fun i => by rw [Plan.steps,Plan.base,h.fixed,mul_assoc]

theorem dt : Acc G (fun i => (a i).dt) := h.levels.tiny.congr fun i => by
  rw [Plan.dt,Plan.ticks,Kernel.ticks_eq,Nat.cast_pow,Nat.cast_ofNat,tiny]

theorem mesh : Acc G (fun i => (a i).mesh) := h.base.tiny
theorem gate : Acc G (fun i => (a i).gate) := h.base.real.mul h.area.tiny
theorem weight : Acc G (fun i => (a i).weight) := h.pen.tiny

theorem slice {z : I → ℂ} (hz : Near G z) : Near G (fun i => (a i).slice (z i)) :=
  (Near.ofReal h.dt).mul hz

theorem duration : Moderate G.w (fun i => exp ((a i).ticks*(a i).duration)) :=
  Moderate.exp (fun i => by linarith [(a i).duration_small,Nat.cast_nonneg (α := ℝ) (a i).area])
    h.area.small
theorem bulk : Moderate G.w (fun i => exp (a i).bulk) := by
  apply h.duration.mono
  intro i
  rw [exp_le_exp]
  have ht : 1 ≤ ((a i).ticks:ℝ) := by exact_mod_cast (a i).tick_pos
  exact le_trans (show (a i).bulk ≤ (a i).duration from
    le_add_of_nonneg_left (add_nonneg (a i).end_pos (a i).end_pos))
    (le_mul_of_one_le_left (a i).duration_pos ht)

theorem connectors : Moderate G.w (fun i =>
    exp ((Kernel.ticks (a i).levels:ℝ)*((a i).endCost+(a i).endCost+(a i).localStep))) := by
  apply Moderate.exp _ (h.area.add (h.base.pow 3)).small
  intro i
  rw [Nat.cast_add,Nat.cast_pow,mul_add]
  have hl : (Kernel.ticks (a i).levels:ℝ)*((a i).endCost+(a i).endCost) ≤ (a i).area := by
    have ht := (a i).duration_small
    rw [Plan.duration,Plan.ticks,mul_add] at ht
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Kernel.ticks (a i).levels)) (a i).bulk_pos.le,
      Nat.cast_nonneg (α := ℝ) (a i).area]
  exact add_le_add hl (a i).local_sum.le

end Scale


end JointAreaLaws.Engine
