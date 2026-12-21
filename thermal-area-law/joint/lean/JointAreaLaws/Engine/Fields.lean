import JointAreaLaws.Engine.Row

/-! The normalizing shift, the two outer fields and the gate crossing between consecutive groups, for parameters inside the search ball. -/
noncomputable section
namespace JointAreaLaws.Engine
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Channel Segment
variable {I J A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    {G : Shadow.Gauge I} {D : Context J} {f : J → I} {a : I → Plan} {L : ℕ}
    {e : Code.Order A} {h : Scale G L a} {b : I → ℝ}
    {M : ∀ i,Row A ((a i).Inner A)} {P : ∀ i,(a i).Pair A} {z : I → ℂ}

structure Admissible (a : Plan) (b : ℝ) (M : Row A (a.Inner A)) (P : a.Pair A) : Prop where
  valid : M.Valid (a.link b)
  cold : b ≤ (a.u:ℝ)^2
  positive : 0 ≤ b
  herm : P.herm
  small : P.small (2*a.ball b+1)

theorem Admissible.control {a : Plan} {b : ℝ} {M : Row A (a.Inner A)} {P : a.Pair A}
    (g : Admissible a b M P) (ha : Plan.Alphabet A a) (soft : Bool) :
    Field.Group.Controlled soft P M.group.value (a.fields b) :=
  Field.Group.controlled soft g.valid.cost g.herm g.small g.valid.adjoint (ha.fields g.positive)

theorem room (a : Plan) {b : ℝ} (hb : b ≤ (a.u:ℝ)^2) :
    3*(2*a.link b)+2*(2*a.ball b+1) ≤ (a.base:ℝ)^3 := by
  have hw := a.base_min
  have hx : b ≤ (a.base:ℝ)^2 := hb.trans (pow_le_pow_left₀ (by positivity) a.u_base _)
  have he : (a.base:ℝ)^2 ≤ (a.base:ℝ)^3 := pow_le_pow_right₀ (by linarith) (by decide)
  rw [Plan.link,Plan.ball]
  nlinarith [mul_le_mul_of_nonneg_left hx a.base_pos.le]

theorem Presented.prices (g : Presented h e M)
    (hp : Fields (h.cell e) (h.cell e) P) (hu : ∀ i,Admissible (a i) (b i) (M i) (P i))
    (soft : Bool) : Acc G (fun i => (P i).price soft (M i).group.value) :=
  g.cluster.price hp soft (fun i => (hu i).valid.cost) (fun i => (hu i).herm)
    (fun i => (hu i).valid.adjoint) (fun i => (hu i).small)
    (Moderate.exp (fun i => (room _ (hu i).cold).trans_eq (Nat.cast_pow ..).symm)
      (h.base.pow 3).small)

def buffered {a : Plan} (M N : Row A (a.Inner A)) (P Q : a.Pair A) (soft : Bool) (z : ℂ) :=
  1 + (-(a.slice z)) • (M.inter + Search.combine P.R (Q.first soft N.group.value))

theorem Presented.gate {N : ∀ i,Row A ((a i).Inner A)} {Q : ∀ i,(a i).Pair A}
    (g : Presented h e M) (r : Presented h e N)
    (hp : Fields (h.cell e) (h.cell e) P) (hq : Fields (h.cell e) (h.cell e) Q)
    (hu : ∀ i,Admissible (a i) (b i) (N i) (Q i))
    (soft : Bool) (hz : Near G z) :
    let Z := (h.cell e).prod (h.cell e)
    Grid Z Z fun i => buffered (M i) (N i) (P i) (Q i) soft (z i) :=
  (Grid.one _).add
    ((g.inter.add (hp.last.combine (hq.left (r.prices hq hu soft)))).smul (h.slice hz).neg)

theorem gate_bound {a : Plan} {b : ℝ} {M N : Row A (a.Inner A)} {P Q : a.Pair A}
    (h : Admissible a b M P) (g : Admissible a b N Q)
    (ha : Plan.Alphabet A a) {soft : Bool}
    {z : ℂ} (hz : a.Window b z) (hs : (1 ≤ b) ∨ (soft = false ∧ P = Field.Pair.zero _ _ ∧
      Q = Field.Pair.zero _ _)) :
    ‖buffered M N P Q soft z‖ ≤ exp a.localStep := by
  have hn := h.valid.edgeOK.2
  have hf : ‖M.inter+Search.combine P.R (Q.first soft N.group.value)‖ ≤
      4*(2*a.link b)+4*(a.base*b/5) := by
    apply (norm_add_le _ _).trans
    apply (add_le_add hn (Search.norm_combine _ _)).trans
    rcases hs with hb|⟨rfl,rfl,rfl⟩
    · linarith [(h.control ha soft).2,(g.control ha soft).1,a.fields_le hb,a.link_nn h.positive,
        mul_nonneg a.base_pos.le h.positive]
    simp only [Field.Pair.first,Field.Pair.price,Bool.false_eq_true,if_false,Complex.ofReal_zero,
      zero_smul,sub_zero,Field.Pair.zero,norm_zero]
    linarith [a.link_nn h.positive,mul_nonneg a.base_pos.le h.positive]
  unfold buffered
  apply (norm_add_le _ _).trans
  rw [norm_one,norm_smul,norm_neg,add_comm]
  exact (add_le_add_left ((mul_le_mul_of_nonneg_left hf (norm_nonneg _)).trans
    (hz.start le_rfl)) _).trans (add_one_le_exp _)


end JointAreaLaws.Engine
