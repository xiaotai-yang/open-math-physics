import JointAreaLaws.Rates.Certificate

/-! Concrete local tensor constructions for a grouped line. Any admissible sequence of decisions in the two column scans is allowed. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Channel Segment Field Boundary
namespace Plan

variable {a : Plan} {A I J : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype I] [LinearOrder I] [Fintype J] [DecidableEq J]
    {M : I → Row A (a.Inner A)} {p : Perm I} {P : I → a.Pair A}
    {b c D : ℝ} {z : ℂ} {soft : Bool}

def buffers (a : Plan) (H : Line I (a.Register A) (a.Register A) (a.Register A))
    (soft : Bool) (P : I → a.Pair A) (z : ℂ) := Layout.Gates H soft P (a.slice z)

omit [DecidableEq J] in
theorem certify (h : Grouped M p (a.link b)) (hz : a.Window b z)
    (hi : (Fintype.card I:ℝ) ≤ exp a.prec)
    (hp : Legal P) (hc : Limit h.line soft P c)
    (h0 : 0 ≤ c) (h1 : c ≤ a.base*b/5) (hj : a.Fits J)
    {D : I → a.Package A J} (hd : ∀ i,Safe a.levels (D i) a.bound ∧
      Realized a.levels (D i) (h.line.tag soft hp i) (a.slice z) a.target) :
    a.Certificate p (a.buffers h.line soft P z) D (h.line.energy soft hp) z := by
  have he := hz.start h1
  refine ⟨hi,hj,?_,fun i => (hd i).1,_,h.layout.circuit hp hc
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)) a.tick_pos hz.re hz.last le_rfl,
    fun i => (hd i).2⟩
  intro i
  have hb := h.layout.shifted_norm hc i
  rw [buffers,Layout.Gates,Step.euler,show (1:Op (a.Register A × a.Register A)) - (1 +
    (-(a.slice z)) • h.line.shifted soft P i) = -((-(a.slice z)) • h.line.shifted soft P i) by abel,
    norm_neg,norm_smul,norm_neg]
  exact (mul_le_mul_of_nonneg_left (hb.trans (by linarith [a.link_nn hz.nonnegative] :
    2*a.link b+2*c ≤ 4*(2*a.link b)+4*c)) (norm_nonneg _)).trans he

variable (f : Step.Side.Alpha A ↪ Fin a.dim)

def zeroFields (I : Type) (a : Plan) (A : Type) [DecidableEq A] : I → a.Pair A :=
  fun _ => Field.Pair.zero _ _

def weakData (f : Step.Side.Alpha A ↪ Fin a.dim)
    (M : I → Row A (a.Inner A)) (z : ℂ) (T : I → a.Basis) (i : I) :=
  ((a.schedule f).tag (M i).group false (Field.Pair.zero _ _) (a.slice z) (T i)).data a.levels

def gridData (f : Step.Side.Alpha A ↪ Fin a.dim) (M : I → Row A (a.Inner A)) (P : I → a.Pair A)
    (z : ℂ) (D : ℝ) (T : I → ℕ → a.Basis) (i : I) :=
  (a.schedule f).interpolate (M i).group (P i) a.dt D z a.degree (T i)

theorem weak (h : Grouped M p (a.link b)) (ha : Alphabet A a) (hz : a.Window b z)
    (hi : (Fintype.card I:ℝ) ≤ exp a.prec) (hZ : ‖z‖*b ≤ a.base)
    (T : I → a.Basis) (ht : ∀ i,(a.schedule f).Run (M i).group false
      (Field.Pair.zero _ _) (a.slice z) (T i)) :
    a.Certificate p (a.buffers h.line false (zeroFields I a A) z) (weakData f M z T)
      (h.line.energy false legal_zero) z := by
  apply certify h hz hi legal_zero h.layout.limit_weak le_rfl
    (by have := hz.nonnegative;positivity) a.direct_fit
  intro i
  exact ha.one (ha.direct f hZ) (h.cost i).cost Group.weak le_rfl (ht i)
    (h.line.tag_mat false legal_zero i)

theorem strong (h : Grouped M p (a.link b)) (ha : Alphabet A a) (hz : a.Window b z)
    (hi : (Fintype.card I:ℝ) ≤ exp a.prec) (hb : 1 ≤ b) (hw : a.Accept D z) (hD : D*b ≤ a.u)
    (hp : Legal P) (hs : Field.Bounded P (2*a.ball b+1))
    (T : I → ℕ → a.Basis) (ht : ∀ i,∀ j ≤ 2*a.degree,(a.schedule f).Run (M i).group true
      (P i) (time a.dt D a.degree j) (T i j)) :
    a.Certificate p (a.buffers h.line true P z) (gridData f M P z D T)
      (h.line.energy true hp) z := by
  have hc := h.layout.limit (soft := true) hp hs (ha.fields hz.nonnegative)
  apply certify h hz hi hp hc (a.fields_nn hz.nonnegative) (a.fields_le hb) a.grid_fit
  intro i
  exact ha.many (ha.sample f hb hw.1 hD) (h.cost i).cost (hc i) (a.sample_grid hw) (ht i)
    (h.line.tag_mat true hp i) (h.line.tag_pos hp i)

end Plan


end JointAreaLaws.Rates
