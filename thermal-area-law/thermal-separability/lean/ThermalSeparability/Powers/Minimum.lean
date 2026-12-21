import ThermalSeparability.Powers.Compact

/-! Attainment on a closed time interval. The residual matrix has an
explicit norm bound on every relevant sublevel. It is harmless to
parametrize by semidefinite factors, since every feasible product is
invertible. -/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Op A}

variable {S : Plan A} {a b K : ℝ} {M : ℝ → Op A}

structure Band (S : Plan A) (M : ℝ → Op A) (a b : ℝ) : Prop where
  nonneg : 0 ≤ a
  weights : ∀ t ∈ Set.Icc a b, Nonneg S t
  pos : ∀ t, (M t).PosDef
  cont : Continuous M

namespace Bundle
variable (B : Bundle S)
abbrev Point := ℝ × B.V × Op A

def box (M : ℝ → Op A) (a b K : ℝ) : Set B.Point :=
  (Set.Icc a b ×ˢ B.domain ×ˢ (Metric.closedBall 0 K ∩ {X : Op A | X.PosSemidef})) ∩
    {x | push (product (B.read x.2.1)) x.2.2 = M x.1}

theorem compact_box (h : Band S M a b) (K : ℝ) : IsCompact (B.box M a b K) := by
  have c : Continuous (fun x : B.Point => product (B.read x.2.1)) :=
    B.cont.comp (continuous_fst.comp continuous_snd)
  exact (isCompact_Icc.prod (B.compact.prod
    ((isCompact_closedBall _ _).inter_right (psd_closed _)))).inter_right
      (isClosed_eq ((c.mul (continuous_snd.comp continuous_snd)).mul c.matrix_conjTranspose)
        (h.cont.comp continuous_fst))

theorem legit (h : Band S M a b) {x : B.Point} (hx : x ∈ B.box M a b K) :
    Represents S (M x.1) (B.read x.2.1) x.2.2 := by
  have hu := (h.pos x.1).isUnit
  rw [←hx.2,push,IsUnit.mul_iff,IsUnit.mul_iff] at hu
  exact ⟨B.plan _,(B.normal _ hx.1.2.1).valid hu.1.1,
    hx.1.2.2.2.posDef_iff_isUnit.mpr hu.1.2,hx.2⟩

variable [Nonempty A]

theorem cost_continuous (h : Band S M a b) (K w : ℝ) :
    ContinuousOn (fun x : B.Point => total (B.read x.2.1) x.1 x.2.2 - w*x.1) (B.box M a b K) := by
  intro x hx
  have e := B.legit h hx
  let l := 𝓝[B.box M a b K] x
  have inside : ∀ᶠ y in l, y ∈ B.box M a b K := self_mem_nhdsWithin
  have good : ∀ᶠ y in l, Represents S (M y.1) (B.read y.2.1) y.2.2 :=
    inside.mono fun _ hy => B.legit h hy
  have ok : ∀ᶠ y in l, Nonneg S y.1 := inside.mono fun y hy => h.weights y.1 hy.1.1
  have nz : ∀ᶠ y in l, 0 ≤ 2*y.1 :=
    inside.mono fun y hy => mul_nonneg (by norm_num) (h.nonneg.trans hy.1.1.1)
  have ht : Tendsto Prod.fst l (𝓝 x.1) := continuous_fst.continuousWithinAt
  have hs : Tendsto (fun y : B.Point => y.2.1) l (𝓝 x.2.1) :=
    (continuous_fst.comp continuous_snd).continuousWithinAt
  have hz : Tendsto (fun y : B.Point => y.2.2) l (𝓝 x.2.2) :=
    (continuous_snd.comp continuous_snd).continuousWithinAt
  have hf := limit_fee e.2.2.1 hz (good.mono fun _ g => g.2.2.1) (ht.const_mul 2)
    (mul_nonneg (by norm_num) (h.nonneg.trans hx.1.1.1)) nz
  exact ((B.bill hs ht e.2.1 (h.weights x.1 hx.1.1)
    (good.mono fun _ g => g.2.1) ok).add (hf.div_const 2)).sub (ht.const_mul w)

theorem encode (_h : Band S M a b) {s : ℝ} (hs : s ∈ Set.Icc a b)
    {F : Word A} {Z : Op A} (hf : Represents S (M s) F Z) {w v : ℝ}
    (hw : 0 ≤ w) (he : total F s Z - w*s ≤ v) :
    ∃ x ∈ B.box M a b (exp (2*(v + w*b))),
      total (B.read x.2.1) x.1 x.2.2 - w*x.1 = total F s Z - w*s := by
  obtain ⟨G,W,k,n,e⟩ := hf.normalize s
  have hu : log ‖W‖ ≤ 2*(v+w*b) := by
    rw [e,total] at he
    linarith only [he,levy_nonneg n k.2.1 s,fee_lower k.2.2.1 (2*s),mul_le_mul_of_nonneg_left hs.2 hw]
  obtain ⟨z,hz,rfl⟩ := B.onto G k.1 n
  refine ⟨(s,z,W),⟨⟨hs,hz,⟨?_,k.2.2.1.posSemidef⟩⟩,k.2.2.2⟩,by dsimp only;rw [e]⟩
  change W ∈ Metric.closedBall 0 _
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (log_le_iff_le_exp (pd_norm k.2.2.1)).mp hu

end Bundle

variable [Nonempty A]

theorem minimum (h : Band S M a b) {s : ℝ} (hs : s ∈ Set.Icc a b)
    {F : Word A} {Z : Op A} (hf : Represents S (M s) F Z) {w : ℝ}
    (hw : 0 ≤ w) :
    ∃ t ∈ Set.Icc a b, ∃ G W, Best S (M t) t G W ∧
      ∀ u ∈ Set.Icc a b, ∀ L U, Represents S (M u) L U →
        total G t W - w*t ≤ total L u U - w*u := by
  let B := bundle S
  let v := total F s Z - w*s
  let K := exp (2*(v+w*b))
  obtain ⟨x,hx,ex⟩ := B.encode h hs hf hw (le_refl v)
  obtain ⟨y,hy,ey⟩ := (B.compact_box h K).exists_isMinOn ⟨x,hx⟩ (B.cost_continuous h K w)
  let G := B.read y.2.1
  have all : ∀ u ∈ Set.Icc a b, ∀ L U, Represents S (M u) L U →
      total G y.1 y.2.2 - w*y.1 ≤ total L u U - w*u := by
    intro u hu L U k
    rcases le_total v (total L u U - w*u) with e|e
    · exact (ey hx).trans (ex.le.trans e)
    obtain ⟨z,hz,ez⟩ := B.encode h hu k hw e
    exact (ey hz).trans_eq ez
  exact ⟨y.1,hy.1.1,G,y.2.2,⟨B.legit h hy,B.normal _ hy.1.2.1,
    fun L U k => (sub_le_sub_iff_right _).mp (all y.1 hy.1.1 L U k)⟩,all⟩

end ThermalSeparability.Powers
