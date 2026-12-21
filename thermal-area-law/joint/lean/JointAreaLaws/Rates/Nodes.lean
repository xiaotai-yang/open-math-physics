import JointAreaLaws.Rates.Schedule

/-! Safety of all choices made by the local scan. Both actual and inactive virtual labels use the same norm budget. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Boundary Channel Kernel Field
namespace Plan
variable {A J : Type} [Fintype A] [DecidableEq A] [Nonempty A] [DecidableEq J]
    {a : Plan} {b c r D : ℝ} {z : ℂ}

def bound (a : Plan) := exp (a.area:ℝ)

theorem bound_one (a : Plan) : 1 ≤ a.bound := one_le_exp (Nat.cast_nonneg _)

omit [DecidableEq J] in
theorem enlarge {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] {n d : ℕ}
    {P : Data d J X Y Z} {s t : ℝ} (h : Safe n P s) (ht : s ≤ t) : Safe n P t :=
  ⟨h.one.trans ht,fun j => (h.mid j).trans ht,fun j => (h.left j).mono ht,
    fun j => (h.right j).mono ht⟩

abbrev Chunk (a : Plan) (A : Type) :=
  Field.Group (a.Register A) (a.Register A) A A (a.Inner A)

abbrev Pair (a : Plan) (A : Type) := Field.Pair (a.Register A) (a.Register A)
abbrev Basis (a : Plan) := ℕ → Scan.Level a.dim
abbrev Package (a : Plan) (A J : Type) := Data a.dim J (a.Register A) (a.Register A) (a.Register A)

variable {f : Step.Side.Alpha A ↪ Fin a.dim}
    {G : a.Chunk A} {P : a.Pair A} {T : a.Basis} {soft : Bool}

omit [DecidableEq A] in
theorem Alphabet.register' (ha : Alphabet A a) : log (Fintype.card (a.Register A)) ≤ a.base :=
  ha.register.trans (by linarith [a.base_min])

theorem Alphabet.node (ha : Alphabet A a) (hf : (a.schedule f).Fits b c r)
    (hg : G.Cost b) (hc : Field.Group.Controlled soft P G.value c) (hz : ‖z‖ ≤ r)
    (ht : (a.schedule f).Run G soft P z T) :
    Safe a.levels (((a.schedule f).tag G soft P z T).data a.levels) (exp (a.area/4:ℝ)) := by
  have he : exp (a.ticks*a.endCost) ≤ exp (a.area/4:ℝ) := by
    apply exp_le_exp.mpr
    have hi : a.ticks*a.endCost ≤ (a.ticks*a.duration:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold duration;linarith [a.end_pos,a.bulk_pos]
    linarith [a.duration_small,a.area_min]
  have h' := a.scan ha.register'
  refine node_safe (hf.good hg hc hz ht) h' (one_le_exp (by positivity)) ?_ he he
  change (Fintype.card (a.Register A):ℝ)*exp (a.ticks*a.duration) ≤ _
  exact mul_exp (log_dim ha.register') le_rfl (exp_pos _).le
    (by linarith [a.duration_small,a.base_precR,a.prec_area,a.area_min])

theorem Alphabet.one (ha : Alphabet A a) (hf : (a.schedule f).Fits b c r)
    (hg : G.Cost b) (hc : Field.Group.Controlled soft P G.value c) (hz : ‖z‖ ≤ r)
    (ht : (a.schedule f).Run G soft P z T)
    {E : Energy (a.Physical A)} (he : E.mat = P.gain soft G.value) :
    let Q := ((a.schedule f).tag G soft P z T).data a.levels
    Safe a.levels Q a.bound ∧ Realized a.levels Q E z a.target := by
  exact ⟨enlarge (ha.node hf hg hc hz ht) (exp_le_exp.mpr (by linarith [a.area_min])),
    (hf.single hg hc hz ht he).mono a.direct⟩

theorem Alphabet.many (ha : Alphabet A a) (hf : (a.schedule f).Fits b c r)
    (hg : G.Cost b) (hc : Field.Group.Controlled true P G.value c)
    (hw : Grid a.dt D r a.gridError z a.degree)
    {U : ℕ → a.Basis}
    (ht : ∀ i ≤ 2*a.degree,(a.schedule f).Run G true P (time a.dt D a.degree i) (U i))
    {E : Energy (a.Physical A)} (he : E.mat = P.gain true G.value) (hp : 0 ≤ E.mat) :
    let Q := (a.schedule f).interpolate G P a.dt D z a.degree U
    Safe a.levels Q a.bound ∧ Realized a.levels Q E (a.slice z) a.target := by
  refine ⟨?_,(hf.grid hg hc hw ht he hp).mono a.filtered⟩
  let N := (a.schedule f).nodes G P a.dt D a.degree U
  have hN (i : Fin (2*a.degree+1)) :
      Safe a.levels ((N i.val).data a.levels) (exp (a.area/4:ℝ)) :=
    ha.node hf hg hc (hw.small i.val (by omega)) (ht i.val (by omega))
  have hv (i : Fin (2*a.degree+1)) :
      ‖JointAreaLaws.Channel.coefficient D z a.degree i‖ ≤ exp (a.area/1000:ℝ) :=
    (single_le_sum (f := fun i => ‖Sampling.factor a.degree (2*a.degree) i (Sampling.image D z)‖)
      (fun _ _ => norm_nonneg _) (mem_range.mpr i.isLt)).trans
      ((Sampling.weight (Sampling.image_small hw.radius hw.target).le _).trans a.amp)
  have hu := safe_combine hN hv (one_le_exp (by positivity)) (one_le_exp (by positivity))
  exact enlarge hu (by rw [← exp_add];apply exp_le_exp.mpr;linarith [a.area_min])

end Plan


end JointAreaLaws.Rates
