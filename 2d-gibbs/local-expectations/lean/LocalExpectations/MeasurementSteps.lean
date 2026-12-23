import LocalExpectations.StepOperators

/-!
# The steps of the measurement

The measurement of Section 4.3 has four kinds of steps, `Step`: the boxes of the first pass, the refinement of
the disks, the boxes of the second pass, and the refinement of the corridors. This file defines the steps and
proves that they form a local instrument.

**The data** are separated, so that one can see on what a step depends.
* `MeshRegions`: the geometry, that is, the squares, the zones, the used sites and the sides of the corridors.
* `PassData`: the matrices of the two passes, with the numbers `Fin N₁` for the replacements of a disk and
  `Fin N₂` for the products at a corridor.
* `StepChoices`: the boxes, the thresholds, the letters that the words of `k` digits stand for, and a coloring
  of the steps. They do not depend on the Hamiltonian.
* `Design`: all of this with the relations that are needed.

**The steps.** `Design.op p y` is the operator of the step `p` for the record `y` of all digits. A box of the
first pass acts on the copy. A disk is refined if its random number is at most `ζ₁`, and otherwise its digits
are uniform and nothing happens. A box of the second pass and the refinement of a corridor act through the
registers that hold the columns of the opened disks, `MeshRegions.second`. A corridor is tested if both ends
have been refined.

**The rounds.** The step `p` is made in the round `StepChoices.time p`. Steps of one round are far apart,
`far_of_time_eq`. The region of a step, `StepChoices.region`, contains the registers near it that are in use
at this time, its own digits, and the digits of earlier steps near it. So the regions depend only on the
geometry and on the choices.

**The result** is `Design.instrument`. The needed properties are `Design.op_congr` (a step depends only on the
digits that it reads), `Design.supp_op` (it acts only on its registers), `Design.iso_op` (it is an isometry on
the blank words) and `Design.lower_op` (every outcome has a weight that is bounded below).
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

/-! ### The steps of the measurement -/

/-- The steps: the boxes of the first pass, the refinement of the disks, the boxes of the second pass and the
refinement of the corridors. -/
inductive Step (n : ℕ)
  | box₁ (v : Vtx n)
  | disk (v : Vtx n)
  | box₂ (v : Vtx n)
  | corridor (e : Edg n)
  deriving DecidableEq

namespace Step
variable {n : ℕ}

/-- The vertex of the mesh at which a step is made. -/
def loc : Step n → Vtx n
  | box₁ v => v
  | disk v => v
  | box₂ v => v
  | corridor e => e.1

/-- The four stages. -/
def stage : Step n → ℕ
  | box₁ _ => 0
  | disk _ => 1
  | box₂ _ => 2
  | corridor _ => 3

/-- Steps as a sum of four types. -/
def equivSum : Step n ≃ (Vtx n ⊕ Vtx n) ⊕ (Vtx n ⊕ Edg n) where
  toFun
    | box₁ v => .inl (.inl v)
    | disk v => .inl (.inr v)
    | box₂ v => .inr (.inl v)
    | corridor e => .inr (.inr e)
  invFun
    | .inl (.inl v) => box₁ v
    | .inl (.inr v) => disk v
    | .inr (.inl v) => box₂ v
    | .inr (.inr e) => corridor e
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with (v | v) | (v | v) <;> rfl

instance [NeZero n] : Fintype (Step n) := Fintype.ofEquiv _ equivSum.symm

theorem card_eq [NeZero n] : Fintype.card (Step n) = 5 * n ^ 2 := by
  rw [Fintype.card_congr equivSum]
  simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_bool]
  ring

/-- At most five steps are made at one vertex. -/
theorem card_loc_le [NeZero n] (v : Vtx n) : #{p : Step n | p.loc = v} ≤ 5 := by
  have h : ({p : Step n | p.loc = v} : Finset (Step n)) ⊆
      {box₁ v, disk v, box₂ v, corridor (v, false), corridor (v, true)} := by
    intro p hp
    have hp : p.loc = v := (mem_filter_univ p).mp hp
    subst hp
    rcases p with v | v | v | ⟨v, b⟩
    · simp [loc]
    · simp [loc]
    · simp [loc]
    · cases b <;> simp [loc]
  exact (card_le_card h).trans card_le_five

end Step

/-! ### The data of the measurement -/

/-- **The geometry of the measurement**: the squares of the mesh, the neighborhoods of the cuts of both
passes, the used sites of the disks, one site `x₀ v` for every junction, and the two sides of the cuts at the
corridors. -/
structure MeshRegions (L n : ℕ) where
  sq : Site L → Vtx n
  zone₁ : Vtx n → Finset (Site L)
  used : Vtx n → Finset (Site L)
  x₀ : Vtx n → Site L
  zone₂ : Edg n → Finset (Site L)
  sideA : Edg n → Finset (Site L)
  sideB : Edg n → Finset (Site L)

namespace MeshRegions
variable {L n : ℕ} [NeZero n] (Γ : MeshRegions L n)

/-- The sites of the opened disks. The disks in `exc` are not opened. -/
def opened (exc : Finset (Vtx n)) : Finset (Site L) := excᶜ.biUnion Γ.used

/-- The register that the second pass reads at a site. -/
def second (exc : Finset (Vtx n)) : Site L ↪ Reg L := BranchVector.secondOn (Γ.opened exc)

/-- The registers that a step needs to be blank. -/
def blanks [NeZero L] : Step n → Finset (Reg L)
  | .disk v => BranchVector.both (LocalMeasurement.reg 1) (LocalMeasurement.reg 2) (Γ.used v)
  | _ => ∅

variable {Γ}

theorem mem_opened {exc : Finset (Vtx n)} {x : Site L} : x ∈ Γ.opened exc ↔ ∃ v ∉ exc, x ∈ Γ.used v := by
  simp [opened]

theorem second_congr {exc exc' : Finset (Vtx n)} {x : Site L}
    (h : ∀ v, x ∈ Γ.used v → (v ∈ exc ↔ v ∈ exc')) : Γ.second exc x = Γ.second exc' x := by
  have h₁ : x ∈ Γ.opened exc ↔ x ∈ Γ.opened exc' := by
    rw [mem_opened, mem_opened]
    exact exists_congr fun v => ⟨fun ⟨h₂, h₃⟩ => ⟨fun h₄ => h₂ ((h v h₃).mpr h₄), h₃⟩,
      fun ⟨h₂, h₃⟩ => ⟨fun h₄ => h₂ ((h v h₃).mp h₄), h₃⟩⟩
  exact Prod.ext rfl (if_congr h₁ rfl rfl)

end MeshRegions

/-- **The matrices of the measurement** for a given geometry. The replacements of a disk have the names
`Fin N₁`, and `ξ` gives the replacements of all disks. At the junction `v` there are the multiplier `K₁ v`,
the ratio `g v`, and the replacements `M v j` with the weights `a v j`. At the corridor `e` there are the
multiplier `K₂ ξ e` and the products `PA ξ e j * PB ξ e j` over the two sides. -/
structure PassData (q : ℕ) {L n : ℕ} (Γ : MeshRegions L n) (N₁ N₂ : ℕ) where
  K₁ : Vtx n → Op (Site L) q
  g : Vtx n → Op (Site L) q
  a : Vtx n → Fin N₁ → ℝ
  M : Vtx n → Fin N₁ → Op (Site L) q
  K₂ : (Vtx n → Fin N₁) → Edg n → Op (Site L) q
  PA : (Vtx n → Fin N₁) → Edg n → Fin N₂ → Op (Site L) q
  PB : (Vtx n → Fin N₁) → Edg n → Fin N₂ → Op (Site L) q

/-- The reach of a step on the mesh. -/
def stepReach (D₁ D₂ : ℕ) : ℕ := 2 * D₁ + 2 * D₂ + 3

/-- **The random choices of the measurement.** They do not depend on the Hamiltonian: the boxes of both
passes, the thresholds, the letters that the words of `k` digits stand for, and a coloring of the steps. -/
structure StepChoices (q n : ℕ) [NeZero q] [NeZero n] {M₁ M₂ : ℕ} (p₁ : Fin M₁ → ℝ) (p₂ : Fin M₂ → ℝ)
    (D₁ D₂ k Nc N₁ N₂ : ℕ) where
  lam₁ : ℝ
  lam₂ : ℝ
  ζ₁ : ℝ
  ζ₂ : ℝ
  C₁ : BoxChoices (id : Vtx n → Vtx n) p₁ lam₁ D₁
  C₂ : BoxChoices (Prod.fst : Edg n → Vtx n) p₂ lam₂ D₂
  s₁ : (Fin k → Fin q) → Fin M₁
  s₂ : (Fin k → Fin q) → Fin M₂
  sd : (Fin k → Fin q) → Fin N₁
  sc : (Fin k → Fin q) → Fin N₂
  color : Step n → Fin Nc
  surj_s₁ : Function.Surjective s₁
  surj_s₂ : Function.Surjective s₂
  surj_sd : Function.Surjective sd
  surj_sc : Function.Surjective sc
  color_ne : ∀ p p' : Step n, p ≠ p' → supDist p.loc p'.loc ≤ 2 * stepReach D₁ D₂ → color p ≠ color p'
  two_le : 2 ≤ n
  k_pos : 0 < k
  p₁_pos : ∀ c, 0 < p₁ c
  sum_p₁ : ∑ c, p₁ c = 1
  p₂_pos : ∀ c, 0 < p₂ c
  sum_p₂ : ∑ c, p₂ c = 1
  lam₁_pos : 0 < lam₁
  lam₁_le : lam₁ ≤ 1 / 2
  lam₂_pos : 0 < lam₂
  lam₂_le : lam₂ ≤ 1 / 2
  ζ₁_nonneg : 0 ≤ ζ₁
  ζ₁_le : ζ₁ ≤ 1 / 2
  ζ₂_nonneg : 0 ≤ ζ₂
  ζ₂_le : ζ₂ ≤ 1 / 2

namespace PassData
variable {q : ℕ} {L n : ℕ} [NeZero L] {Γ : MeshRegions L n} {N₁ N₂ : ℕ} (F : PassData q Γ N₁ N₂)

/-- The outside weight of the replacement `j` of the disk `v`. -/
def term₁ (v : Vtx n) (j : Fin N₁) : Op (Site L) q :=
  (F.a v j : ℂ) • Transport.ptrace (Γ.used v) ((F.M v j)ᴴ * F.M v j * (F.g v * (F.g v)ᴴ))

/-- The reference of the disk `v`. -/
def S₁ (v : Vtx n) : Op (Site L) q := ∑ j, F.term₁ v j

/-- The reference of the corridor `e`. -/
def S₂ (ξ : Vtx n → Fin N₁) (e : Edg n) : Op (Site L) q := ∑ j, F.PA ξ e j * F.PB ξ e j

end PassData

/-- **The complete data of the measurement**: random choices and matrices with the relations that make every
step an isometry with outcomes of weight at least a multiple of `t`. -/
structure Design (q : ℕ) [NeZero q] {L n : ℕ} [NeZero L] [NeZero n] (Γ : MeshRegions L n) {M₁ M₂ : ℕ}
    (p₁ : Fin M₁ → ℝ) (p₂ : Fin M₂ → ℝ) (D₁ D₂ k Nc N₁ N₂ : ℕ) (t : ℝ) extends
    StepChoices q n p₁ p₂ D₁ D₂ k Nc N₁ N₂, PassData q Γ N₁ N₂ where
  t_pos : 0 < t
  t_le : t ≤ 1
  disjoint₁ : ∀ v v', v ≠ v' → Disjoint (Γ.zone₁ v ∪ Γ.used v) (Γ.zone₁ v' ∪ Γ.used v')
  square₁ : ∀ v, ∀ x ∈ Γ.zone₁ v ∪ Γ.used v, Γ.sq x ∈ Assembly.around v
  square_x₀ : ∀ v, Γ.sq (Γ.x₀ v) ∈ Assembly.around v
  supp_M : ∀ v j, SupportedOn (Γ.used v) (M v j)
  supp_g : ∀ v, SupportedOn (Γ.zone₁ v) (g v)
  a_pos : ∀ v j, 0 < a v j
  cut₁ : ∀ v, LocalMeasurement.IsCut (Γ.zone₁ v) (K₁ v) (toPassData.S₁ v) (lam₁ ^ 4)
  term₁_ge : ∀ v j, (t : ℂ) • toPassData.S₁ v ≤ toPassData.term₁ v j
  disjoint₂ : ∀ e e', e ≠ e' → Disjoint (Γ.zone₂ e) (Γ.zone₂ e')
  square₂ : ∀ e, ∀ x ∈ Γ.zone₂ e, Γ.sq x ∈ Assembly.around e.1
  sideA_subset : ∀ e, Γ.sideA e ⊆ Γ.zone₂ e
  sideB_subset : ∀ e, Γ.sideB e ⊆ Γ.zone₂ e
  disjoint_sides : ∀ e, Disjoint (Γ.sideA e) (Γ.sideB e)
  supp_PA : ∀ ξ e j, SupportedOn (Γ.sideA e) (PA ξ e j)
  supp_PB : ∀ ξ e j, SupportedOn (Γ.sideB e) (PB ξ e j)
  posDef_PA : ∀ ξ e j, (PA ξ e j).PosDef
  posDef_PB : ∀ ξ e j, (PB ξ e j).PosDef
  cut₂ : ∀ ξ e, LocalMeasurement.IsCut (Γ.zone₂ e) (K₂ ξ e) (toPassData.S₂ ξ e) (lam₂ ^ 4)
  term₂_ge : ∀ ξ e j, (t : ℂ) • toPassData.S₂ ξ e ≤ PA ξ e j * PB ξ e j
  /-- The matrices at a corridor depend only on the replacements at its two ends. -/
  local₂ : ∀ ξ ξ' (e : Edg n), ξ e.1 = ξ' e.1 → ξ (tip e) = ξ' (tip e) →
    K₂ ξ e = K₂ ξ' e ∧ PA ξ e = PA ξ' e ∧ PB ξ e = PB ξ' e

/-! ### Letters, times and regions: functions of the choices and of the geometry -/

namespace StepChoices

open SeparatedSigns (supDist_comm supDist_triangle)

variable {q n : ℕ} [NeZero q] [NeZero n] {M₁ M₂ : ℕ} {p₁ : Fin M₁ → ℝ} {p₂ : Fin M₂ → ℝ}
  {D₁ D₂ k Nc N₁ N₂ : ℕ} (ch : StepChoices q n p₁ p₂ D₁ D₂ k Nc N₁ N₂)

/-- The choices of the boxes of the first pass. -/
def ω₁ (y : Step n → Fin k → Fin q) : Vtx n → Fin M₁ := fun v => ch.s₁ (y (.box₁ v))

/-- The choices of the boxes of the second pass. -/
def ω₂ (y : Step n → Fin k → Fin q) : Vtx n → Fin M₂ := fun v => ch.s₂ (y (.box₂ v))

/-- The numbers of the replacements of the disks. -/
def ξ (y : Step n → Fin k → Fin q) : Vtx n → Fin N₁ := fun v => ch.sd (y (.disk v))

/-- The random numbers of the first pass. -/
def b₁ (y : Step n → Fin k → Fin q) (v : Vtx n) : ℝ := ch.C₁.number (ch.ω₁ y) v

/-- The random numbers of the second pass. -/
def b₂ (y : Step n → Fin k → Fin q) (e : Edg n) : ℝ := ch.C₂.number (ch.ω₂ y) e

/-- The junctions that are not refined because their random number is large. -/
def exc (y : Step n → Fin k → Fin q) : Finset (Vtx n) := {v | ch.ζ₁ < |ch.b₁ y v|}

theorem mem_exc {y : Step n → Fin k → Fin q} {v : Vtx n} : v ∈ ch.exc y ↔ ch.ζ₁ < |ch.b₁ y v| :=
  mem_filter_univ v

theorem abs_value₁ (R : Finset (Vtx n)) (ω : Vtx n → Fin M₁) (v : Vtx n) : |ch.C₁.value R ω v| ≤ 1 / 2 :=
  (ch.C₁.abs_value_le ch.lam₁_pos.le ch.lam₁_le R ω v).trans (by norm_num)

theorem abs_value₂ (R : Finset (Vtx n)) (ω : Vtx n → Fin M₂) (e : Edg n) : |ch.C₂.value R ω e| ≤ 1 / 2 :=
  (ch.C₂.abs_value_le ch.lam₂_pos.le ch.lam₂_le R ω e).trans (by norm_num)

/-! #### Times -/

/-- The round of a step. -/
def time (p : Step n) : ℕ := p.stage * Nc + ch.color p

theorem time_lt (p : Step n) : ch.time p < 4 * Nc := by
  have h := (ch.color p).isLt
  have h₂ : p.stage ≤ 3 := by cases p <;> simp [Step.stage]
  have h₃ := Nat.mul_le_mul_right Nc h₂
  rw [time]
  omega

/-- Steps of an earlier stage are made earlier. -/
theorem time_lt_of_stage {p p' : Step n} (h : p.stage < p'.stage) : ch.time p < ch.time p' := by
  have h₁ := (ch.color p).isLt
  have h₂ := Nat.mul_le_mul_right Nc h
  rw [Nat.succ_mul] at h₂
  rw [time, time]
  omega

theorem stage_le_of_time {p p' : Step n} (h : ch.time p ≤ ch.time p') : p.stage ≤ p'.stage := by
  by_contra h'
  exact absurd (ch.time_lt_of_stage (not_le.mp h')) (not_lt.mpr h)

/-- Different steps of one round are far apart. -/
theorem far_of_time_eq {p p' : Step n} (hne : p ≠ p') (h : ch.time p = ch.time p') :
    2 * stepReach D₁ D₂ < supDist p.loc p'.loc := by
  by_contra h'
  refine ch.color_ne p p' hne (not_lt.mp h') (Fin.ext ?_)
  have h₁ := le_antisymm (ch.stage_le_of_time h.le) (ch.stage_le_of_time h.ge)
  rw [time, time, h₁] at h
  omega

/-- The boxes of the first pass before the box `v`. -/
def before₁ (v : Vtx n) : Finset (Vtx n) := {v' | ch.time (.box₁ v') < ch.time (.box₁ v)}

/-- The boxes of the second pass before the box `v`. -/
def before₂ (v : Vtx n) : Finset (Vtx n) := {v' | ch.time (.box₂ v') < ch.time (.box₂ v)}

theorem mem_before₁ {v v' : Vtx n} : v' ∈ ch.before₁ v ↔ ch.time (.box₁ v') < ch.time (.box₁ v) :=
  mem_filter_univ v'

theorem mem_before₂ {v v' : Vtx n} : v' ∈ ch.before₂ v ↔ ch.time (.box₂ v') < ch.time (.box₂ v) :=
  mem_filter_univ v'

theorem notMem_before₁ (v : Vtx n) : v ∉ ch.before₁ v := fun h => lt_irrefl _ (ch.mem_before₁.mp h)

theorem notMem_before₂ (v : Vtx n) : v ∉ ch.before₂ v := fun h => lt_irrefl _ (ch.mem_before₂.mp h)

/-! #### Regions -/

/-- The steps whose digits a step can read, and the step itself. -/
def reads (p : Step n) : Finset (Step n) :=
  {p' | supDist p'.loc p.loc ≤ stepReach D₁ D₂ ∧ ch.time p' ≤ ch.time p}

theorem mem_reads {p p' : Step n} :
    p' ∈ ch.reads p ↔ supDist p'.loc p.loc ≤ stepReach D₁ D₂ ∧ ch.time p' ≤ ch.time p := mem_filter_univ p'

theorem self_mem_reads (p : Step n) : p ∈ ch.reads p :=
  ch.mem_reads.mpr ⟨by rw [supDist_self]; exact Nat.zero_le _, le_rfl⟩

variable {L : ℕ} [NeZero L] (Γ : MeshRegions L n)

open Classical in
/-- The round in which a register is used for the first time. -/
def birth (w : Reg L) : ℕ :=
  if w.2 = 0 then 0 else if h : ∃ v, w.1 ∈ Γ.used v then ch.time (.disk h.choose) else 0

omit [NeZero L] in
theorem birth_zero (x : Site L) : ch.birth Γ (x, 0) = 0 := if_pos rfl

omit [NeZero L] in
/-- After the first pass all registers are in use. -/
theorem birth_le {p : Step n} (hp : 1 < p.stage) (w : Reg L) : ch.birth Γ w ≤ ch.time p := by
  rw [birth]
  split_ifs with h₁ h₂
  · exact Nat.zero_le _
  · exact (ch.time_lt_of_stage (p := .disk h₂.choose) hp).le
  · exact Nat.zero_le _

/-- The registers of a step. -/
def regs (p : Step n) : Finset (Reg L) :=
  {w | supDist (Γ.sq w.1) p.loc ≤ stepReach D₁ D₂ ∧ ch.birth Γ w ≤ ch.time p}

theorem mem_regs {p : Step n} {w : Reg L} :
    w ∈ ch.regs Γ p ↔ supDist (Γ.sq w.1) p.loc ≤ stepReach D₁ D₂ ∧ ch.birth Γ w ≤ ch.time p :=
  mem_filter_univ w

/-- **The region of a step**: its registers, its digits and the digits that it reads. -/
def region (p : Step n) : Finset (Reg L ⊕ (Step n × Fin k)) :=
  LocalMeasurement.stepSupport k (ch.regs Γ p) (ch.reads p)

/-! #### Locality in the digits -/

variable {y y' : Step n → Fin k → Fin q}

theorem near₁ {v v' i : Vtx n} (hi : i ∈ ch.C₁.members v) (hi' : i ∈ ch.C₁.members v') :
    supDist v' v ≤ 2 * D₁ := by
  have h₁ := ch.C₁.near v i hi
  have h₂ := ch.C₁.near v' i hi'
  have h₃ := supDist_triangle v' (id i) v
  rw [supDist_comm (id i) v] at h₃
  omega

theorem near₂ {v v' : Vtx n} {e : Edg n} (he : e ∈ ch.C₂.members v) (he' : e ∈ ch.C₂.members v') :
    supDist v' v ≤ 2 * D₂ := by
  have h₁ := ch.C₂.near v e he
  have h₂ := ch.C₂.near v' e he'
  have h₃ := supDist_triangle v' e.1 v
  rw [supDist_comm e.1 v] at h₃
  omega

/-- A random number of the first pass is known to all later steps near its position. -/
theorem b₁_congr {p : Step n} {u : Vtx n} (hu : supDist u p.loc ≤ D₁ + 2 * D₂ + 3) (hs : 0 < p.stage)
    (h : ∀ s ∈ ch.reads p, y s = y' s) : ch.b₁ y u = ch.b₁ y' u := by
  refine ch.C₁.value_congr fun v _ hv => ?_
  refine congrArg ch.s₁ (h _ (ch.mem_reads.mpr ⟨?_, (ch.time_lt_of_stage (p := .box₁ v) hs).le⟩))
  have h₁ := ch.C₁.near v u hv
  have h₂ := supDist_triangle v (id u) p.loc
  change supDist v p.loc ≤ _
  simp only [id] at h₁ h₂
  rw [stepReach]
  omega

theorem mem_exc_congr {p : Step n} {u : Vtx n} (hu : supDist u p.loc ≤ D₁ + 2 * D₂ + 3) (hs : 0 < p.stage)
    (h : ∀ s ∈ ch.reads p, y s = y' s) : u ∈ ch.exc y ↔ u ∈ ch.exc y' := by
  rw [ch.mem_exc, ch.mem_exc, ch.b₁_congr hu hs h]

theorem ξ_congr {p : Step n} {u : Vtx n} (hu : supDist u p.loc ≤ stepReach D₁ D₂) (hs : 1 < p.stage)
    (h : ∀ s ∈ ch.reads p, y s = y' s) : ch.ξ y u = ch.ξ y' u :=
  congrArg ch.sd (h _ (ch.mem_reads.mpr ⟨hu, (ch.time_lt_of_stage (p := .disk u) hs).le⟩))

/-! #### Other digits at one step -/

theorem ω₁_update (y : Step n → Fin k → Fin q) (v : Vtx n) (a : Fin k → Fin q) :
    ch.ω₁ (Function.update y (.box₁ v) a) = Function.update (ch.ω₁ y) v (ch.s₁ a) := by
  funext v'
  by_cases h : v' = v
  · subst h; rw [ω₁, Function.update_self, Function.update_self]
  · rw [ω₁, Function.update_of_ne (fun e => h (Step.box₁.inj e)), Function.update_of_ne h, ω₁]

theorem ω₂_update (y : Step n → Fin k → Fin q) (v : Vtx n) (a : Fin k → Fin q) :
    ch.ω₂ (Function.update y (.box₂ v) a) = Function.update (ch.ω₂ y) v (ch.s₂ a) := by
  funext v'
  by_cases h : v' = v
  · subst h; rw [ω₂, Function.update_self, Function.update_self]
  · rw [ω₂, Function.update_of_ne (fun e => h (Step.box₂.inj e)), Function.update_of_ne h, ω₂]

theorem ω₁_update_of_ne (y : Step n → Fin k → Fin q) {p : Step n} (hp : 0 < p.stage) (a : Fin k → Fin q) :
    ch.ω₁ (Function.update y p a) = ch.ω₁ y := by
  funext v
  rw [ω₁, Function.update_of_ne, ω₁]
  rintro rfl
  exact lt_irrefl _ hp

theorem ω₂_update_of_ne (y : Step n → Fin k → Fin q) {p : Step n} (hp : p.stage ≠ 2) (a : Fin k → Fin q) :
    ch.ω₂ (Function.update y p a) = ch.ω₂ y := by
  funext v
  rw [ω₂, Function.update_of_ne, ω₂]
  rintro rfl
  exact hp rfl

theorem ξ_update_of_ne (y : Step n → Fin k → Fin q) {p : Step n} (hp : p.stage ≠ 1) (a : Fin k → Fin q) :
    ch.ξ (Function.update y p a) = ch.ξ y := by
  funext v
  rw [ξ, Function.update_of_ne, ξ]
  rintro rfl
  exact hp rfl

theorem b₁_update (y : Step n → Fin k → Fin q) {p : Step n} (hp : 0 < p.stage) (a : Fin k → Fin q)
    (v : Vtx n) : ch.b₁ (Function.update y p a) v = ch.b₁ y v := by
  rw [b₁, ch.ω₁_update_of_ne y hp a, b₁]

theorem exc_update (y : Step n → Fin k → Fin q) {p : Step n} (hp : 0 < p.stage) (a : Fin k → Fin q) :
    ch.exc (Function.update y p a) = ch.exc y := by
  ext v
  rw [ch.mem_exc, ch.mem_exc, ch.b₁_update y hp a]

/-- The number of words of `k` digits, inverted. -/
def unif (_ : StepChoices q n p₁ p₂ D₁ D₂ k Nc N₁ N₂) : ℝ := (Fintype.card (Fin k → Fin q) : ℝ)⁻¹

theorem unif_pos : 0 < ch.unif := inv_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos))

theorem sum_unif {M : Type*} [AddCommGroup M] [Module ℂ M] (x : M) :
    ∑ _a : Fin k → Fin q, (ch.unif : ℂ) • x = x := by
  rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, unif, Complex.ofReal_inv,
    Complex.ofReal_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

end StepChoices

open LocalMeasurement

namespace Design

open BranchVector (pair both mem_both secondOn)
open SeparatedSigns (supDist_comm supDist_triangle)

variable {q : ℕ} [NeZero q] {L n : ℕ} [NeZero L] [NeZero n] {Γ : MeshRegions L n} {M₁ M₂ : ℕ}
  {p₁ : Fin M₁ → ℝ} {p₂ : Fin M₂ → ℝ} {D₁ D₂ k Nc N₁ N₂ : ℕ} {t : ℝ}
  (d : Design q Γ p₁ p₂ D₁ D₂ k Nc N₁ N₂ t)

/-! ### Regions -/

theorem dist_of_around {v S : Vtx n} (h : S ∈ Assembly.around v) : supDist S v ≤ 1 := by
  rw [supDist_comm]; exact supDist_of_mem_around h

include d in
theorem square_used {v : Vtx n} {x : Site L} (hx : x ∈ Γ.used v) : Γ.sq x ∈ Assembly.around v :=
  d.square₁ v x (mem_union_right _ hx)

include d in
theorem square_zone₁ {v : Vtx n} {x : Site L} (hx : x ∈ Γ.zone₁ v) : Γ.sq x ∈ Assembly.around v :=
  d.square₁ v x (mem_union_left _ hx)

include d in
/-- The disks have disjoint zones. -/
theorem disjoint_zone₁ (v v' : Vtx n) (h : v ≠ v') : Disjoint (Γ.zone₁ v) (Γ.zone₁ v') :=
  (d.disjoint₁ v v' h).mono subset_union_left subset_union_left

theorem birth_used {v : Vtx n} {x : Site L} (hx : x ∈ Γ.used v) {j : Fin 3} (hj : j ≠ 0) :
    d.birth Γ (x, j) = d.time (.disk v) := by
  have h : ∃ v, x ∈ Γ.used v := ⟨v, hx⟩
  rw [StepChoices.birth, if_neg hj, dif_pos h]
  congr 2
  by_contra hne
  exact disjoint_left.mp (d.disjoint₁ _ _ hne) (mem_union_right _ h.choose_spec) (mem_union_right _ hx)

theorem blanks_subset (p : Step n) : Γ.blanks p ⊆ d.regs Γ p := by
  rcases p with v | v | v | e
  · exact empty_subset _
  · rintro ⟨x, j⟩ h
    obtain ⟨hx, hj⟩ := mem_both_reg.mp h
    refine (d.mem_regs Γ).mpr ⟨(dist_of_around (d.square_used hx)).trans ?_, (d.birth_used hx hj).le⟩
    rw [stepReach]; omega
  · exact empty_subset _
  · exact empty_subset _

/-- **Different steps of one round have disjoint regions.** -/
theorem disjoint_region {p p' : Step n} (hne : p ≠ p') (h : d.time p = d.time p') :
    Disjoint (d.region Γ p) (d.region Γ p') := by
  have h₁ := d.far_of_time_eq hne h
  refine disjoint_left.mpr ?_
  rintro (w | f) hw hw'
  · have h₂ := ((d.mem_regs Γ).mp (inl_mem_stepSupport.mp hw)).1
    have h₃ := ((d.mem_regs Γ).mp (inl_mem_stepSupport.mp hw')).1
    have h₄ := supDist_triangle p.loc (Γ.sq w.1) p'.loc
    rw [supDist_comm p.loc (Γ.sq w.1)] at h₄
    omega
  · have h₂ := (d.mem_reads.mp (inr_mem_stepSupport.mp hw)).1
    have h₃ := (d.mem_reads.mp (inr_mem_stepSupport.mp hw')).1
    have h₄ := supDist_triangle p.loc f.1.loc p'.loc
    rw [supDist_comm p.loc f.1.loc] at h₄
    omega

/-- **The blank registers of a step are not used before.** -/
theorem disjoint_blank {p p' : Step n} (hne : p ≠ p') (h : d.time p' ≤ d.time p) :
    Disjoint (stepSupport k (Γ.blanks p) {p}) (d.region Γ p') := by
  rcases h.eq_or_lt with h | h
  · refine (d.disjoint_region hne h.symm).mono_left ?_
    rintro (w | f) hw
    · exact inl_mem_stepSupport.mpr (d.blanks_subset p (inl_mem_stepSupport.mp hw))
    · exact inr_mem_stepSupport.mpr (by
        rw [mem_singleton.mp (inr_mem_stepSupport.mp hw)]; exact d.self_mem_reads p)
  · refine disjoint_left.mpr ?_
    rintro (⟨x, j⟩ | f) hw hw'
    · have h₂ := ((d.mem_regs Γ).mp (inl_mem_stepSupport.mp hw')).2
      have h₃ := inl_mem_stepSupport.mp hw
      rcases p with v | v | v | e
      · exact notMem_empty _ h₃
      · obtain ⟨hx, hj⟩ := mem_both_reg.mp h₃
        rw [d.birth_used hx hj] at h₂
        omega
      · exact notMem_empty _ h₃
      · exact notMem_empty _ h₃
    · have h₂ := (d.mem_reads.mp (inr_mem_stepSupport.mp hw')).2
      rw [mem_singleton.mp (inr_mem_stepSupport.mp hw)] at h₂
      omega

/-- A step that is made after a near step meets it: it can read its digits. -/
theorem meet_of_near {p p' : Step n} (h : supDist p'.loc p.loc ≤ stepReach D₁ D₂)
    (ht : d.time p' ≤ d.time p) : ¬ Disjoint (d.region Γ p') (d.region Γ p) := by
  refine not_disjoint_iff.mpr ⟨Sum.inr (p', ⟨0, d.k_pos⟩), inr_mem_stepSupport.mpr (d.self_mem_reads p'),
    inr_mem_stepSupport.mpr (d.mem_reads.mpr ⟨h, ht⟩)⟩

/-! ### The operators of the steps -/

/-- The factor `E₁` of a corridor. -/
def EA (ξ : Vtx n → Fin N₁) (e : Edg n) (j : Fin N₂) : Op (Site L) q := (root (Γ.sideA e) (d.PA ξ e j))ᴴ

/-- The factor `E₂` of a corridor. -/
def EB (ξ : Vtx n → Fin N₁) (e : Edg n) (j : Fin N₂) : Op (Site L) q := (root (Γ.sideB e) (d.PB ξ e j))ᴴ

/-- The step of a box of the first pass. -/
def opBox₁ (v : Vtx n) (y : Step n → Fin k → Fin q) : Op (Reg L) q :=
  ((√(p₁ (d.ω₁ y v) * dup d.s₁ (y (.box₁ v))) : ℝ) : ℂ) • extendOp (reg 0) (cprod (d.C₁.members v) fun i =>
    ratio (d.lam₁ ^ 4) Γ.zone₁ d.K₁ d.S₁ i (d.C₁.value (insert v (d.before₁ v)) (d.ω₁ y) i)
      (d.C₁.value (d.before₁ v) (d.ω₁ y) i))

/-- The refinement of a disk. If the random number is large, the digits are uniform and nothing happens. -/
def opDisk (v : Vtx n) (y : Step n → Fin k → Fin q) : Op (Reg L) q :=
  if |d.b₁ y v| ≤ d.ζ₁ then ((√(d.a v (d.ξ y v) * dup d.sd (y (.disk v))) : ℝ) : ℂ) •
    (diskRep (Γ.used v) (d.M v (d.ξ y v) * d.g v) *
      extendOp (reg 0) (refineOp (Γ.zone₁ v) (d.K₁ v) (d.S₁ v) (d.lam₁ ^ 4) d.ζ₁ (d.b₁ y v)))
  else ((√d.unif : ℝ) : ℂ) • 1

/-- The step of a box of the second pass. It acts through the registers that hold the columns of the opened
disks. -/
def opBox₂ (v : Vtx n) (y : Step n → Fin k → Fin q) : Op (Reg L) q :=
  ((√(p₂ (d.ω₂ y v) * dup d.s₂ (y (.box₂ v))) : ℝ) : ℂ) • extendOp (Γ.second (d.exc y))
    (cprod {e ∈ d.C₂.members v | e.1 ∉ d.exc y ∧ tip e ∉ d.exc y} fun e =>
      ratio (d.lam₂ ^ 4) Γ.zone₂ (d.K₂ (d.ξ y)) (d.S₂ (d.ξ y)) e
        (d.C₂.value (insert v (d.before₂ v)) (d.ω₂ y) e) (d.C₂.value (d.before₂ v) (d.ω₂ y) e))

/-- The refinement of a corridor. If it is not tested, or if the random number is large, the digits are
uniform and nothing happens. -/
def opCorridor (e : Edg n) (y : Step n → Fin k → Fin q) : Op (Reg L) q :=
  if (e.1 ∉ d.exc y ∧ tip e ∉ d.exc y) ∧ |d.b₂ y e| ≤ d.ζ₂ then
    ((√(dup d.sc (y (.corridor e))) : ℝ) : ℂ) • extendOp (Γ.second (d.exc y))
      ((d.EA (d.ξ y) e (d.sc (y (.corridor e))) * d.EB (d.ξ y) e (d.sc (y (.corridor e))))ᴴ *
        refineOp (Γ.zone₂ e) (d.K₂ (d.ξ y) e) (d.S₂ (d.ξ y) e) (d.lam₂ ^ 4) d.ζ₂ (d.b₂ y e))
  else ((√d.unif : ℝ) : ℂ) • 1

/-- **The operator of a step** on the registers, for the record `y` of all digits. -/
def op : Step n → (Step n → Fin k → Fin q) → Op (Reg L) q
  | .box₁ v => d.opBox₁ v
  | .disk v => d.opDisk v
  | .box₂ v => d.opBox₂ v
  | .corridor e => d.opCorridor e

variable {y y' : Step n → Fin k → Fin q}

include d in
/-- An opened disk near a corridor. -/
theorem dist_used_zone₂ {v : Vtx n} {e : Edg n} {x : Site L} (hx : x ∈ Γ.zone₂ e) (hv : x ∈ Γ.used v) :
    supDist v e.1 ≤ 2 := supDist_of_common (d.square_used hv) (d.square₂ e x hx)

theorem dist_tip (e : Edg n) : supDist (tip e) e.1 ≤ 1 := by
  rcases e with ⟨v, b⟩
  have h₁ : ∀ a b : ZMod n, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → supDist (v + (a, b)) v ≤ 1 := by
    intro a b ha hb
    simpa using supDist_sub_le (v + (a, b)) ha hb
  cases b
  · exact h₁ 1 0 (.inr rfl) (.inl rfl)
  · exact h₁ 0 1 (.inl rfl) (.inr rfl)

/-- The data at an edge depend only on the replacements at its two ends. -/
theorem congr₂ {ξ ξ' : Vtx n → Fin N₁} {e : Edg n} (h₁ : ξ e.1 = ξ' e.1) (h₂ : ξ (tip e) = ξ' (tip e)) :
    d.K₂ ξ e = d.K₂ ξ' e ∧ d.S₂ ξ e = d.S₂ ξ' e ∧ d.PA ξ e = d.PA ξ' e ∧ d.PB ξ e = d.PB ξ' e := by
  obtain ⟨h₃, h₄, h₅⟩ := d.local₂ ξ ξ' e h₁ h₂
  exact ⟨h₃, by rw [PassData.S₂, PassData.S₂, h₄, h₅], h₄, h₅⟩

/-- What a step of the second pass at a place near the edge `e` knows about this edge. -/
theorem edge_congr {p : Step n} {e : Edg n} (he : supDist e.1 p.loc ≤ D₂) (hs : 1 < p.stage)
    (h : ∀ s ∈ d.reads p, y s = y' s) :
    ((e.1 ∉ d.exc y ∧ tip e ∉ d.exc y) ↔ (e.1 ∉ d.exc y' ∧ tip e ∉ d.exc y')) ∧
      (d.K₂ (d.ξ y) e = d.K₂ (d.ξ y') e ∧ d.S₂ (d.ξ y) e = d.S₂ (d.ξ y') e ∧
        d.PA (d.ξ y) e = d.PA (d.ξ y') e ∧ d.PB (d.ξ y) e = d.PB (d.ξ y') e) ∧
      ∀ x ∈ Γ.zone₂ e, Γ.second (d.exc y) x = Γ.second (d.exc y') x := by
  have ht : supDist (tip e) p.loc ≤ D₂ + 1 := by
    have h₁ := supDist_triangle (tip e) e.1 p.loc
    have h₂ := dist_tip e
    omega
  refine ⟨?_, d.congr₂ (d.ξ_congr (he.trans (by rw [stepReach]; omega)) hs h)
    (d.ξ_congr (ht.trans (by rw [stepReach]; omega)) hs h),
    fun x hx => MeshRegions.second_congr fun v hv => ?_⟩
  · rw [d.mem_exc_congr (he.trans (by omega)) (by omega) h,
      d.mem_exc_congr (ht.trans (by omega)) (by omega) h]
  · refine d.mem_exc_congr ?_ (by omega) h
    have h₁ := supDist_triangle v e.1 p.loc
    have h₂ := d.dist_used_zone₂ hx hv
    omega

theorem supp_EA (ξ : Vtx n → Fin N₁) (e : Edg n) (j : Fin N₂) : SupportedOn (Γ.sideA e) (d.EA ξ e j) ∧
    d.EA ξ e j * (d.EA ξ e j)ᴴ = d.PA ξ e j ∧ IsUnit (d.EA ξ e j) := by
  obtain ⟨h₂, h₃, h₄⟩ := root_spec (d.posDef_PA ξ e j) (d.supp_PA ξ e j)
  refine ⟨h₂.conjTranspose, ?_, h₄.star⟩
  rw [EA, conjTranspose_conjTranspose, h₃]

theorem supp_EB (ξ : Vtx n → Fin N₁) (e : Edg n) (j : Fin N₂) : SupportedOn (Γ.sideB e) (d.EB ξ e j) ∧
    d.EB ξ e j * (d.EB ξ e j)ᴴ = d.PB ξ e j ∧ IsUnit (d.EB ξ e j) := by
  obtain ⟨h₂, h₃, h₄⟩ := root_spec (d.posDef_PB ξ e j) (d.supp_PB ξ e j)
  refine ⟨h₂.conjTranspose, ?_, h₄.star⟩
  rw [EB, conjTranspose_conjTranspose, h₃]

theorem supp_EAB (ξ : Vtx n → Fin N₁) (e : Edg n) (j : Fin N₂) :
    SupportedOn (Γ.zone₂ e) (d.EA ξ e j * d.EB ξ e j) :=
  ((d.supp_EA ξ e j).1.mono (d.sideA_subset e)).mul ((d.supp_EB ξ e j).1.mono (d.sideB_subset e))

theorem supp_ratio₁ (i : Vtx n) (R R' : Finset (Vtx n)) (ω ω' : Vtx n → Fin M₁) :
    SupportedOn (Γ.zone₁ i)
      (ratio (d.lam₁ ^ 4) Γ.zone₁ d.K₁ d.S₁ i (d.C₁.value R ω i) (d.C₁.value R' ω' i)) :=
  supp_ratio d.cut₁ (d.abs_value₁ _ _ _) (d.abs_value₁ _ _ _)

theorem supp_ratio₂ (ξ : Vtx n → Fin N₁) (e : Edg n) (R R' : Finset (Vtx n)) (ω ω' : Vtx n → Fin M₂) :
    SupportedOn (Γ.zone₂ e)
      (ratio (d.lam₂ ^ 4) Γ.zone₂ (d.K₂ ξ) (d.S₂ ξ) e (d.C₂.value R ω e) (d.C₂.value R' ω' e)) :=
  supp_ratio (d.cut₂ ξ) (d.abs_value₂ _ _ _) (d.abs_value₂ _ _ _)

omit [NeZero n] in
theorem stage_box₂ (v : Vtx n) : 1 < (Step.box₂ v).stage := Nat.lt_succ_self 1

omit [NeZero n] in
theorem stage_corridor (e : Edg n) : 1 < (Step.corridor e).stage :=
  (Nat.lt_succ_self 1).trans (Nat.lt_succ_self 2)

theorem opBox₁_congr (v : Vtx n) (h : ∀ s ∈ d.reads (.box₁ v), y s = y' s) :
    d.opBox₁ v y = d.opBox₁ v y' := by
  have hp := h _ (d.self_mem_reads (.box₁ v))
  have hv : d.ω₁ y v = d.ω₁ y' v := congrArg d.s₁ hp
  have key : ∀ i ∈ d.C₁.members v, ∀ v' ∈ insert v (d.before₁ v), i ∈ d.C₁.members v' →
      d.ω₁ y v' = d.ω₁ y' v' := by
    intro i hi v' hv' hi'
    rcases mem_insert.mp hv' with rfl | hv'
    · exact hv
    · refine congrArg d.s₁ (h _ (d.mem_reads.mpr ⟨?_, (d.mem_before₁.mp hv').le⟩))
      exact (d.near₁ hi hi').trans (by rw [stepReach]; omega)
  have e₁ : (cprod (d.C₁.members v) fun i => ratio (d.lam₁ ^ 4) Γ.zone₁ d.K₁ d.S₁ i
      (d.C₁.value (insert v (d.before₁ v)) (d.ω₁ y) i) (d.C₁.value (d.before₁ v) (d.ω₁ y) i)) =
      cprod (d.C₁.members v) fun i => ratio (d.lam₁ ^ 4) Γ.zone₁ d.K₁ d.S₁ i
        (d.C₁.value (insert v (d.before₁ v)) (d.ω₁ y') i) (d.C₁.value (d.before₁ v) (d.ω₁ y') i) := by
    refine cprod_congr fun i hi => ?_
    rw [d.C₁.value_congr (key i hi), d.C₁.value_congr fun v' hv' => key i hi v' (mem_insert_of_mem hv')]
  unfold opBox₁
  rw [e₁, hv, hp]

theorem opDisk_congr (v : Vtx n) (h : ∀ s ∈ d.reads (.disk v), y s = y' s) :
    d.opDisk v y = d.opDisk v y' := by
  have hp := h _ (d.self_mem_reads (.disk v))
  have hb : d.b₁ y v = d.b₁ y' v := d.b₁_congr (p := .disk v) (by
    change supDist v v ≤ _; rw [supDist_self]; exact Nat.zero_le _) (Nat.lt_succ_self 0) h
  have hξ : d.ξ y v = d.ξ y' v := congrArg d.sd hp
  unfold opDisk
  rw [hb, hξ, hp]

theorem opBox₂_congr (v : Vtx n) (h : ∀ s ∈ d.reads (.box₂ v), y s = y' s) :
    d.opBox₂ v y = d.opBox₂ v y' := by
  have hp := h _ (d.self_mem_reads (.box₂ v))
  have hv : d.ω₂ y v = d.ω₂ y' v := congrArg d.s₂ hp
  have key : ∀ i ∈ d.C₂.members v, ∀ v' ∈ insert v (d.before₂ v), i ∈ d.C₂.members v' →
      d.ω₂ y v' = d.ω₂ y' v' := by
    intro i hi v' hv' hi'
    rcases mem_insert.mp hv' with rfl | hv'
    · exact hv
    · refine congrArg d.s₂ (h _ (d.mem_reads.mpr ⟨?_, (d.mem_before₂.mp hv').le⟩))
      exact (d.near₂ hi hi').trans (by rw [stepReach]; omega)
  have hd : ∀ e ∈ d.C₂.members v, supDist e.1 (Step.box₂ v).loc ≤ D₂ := fun e he => by
    rw [supDist_comm]; exact d.C₂.near v e he
  have hE := fun e he => d.edge_congr (p := .box₂ v) (hd e he) (stage_box₂ v) h
  have hJ : ({e ∈ d.C₂.members v | e.1 ∉ d.exc y ∧ tip e ∉ d.exc y} : Finset (Edg n)) =
      {e ∈ d.C₂.members v | e.1 ∉ d.exc y' ∧ tip e ∉ d.exc y'} := filter_congr fun e he => (hE e he).1
  have e₁ : (cprod {e ∈ d.C₂.members v | e.1 ∉ d.exc y' ∧ tip e ∉ d.exc y'} fun e =>
      ratio (d.lam₂ ^ 4) Γ.zone₂ (d.K₂ (d.ξ y)) (d.S₂ (d.ξ y)) e
        (d.C₂.value (insert v (d.before₂ v)) (d.ω₂ y) e) (d.C₂.value (d.before₂ v) (d.ω₂ y) e)) =
      cprod {e ∈ d.C₂.members v | e.1 ∉ d.exc y' ∧ tip e ∉ d.exc y'} fun e =>
        ratio (d.lam₂ ^ 4) Γ.zone₂ (d.K₂ (d.ξ y')) (d.S₂ (d.ξ y')) e
          (d.C₂.value (insert v (d.before₂ v)) (d.ω₂ y') e) (d.C₂.value (d.before₂ v) (d.ω₂ y') e) := by
    refine cprod_congr fun e he => ?_
    have he := (mem_filter.mp he).1
    obtain ⟨h₁, h₂, -⟩ := (hE e he).2.1
    rw [d.C₂.value_congr (key e he), d.C₂.value_congr fun v' hv' => key e he v' (mem_insert_of_mem hv'),
      ratio, ratio, h₁, h₂]
  have e₂ : (extendOp (Γ.second (d.exc y)) (cprod {e ∈ d.C₂.members v | e.1 ∉ d.exc y' ∧ tip e ∉ d.exc y'}
      fun e => ratio (d.lam₂ ^ 4) Γ.zone₂ (d.K₂ (d.ξ y')) (d.S₂ (d.ξ y')) e
        (d.C₂.value (insert v (d.before₂ v)) (d.ω₂ y') e)
        (d.C₂.value (d.before₂ v) (d.ω₂ y') e)) : Op (Reg L) q) =
      extendOp (Γ.second (d.exc y')) (cprod {e ∈ d.C₂.members v | e.1 ∉ d.exc y' ∧ tip e ∉ d.exc y'} fun e =>
        ratio (d.lam₂ ^ 4) Γ.zone₂ (d.K₂ (d.ξ y')) (d.S₂ (d.ξ y')) e
          (d.C₂.value (insert v (d.before₂ v)) (d.ω₂ y') e) (d.C₂.value (d.before₂ v) (d.ω₂ y') e)) := by
    refine BranchVector.extendOp_congr (Z := (d.C₂.members v).biUnion Γ.zone₂) (fun x hx => ?_) ?_
    · obtain ⟨e, he, hx⟩ := mem_biUnion.mp hx
      exact (hE e he).2.2 x hx
    · exact supportedOn_cprod fun e he => (d.supp_ratio₂ _ e _ _ _ _).mono
        (subset_biUnion_of_mem Γ.zone₂ (mem_filter.mp he).1)
  unfold opBox₂
  rw [hJ, e₁, e₂, hv, hp]

theorem opCorridor_congr (e : Edg n) (h : ∀ s ∈ d.reads (.corridor e), y s = y' s) :
    d.opCorridor e y = d.opCorridor e y' := by
  have hp := h _ (d.self_mem_reads (.corridor e))
  have hE := d.edge_congr (p := .corridor e) (e := e) (by
    change supDist e.1 e.1 ≤ _; rw [supDist_self]; exact Nat.zero_le _) (stage_corridor e) h
  have hb : d.b₂ y e = d.b₂ y' e := by
    refine d.C₂.value_congr fun v _ hv => congrArg d.s₂ (h _ (d.mem_reads.mpr ⟨?_, ?_⟩))
    · exact (d.C₂.near v e hv).trans (by rw [stepReach]; omega)
    · exact (d.time_lt_of_stage (p := .box₂ v) (p' := .corridor e) (Nat.lt_succ_self 2)).le
  obtain ⟨h₁, ⟨h₂, h₃, h₄, h₅⟩, h₆⟩ := hE
  unfold opCorridor
  rw [hb, hp]
  by_cases hc : (e.1 ∉ d.exc y' ∧ tip e ∉ d.exc y') ∧ |d.b₂ y' e| ≤ d.ζ₂
  · have e₁ : (extendOp (Γ.second (d.exc y)) ((d.EA (d.ξ y') e (d.sc (y' (.corridor e))) *
        d.EB (d.ξ y') e (d.sc (y' (.corridor e))))ᴴ * refineOp (Γ.zone₂ e) (d.K₂ (d.ξ y') e) (d.S₂ (d.ξ y') e)
          (d.lam₂ ^ 4) d.ζ₂ (d.b₂ y' e)) : Op (Reg L) q) =
        extendOp (Γ.second (d.exc y')) ((d.EA (d.ξ y') e (d.sc (y' (.corridor e))) *
          d.EB (d.ξ y') e (d.sc (y' (.corridor e))))ᴴ * refineOp (Γ.zone₂ e) (d.K₂ (d.ξ y') e)
            (d.S₂ (d.ξ y') e) (d.lam₂ ^ 4) d.ζ₂ (d.b₂ y' e)) :=
      BranchVector.extendOp_congr (Z := Γ.zone₂ e) h₆
        ((d.supp_EAB (d.ξ y') e _).conjTranspose.mul ((d.cut₂ (d.ξ y') e).supp_refineOp d.ζ₂_le hc.2))
    have e₂ : d.EA (d.ξ y) e = d.EA (d.ξ y') e := by
      funext j; rw [EA, EA, h₄]
    have e₃ : d.EB (d.ξ y) e = d.EB (d.ξ y') e := by
      funext j; rw [EB, EB, h₅]
    rw [if_pos hc, if_pos ⟨h₁.mpr hc.1, hc.2⟩, e₂, e₃, h₂, h₃, e₁]
  · rw [if_neg hc, if_neg fun h => hc ⟨h₁.mp h.1, h.2⟩]

/-- **A step depends only on the digits that it reads.** -/
theorem op_congr (p : Step n) (h : ∀ s ∈ d.reads p, y s = y' s) : d.op p y = d.op p y' := by
  rcases p with v | v | v | e
  · exact d.opBox₁_congr v h
  · exact d.opDisk_congr v h
  · exact d.opBox₂_congr v h
  · exact d.opCorridor_congr e h

/-! ### The registers of the operators -/

include d in
theorem dist_zone₂ {e : Edg n} {x : Site L} (hx : x ∈ Γ.zone₂ e) : supDist (Γ.sq x) e.1 ≤ 1 :=
  dist_of_around (d.square₂ _ _ hx)

/-- **A step acts only on its registers.** -/
theorem supp_op (p : Step n) (y : Step n → Fin k → Fin q) : SupportedOn (d.regs Γ p) (d.op p y) := by
  rcases p with v | v | v | e
  · refine ((supportedOn_extendOp (reg 0)
      (supportedOn_cprod (W := (d.C₁.members v).biUnion Γ.zone₁) fun i hi =>
        (d.supp_ratio₁ i _ _ _ _).mono (subset_biUnion_of_mem Γ.zone₁ hi))).mono ?_).smul _
    rintro ⟨x, j⟩ h
    obtain ⟨hx, rfl⟩ := mem_map_reg.mp h
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
    refine (d.mem_regs Γ).mpr ⟨?_, by rw [d.birth_zero Γ]; exact Nat.zero_le _⟩
    have h₁ := dist_of_around (d.square_zone₁ hx)
    have h₂ := d.C₁.near v i hi
    have h₃ := supDist_triangle (Γ.sq x) i v
    rw [supDist_comm i v] at h₃
    simp only [id] at h₂
    change supDist (Γ.sq x) v ≤ _
    rw [stepReach]
    omega
  · change SupportedOn _ (d.opDisk v y)
    rw [opDisk]
    split_ifs with hb
    swap
    · exact (SupportedOn.one _).smul _
    have hr : ∀ {x : Site L},
        x ∈ Γ.zone₁ v ∪ Γ.used v → supDist (Γ.sq x) (Step.disk v).loc ≤ stepReach D₁ D₂ := by
      intro x hx
      refine (dist_of_around ?_ : supDist (Γ.sq x) v ≤ 1).trans (by rw [stepReach]; omega)
      rcases mem_union.mp hx with hx | hx
      · exact d.square_zone₁ hx
      · exact d.square_used hx
    have h₁ : SupportedOn (Γ.zone₁ v ∪ Γ.used v) (d.M v (d.ξ y v) * d.g v) :=
      ((d.supp_M v _).mono subset_union_right).mul ((d.supp_g v).mono subset_union_left)
    refine (((supportedOn_diskRep h₁).mono ?_).mul ((supportedOn_extendOp (reg 0)
      ((d.cut₁ v).supp_refineOp d.ζ₁_le hb)).mono ?_)).smul _
    · rintro ⟨x, j⟩ h
      rcases mem_union.mp h with h | h
      · obtain ⟨hx, ⟨hu, rfl⟩ | ⟨-, rfl⟩⟩ := mem_map_secondOn h
        · exact (d.mem_regs Γ).mpr ⟨hr hx, (d.birth_used hu (by decide)).le⟩
        · exact (d.mem_regs Γ).mpr ⟨hr hx, by rw [d.birth_zero Γ]; exact Nat.zero_le _⟩
      · obtain ⟨hu, hj⟩ := mem_both_reg.mp h
        exact (d.mem_regs Γ).mpr ⟨hr (mem_union_right _ hu), (d.birth_used hu hj).le⟩
    · rintro ⟨x, j⟩ h
      obtain ⟨hx, rfl⟩ := mem_map_reg.mp h
      exact (d.mem_regs Γ).mpr ⟨hr (mem_union_left _ hx), by rw [d.birth_zero Γ]; exact Nat.zero_le _⟩
  · refine ((supportedOn_extendOp _ (supportedOn_cprod (W := (d.C₂.members v).biUnion Γ.zone₂) fun e he =>
      (d.supp_ratio₂ _ e _ _ _ _).mono (subset_biUnion_of_mem Γ.zone₂ (mem_filter.mp he).1))).mono ?_).smul _
    intro w h
    obtain ⟨x, hx, rfl⟩ := mem_map.mp h
    obtain ⟨e, he, hx⟩ := mem_biUnion.mp hx
    refine (d.mem_regs Γ).mpr ⟨?_, d.birth_le Γ (stage_box₂ v) _⟩
    have h₁ := d.dist_zone₂ hx
    have h₂ := d.C₂.near v e he
    have h₃ := supDist_triangle (Γ.sq x) e.1 v
    rw [supDist_comm e.1 v] at h₃
    change supDist (Γ.sq x) v ≤ _
    rw [stepReach]
    omega
  · change SupportedOn _ (d.opCorridor e y)
    rw [opCorridor]
    split_ifs with hc
    swap
    · exact (SupportedOn.one _).smul _
    refine ((supportedOn_extendOp _ ((d.supp_EAB (d.ξ y) e _).conjTranspose.mul
      ((d.cut₂ (d.ξ y) e).supp_refineOp d.ζ₂_le hc.2))).mono ?_).smul _
    intro w h
    obtain ⟨x, hx, rfl⟩ := mem_map.mp h
    refine (d.mem_regs Γ).mpr ⟨?_, d.birth_le Γ (stage_corridor e) _⟩
    refine (d.dist_zone₂ hx).trans ?_
    rw [stepReach]
    omega

/-! ### The steps are isometric -/

theorem iso_box₁ (v : Vtx n) (y : Step n → Fin k → Fin q) :
    ∑ a, (d.opBox₁ v (Function.update y (.box₁ v) a))ᴴ * d.opBox₁ v (Function.update y (.box₁ v) a) = 1 := by
  set F : Fin M₁ → Op (Reg L) q := fun c => (p₁ c : ℂ) • extendOp (reg 0)
    ((cprod (d.C₁.members v) fun i => ratio (d.lam₁ ^ 4) Γ.zone₁ d.K₁ d.S₁ i
      (d.C₁.value (insert v (d.before₁ v)) (Function.update (d.ω₁ y) v c) i)
        (d.C₁.value (d.before₁ v) (d.ω₁ y) i))ᴴ *
      cprod (d.C₁.members v) fun i => ratio (d.lam₁ ^ 4) Γ.zone₁ d.K₁ d.S₁ i
        (d.C₁.value (insert v (d.before₁ v)) (Function.update (d.ω₁ y) v c) i)
        (d.C₁.value (d.before₁ v) (d.ω₁ y) i)) with hF
  have h₁ : ∀ a, (d.opBox₁ v (Function.update y (.box₁ v) a))ᴴ * d.opBox₁ v (Function.update y (.box₁ v) a) =
      (dup d.s₁ a : ℂ) • F (d.s₁ a) := fun a => by
    have e : ∀ i, d.C₁.value (d.before₁ v) (Function.update (d.ω₁ y) v (d.s₁ a)) i =
        d.C₁.value (d.before₁ v) (d.ω₁ y) i := fun i => d.C₁.value_congr fun v' hv' _ => by
      rw [Function.update_of_ne]
      rintro rfl
      exact d.notMem_before₁ _ hv'
    unfold opBox₁
    rw [d.ω₁_update, sqrt_smul_gram (mul_nonneg (d.p₁_pos _).le (dup_pos _ _).le), extendOp_gram,
      Function.update_self, Function.update_self]
    simp only [e]
    rw [hF]
    dsimp only
    rw [smul_smul]
    congr 1
    push_cast
    ring
  rw [sum_congr rfl fun a _ => h₁ a, sum_dup d.surj_s₁ F, hF]
  have h₂ := sum_box_gram (μ := d.lam₁ ^ 4) (Z := Γ.zone₁) (K := d.K₁) (S := d.S₁)
    d.disjoint_zone₁ d.cut₁ (w := p₁)
    (b := fun c i => d.C₁.value (insert v (d.before₁ v)) (Function.update (d.ω₁ y) v c) i)
    (b' := fun i => d.C₁.value (d.before₁ v) (d.ω₁ y) i) (d.C₁.members v) (fun _ _ => d.abs_value₁ _ _ _)
    (fun _ => d.abs_value₁ _ _ _) fun J' _ =>
      d.C₁.sum_value_insert d.lam₁_pos.ne' (d.notMem_before₁ v) (d.ω₁ y) J'
  rw [← map_one (extendOp (reg 0)), ← h₂, map_sum]
  exact sum_congr rfl fun c _ => (map_smul _ _ _).symm

theorem iso_box₂ (v : Vtx n) (y : Step n → Fin k → Fin q) :
    ∑ a, (d.opBox₂ v (Function.update y (.box₂ v) a))ᴴ * d.opBox₂ v (Function.update y (.box₂ v) a) = 1 := by
  set J : Finset (Edg n) := {e ∈ d.C₂.members v | e.1 ∉ d.exc y ∧ tip e ∉ d.exc y} with hJ
  set F : Fin M₂ → Op (Reg L) q := fun c => (p₂ c : ℂ) • extendOp (Γ.second (d.exc y))
    ((cprod J fun i => ratio (d.lam₂ ^ 4) Γ.zone₂ (d.K₂ (d.ξ y)) (d.S₂ (d.ξ y)) i
      (d.C₂.value (insert v (d.before₂ v)) (Function.update (d.ω₂ y) v c) i)
        (d.C₂.value (d.before₂ v) (d.ω₂ y) i))ᴴ *
      cprod J fun i => ratio (d.lam₂ ^ 4) Γ.zone₂ (d.K₂ (d.ξ y)) (d.S₂ (d.ξ y)) i
        (d.C₂.value (insert v (d.before₂ v)) (Function.update (d.ω₂ y) v c) i)
        (d.C₂.value (d.before₂ v) (d.ω₂ y) i)) with hF
  have hs : 0 < (Step.box₂ v).stage := Nat.zero_lt_succ 1
  have h₁ : ∀ a, (d.opBox₂ v (Function.update y (.box₂ v) a))ᴴ * d.opBox₂ v (Function.update y (.box₂ v) a) =
      (dup d.s₂ a : ℂ) • F (d.s₂ a) := fun a => by
    have e : ∀ i, d.C₂.value (d.before₂ v) (Function.update (d.ω₂ y) v (d.s₂ a)) i =
        d.C₂.value (d.before₂ v) (d.ω₂ y) i := fun i => d.C₂.value_congr fun v' hv' _ => by
      rw [Function.update_of_ne]
      rintro rfl
      exact d.notMem_before₂ _ hv'
    unfold opBox₂
    rw [d.ω₂_update, d.exc_update y hs a, d.ξ_update_of_ne y (by simp [Step.stage]) a,
      sqrt_smul_gram (mul_nonneg (d.p₂_pos _).le (dup_pos _ _).le), extendOp_gram, Function.update_self,
      Function.update_self]
    simp only [e]
    rw [hF, ← hJ]
    dsimp only
    rw [smul_smul]
    congr 1
    push_cast
    ring
  rw [sum_congr rfl fun a _ => h₁ a, sum_dup d.surj_s₂ F, hF]
  have h₂ := sum_box_gram (μ := d.lam₂ ^ 4) (Z := Γ.zone₂) (K := d.K₂ (d.ξ y)) (S := d.S₂ (d.ξ y))
    d.disjoint₂ (d.cut₂ (d.ξ y)) (w := p₂)
    (b := fun c i => d.C₂.value (insert v (d.before₂ v)) (Function.update (d.ω₂ y) v c) i)
    (b' := fun i => d.C₂.value (d.before₂ v) (d.ω₂ y) i) J (fun _ _ => d.abs_value₂ _ _ _)
    (fun _ => d.abs_value₂ _ _ _) fun J' _ =>
      d.C₂.sum_value_insert d.lam₂_pos.ne' (d.notMem_before₂ v) (d.ω₂ y) J'
  rw [← map_one (extendOp (Γ.second (d.exc y))), ← h₂, map_sum]
  exact sum_congr rfl fun c _ => (map_smul _ _ _).symm

/-! ### Disks -/

/-- The part of the refinement of a disk that acts on the copy. -/
def F₁ (y : Step n → Fin k → Fin q) (v : Vtx n) : Op (Site L) q :=
  refineOp (Γ.zone₁ v) (d.K₁ v) (d.S₁ v) (d.lam₁ ^ 4) d.ζ₁ (d.b₁ y v)

omit [NeZero q] [NeZero n] in
theorem supp_weight (Γ : MeshRegions L n) (v : Vtx n) (X : Op (Site L) q) :
    SupportedOn (Γ.used v)ᶜ (Transport.ptrace (Γ.used v) X) := by
  rw [Transport.ptrace_apply]
  exact (supportedOn_expect _ _).smul _

/-- The weight of a replacement, by cyclicity. -/
theorem weight_eq (v : Vtx n) (j : Fin N₁) : (d.a v j : ℂ) •
    Transport.ptrace (Γ.used v) (d.M v j * d.g v * (d.M v j * d.g v)ᴴ) = d.term₁ v j := by
  rw [PassData.term₁]
  congr 1
  rw [conjTranspose_mul, Matrix.mul_assoc, Transport.ptrace_mul_comm (d.supp_M v j),
    Transport.ptrace_mul_comm ((d.supp_M v j).conjTranspose.mul (d.supp_M v j))]
  simp only [Matrix.mul_assoc]

/-- The Gram matrix of the refinement of a disk. -/
theorem gram_disk {v : Vtx n} {y : Step n → Fin k → Fin q} (h : |d.b₁ y v| ≤ d.ζ₁) :
    (d.opDisk v y * blankProj (Γ.blanks (.disk v)))ᴴ * (d.opDisk v y * blankProj (Γ.blanks (.disk v))) =
      extendOp (reg 0) ((dup d.sd (y (.disk v)) : ℂ) • ((d.F₁ y v)ᴴ * d.term₁ v (d.ξ y v) * d.F₁ y v)) *
        blankProj (Γ.blanks (.disk v)) := by
  have hw : 0 ≤ d.a v (d.ξ y v) * dup d.sd (y (.disk v)) :=
    mul_nonneg (d.a_pos v _).le (dup_pos _ _).le
  rw [opDisk, if_pos h, MeshRegions.blanks, disk_gram (supp_weight Γ v _) hw, ← weight_eq, F₁]
  congr 2
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  push_cast
  ring

theorem gram_unif (Bl : Finset (Reg L)) : ((((√d.unif : ℝ) : ℂ) • (1 : Op (Reg L) q)) * blankProj Bl)ᴴ *
    ((((√d.unif : ℝ) : ℂ) • (1 : Op (Reg L) q)) * blankProj Bl) = (d.unif : ℂ) • blankProj Bl := by
  rw [Matrix.smul_mul, sqrt_smul_gram d.unif_pos.le, Matrix.one_mul, blankProj_conjTranspose,
    blankProj_mul_self]

theorem iso_disk (v : Vtx n) (y : Step n → Fin k → Fin q) :
    ∑ a, (d.opDisk v (Function.update y (.disk v) a) * blankProj (Γ.blanks (.disk v)))ᴴ *
      (d.opDisk v (Function.update y (.disk v) a) * blankProj (Γ.blanks (.disk v))) =
        blankProj (Γ.blanks (.disk v)) := by
  have hs : 0 < (Step.disk v).stage := Nat.zero_lt_one
  by_cases h : |d.b₁ y v| ≤ d.ζ₁
  · set G : Fin N₁ → Op (Reg L) q := fun x => extendOp (reg 0) ((d.F₁ y v)ᴴ * d.term₁ v x * d.F₁ y v) *
      blankProj (Γ.blanks (.disk v)) with hG
    have h₁ : ∀ a, (d.opDisk v (Function.update y (.disk v) a) * blankProj (Γ.blanks (.disk v)))ᴴ *
        (d.opDisk v (Function.update y (.disk v) a) * blankProj (Γ.blanks (.disk v))) =
        (dup d.sd a : ℂ) • G (d.sd a) := fun a => by
      rw [d.gram_disk (by rwa [d.b₁_update y hs a]), F₁, d.b₁_update y hs a, ← F₁, StepChoices.ξ,
        Function.update_self, map_smul, Matrix.smul_mul]
    rw [sum_congr rfl fun a _ => h₁ a, sum_dup d.surj_sd G, hG, ← Matrix.sum_mul, ← map_sum, ← Matrix.sum_mul,
      ← Matrix.mul_sum, ← PassData.S₁, F₁, (d.cut₁ v).refineOp_gram d.ζ₁_le h, map_one, Matrix.one_mul]
  · have h₁ : ∀ a, d.opDisk v (Function.update y (.disk v) a) = ((√d.unif : ℝ) : ℂ) • 1 := fun a => by
      rw [opDisk, if_neg (by rwa [d.b₁_update y hs a])]
    simp only [h₁, d.gram_unif, d.sum_unif]

/-! ### Corridors -/

/-- The part of the refinement of a corridor without the factors `E₁ E₂`. -/
def F₂ (y : Step n → Fin k → Fin q) (e : Edg n) : Op (Site L) q :=
  refineOp (Γ.zone₂ e) (d.K₂ (d.ξ y) e) (d.S₂ (d.ξ y) e) (d.lam₂ ^ 4) d.ζ₂ (d.b₂ y e)

theorem EAB_gram (ξ : Vtx n → Fin N₁) (e : Edg n) (j : Fin N₂) :
    d.EA ξ e j * d.EB ξ e j * (d.EA ξ e j * d.EB ξ e j)ᴴ = d.PA ξ e j * d.PB ξ e j := by
  obtain ⟨h₁, h₂, -⟩ := d.supp_EA ξ e j
  obtain ⟨h₃, h₄, -⟩ := d.supp_EB ξ e j
  have c := h₁.mul_comm (d.supp_PB ξ e j) (d.disjoint_sides e)
  have c' := (d.supp_PA ξ e j).mul_comm (d.supp_PB ξ e j) (d.disjoint_sides e)
  rw [conjTranspose_mul]
  calc d.EA ξ e j * d.EB ξ e j * ((d.EB ξ e j)ᴴ * (d.EA ξ e j)ᴴ)
      = d.EA ξ e j * (d.EB ξ e j * (d.EB ξ e j)ᴴ) * (d.EA ξ e j)ᴴ := by simp only [Matrix.mul_assoc]
    _ = d.PB ξ e j * (d.EA ξ e j * (d.EA ξ e j)ᴴ) := by rw [h₄, c, Matrix.mul_assoc]
    _ = _ := by rw [h₂, c']

theorem gram_star_mul {m : Type*} [Fintype m] (A F : Matrix m m ℂ) :
    (Aᴴ * F)ᴴ * (Aᴴ * F) = Fᴴ * (A * Aᴴ) * F := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- The Gram matrix of the refinement of a corridor. -/
theorem gram_corridor {e : Edg n} {y : Step n → Fin k → Fin q}
    (h : (e.1 ∉ d.exc y ∧ tip e ∉ d.exc y) ∧ |d.b₂ y e| ≤ d.ζ₂) :
    (d.opCorridor e y)ᴴ * d.opCorridor e y = extendOp (Γ.second (d.exc y))
      ((dup d.sc (y (.corridor e)) : ℂ) • ((d.F₂ y e)ᴴ * (d.PA (d.ξ y) e (d.sc (y (.corridor e))) *
        d.PB (d.ξ y) e (d.sc (y (.corridor e)))) * d.F₂ y e)) := by
  rw [opCorridor, if_pos h, sqrt_smul_gram (dup_pos _ _).le, extendOp_gram, gram_star_mul, d.EAB_gram,
    map_smul, F₂]

theorem iso_corridor (e : Edg n) (y : Step n → Fin k → Fin q) :
    ∑ a, (d.opCorridor e (Function.update y (.corridor e) a))ᴴ *
      d.opCorridor e (Function.update y (.corridor e) a) = 1 := by
  have hs : 0 < (Step.corridor e).stage := Nat.zero_lt_succ 2
  have hb : ∀ a, d.b₂ (Function.update y (.corridor e) a) e = d.b₂ y e := fun a => by
    rw [StepChoices.b₂, d.ω₂_update_of_ne y (by simp [Step.stage]) a, StepChoices.b₂]
  have hξ : ∀ a, d.ξ (Function.update y (.corridor e) a) = d.ξ y := fun a =>
    d.ξ_update_of_ne y (by simp [Step.stage]) a
  by_cases h : (e.1 ∉ d.exc y ∧ tip e ∉ d.exc y) ∧ |d.b₂ y e| ≤ d.ζ₂
  · set G : Fin N₂ → Op (Reg L) q := fun j => extendOp (Γ.second (d.exc y)) ((d.F₂ y e)ᴴ *
      (d.PA (d.ξ y) e j * d.PB (d.ξ y) e j) * d.F₂ y e) with hG
    have h₁ : ∀ a, (d.opCorridor e (Function.update y (.corridor e) a))ᴴ *
        d.opCorridor e (Function.update y (.corridor e) a) = (dup d.sc a : ℂ) • G (d.sc a) := fun a => by
      rw [d.gram_corridor (by rwa [d.exc_update y hs a, hb a]), F₂, d.exc_update y hs a, hb a, hξ a, ← F₂,
        Function.update_self, map_smul]
    rw [sum_congr rfl fun a _ => h₁ a, sum_dup d.surj_sc G, hG, ← map_sum, ← Matrix.sum_mul,
      ← Matrix.mul_sum, ← PassData.S₂, F₂, (d.cut₂ (d.ξ y) e).refineOp_gram d.ζ₂_le h.2, map_one]
  · have h₁ : ∀ a, d.opCorridor e (Function.update y (.corridor e) a) = ((√d.unif : ℝ) : ℂ) • 1 := fun a => by
      rw [opCorridor, if_neg (by rwa [d.exc_update y hs a, hb a])]
    have h₂ := d.gram_unif (∅ : Finset (Reg L))
    rw [blankProj_empty, Matrix.mul_one] at h₂
    simp only [h₁, h₂, d.sum_unif]

/-- **Every step is isometric** on the words that are blank where it needs it. -/
theorem iso_op (p : Step n) (y : Step n → Fin k → Fin q) :
    ∑ a, (d.op p (Function.update y p a) * blankProj (Γ.blanks p))ᴴ *
      (d.op p (Function.update y p a) * blankProj (Γ.blanks p)) = blankProj (Γ.blanks p) := by
  rcases p with v | v | v | e
  · simp only [MeshRegions.blanks, blankProj_empty, Matrix.mul_one]; exact d.iso_box₁ v y
  · exact d.iso_disk v y
  · simp only [MeshRegions.blanks, blankProj_empty, Matrix.mul_one]; exact d.iso_box₂ v y
  · simp only [MeshRegions.blanks, blankProj_empty, Matrix.mul_one]; exact d.iso_corridor e y

/-! ### Lower bounds for the outcomes -/

/-- A term that is at least a multiple of the reference has a weight that is bounded below. -/
theorem refine_ge {V : Type*} [Fintype V] [DecidableEq V] {Z : Finset V} {K S T : Op V q} {μ b ζ : ℝ}
    (h : IsCut Z K S μ) (hζ : ζ ≤ 1 / 2) (hb : |b| ≤ ζ) {t : ℝ} (hT : (t : ℂ) • S ≤ T) :
    (t : ℂ) • (1 : Op V q) ≤ (refineOp Z K S μ ζ b)ᴴ * T * refineOp Z K S μ ζ b := by
  have h₁ := Insertion.conj_le_conj hT (refineOp Z K S μ ζ b)ᴴ
  rwa [conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, h.refineOp_gram hζ hb] at h₁

/-- **The lower bound for the weight of an outcome**, for a lower bound `m` of the laws of the boxes and at
most `nb` positions in a box. -/
def kappa (_ : Design q Γ p₁ p₂ D₁ D₂ k Nc N₁ N₂ t) (m : ℝ) (nb : ℕ) : ℝ :=
  m * (Fintype.card (Fin k → Fin q) : ℝ)⁻¹ * ((1 / 3) ^ nb * t)

variable {m : ℝ} {nb : ℕ}

theorem kappa_eq : d.kappa m nb = m * d.unif * ((1 / 3) ^ nb * t) := rfl

theorem kappa_le_box (hm : 0 < m) {c w : ℝ} (hc : m * d.unif ≤ c) {J : ℕ} (hJ : J ≤ nb)
    (hw : w = c * (1 / 3) ^ J) : d.kappa m nb ≤ w := by
  have ht := d.t_pos
  have h₁ : (0 : ℝ) < m * d.unif := mul_pos hm d.unif_pos
  rw [hw, kappa_eq]
  have h₂ : ((1 / 3 : ℝ)) ^ nb ≤ (1 / 3) ^ J := pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ
  refine mul_le_mul hc ?_ (by positivity) (h₁.le.trans hc)
  calc ((1 / 3 : ℝ)) ^ nb * t ≤ (1 / 3) ^ J * 1 := mul_le_mul h₂ d.t_le ht.le (by positivity)
    _ = _ := mul_one _

theorem kappa_le_refine (hm1 : m ≤ 1) {c : ℝ} (hc : d.unif ≤ c) : d.kappa m nb ≤ c * t := by
  have ht := d.t_pos
  have hu := d.unif_pos
  rw [kappa_eq]
  have h₁ : ((1 / 3 : ℝ)) ^ nb ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine mul_le_mul ((mul_le_of_le_one_left hu.le hm1).trans hc) ?_ (by positivity) (hu.le.trans hc)
  calc ((1 / 3 : ℝ)) ^ nb * t ≤ 1 * t := mul_le_mul_of_nonneg_right h₁ ht.le
    _ = _ := one_mul _

theorem kappa_le_unif (hm1 : m ≤ 1) : d.kappa m nb ≤ d.unif :=
  (d.kappa_le_refine hm1 le_rfl).trans (mul_le_of_le_one_right d.unif_pos.le d.t_le)

theorem lower_box₁ (hm : 0 < m) (hm₁ : ∀ c, m ≤ p₁ c) (v : Vtx n) (hb : #(d.C₁.members v) ≤ nb)
    (y : Step n → Fin k → Fin q) :
    (d.kappa m nb : ℂ) • (1 : Op (Reg L) q) ≤ (d.opBox₁ v y)ᴴ * d.opBox₁ v y := by
  have h₁ := box_gram_ge (μ := d.lam₁ ^ 4) (Z := Γ.zone₁) (K := d.K₁) (S := d.S₁)
    d.disjoint_zone₁ d.cut₁ (b := fun i => d.C₁.value (insert v (d.before₁ v)) (d.ω₁ y) i)
    (b' := fun i => d.C₁.value (d.before₁ v) (d.ω₁ y) i) (d.C₁.members v) (fun _ => d.abs_value₁ _ _ _)
    (fun _ => d.abs_value₁ _ _ _)
  have hw : 0 ≤ p₁ (d.ω₁ y v) * dup d.s₁ (y (.box₁ v)) := mul_nonneg (d.p₁_pos _).le (dup_pos _ _).le
  have h₂ := smul_mono hw (extendOp_mono (reg 0) h₁)
  rw [map_smul, map_one, smul_smul, ← Complex.ofReal_mul] at h₂
  rw [opBox₁, sqrt_smul_gram hw, extendOp_gram]
  refine le_trans (smul_one_mono (d.kappa_le_box hm (c := p₁ (d.ω₁ y v) * dup d.s₁ (y (.box₁ v)))
    ?_ hb rfl)) h₂
  exact mul_le_mul (hm₁ _) (dup_ge _ _) d.unif_pos.le (d.p₁_pos _).le

theorem lower_box₂ (hm : 0 < m) (hm₂ : ∀ c, m ≤ p₂ c) (v : Vtx n) (hb : #(d.C₂.members v) ≤ nb)
    (y : Step n → Fin k → Fin q) :
    (d.kappa m nb : ℂ) • (1 : Op (Reg L) q) ≤ (d.opBox₂ v y)ᴴ * d.opBox₂ v y := by
  have h₁ := box_gram_ge (μ := d.lam₂ ^ 4) (Z := Γ.zone₂) (K := d.K₂ (d.ξ y)) (S := d.S₂ (d.ξ y))
    d.disjoint₂ (d.cut₂ (d.ξ y)) (b := fun i => d.C₂.value (insert v (d.before₂ v)) (d.ω₂ y) i)
    (b' := fun i => d.C₂.value (d.before₂ v) (d.ω₂ y) i)
    {e ∈ d.C₂.members v | e.1 ∉ d.exc y ∧ tip e ∉ d.exc y} (fun _ => d.abs_value₂ _ _ _)
    (fun _ => d.abs_value₂ _ _ _)
  have hw : 0 ≤ p₂ (d.ω₂ y v) * dup d.s₂ (y (.box₂ v)) := mul_nonneg (d.p₂_pos _).le (dup_pos _ _).le
  have h₂ := smul_mono hw (extendOp_mono (Γ.second (d.exc y)) h₁)
  rw [map_smul, map_one, smul_smul, ← Complex.ofReal_mul] at h₂
  rw [opBox₂, sqrt_smul_gram hw, extendOp_gram]
  refine le_trans (smul_one_mono (d.kappa_le_box hm (c := p₂ (d.ω₂ y v) * dup d.s₂ (y (.box₂ v))) ?_
    ((card_le_card (filter_subset _ _)).trans hb) rfl)) h₂
  exact mul_le_mul (hm₂ _) (dup_ge _ _) d.unif_pos.le (d.p₂_pos _).le

theorem lower_disk (hm1 : m ≤ 1) (v : Vtx n) (y : Step n → Fin k → Fin q) :
    (d.kappa m nb : ℂ) • (blankProj (Γ.blanks (.disk v)) : Op (Reg L) q) ≤
      (d.opDisk v y * blankProj (Γ.blanks (.disk v)))ᴴ * (d.opDisk v y * blankProj (Γ.blanks (.disk v))) := by
  by_cases h : |d.b₁ y v| ≤ d.ζ₁
  · rw [d.gram_disk h]
    have h₁ := smul_mono (dup_pos d.sd (y (.disk v))).le (refine_ge (d.cut₁ v) d.ζ₁_le h
      (d.term₁_ge v (d.ξ y v)))
    rw [smul_smul, ← Complex.ofReal_mul] at h₁
    have h₂ := (smul_one_mono (V := Site L) (q := q) (d.kappa_le_refine (nb := nb) hm1
      (dup_ge d.sd (y (.disk v))))).trans h₁
    have h₃ := extendOp_mul_blank_mono (U := Γ.used v) h₂
    rw [map_smul, map_one, Matrix.smul_mul, Matrix.one_mul] at h₃
    exact h₃
  · rw [opDisk, if_neg h, d.gram_unif]
    have h₁ : d.kappa m nb ≤ d.unif := d.kappa_le_unif hm1
    rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
    refine PosSemidef.smul ?_ (Complex.zero_le_real.mpr (sub_nonneg.mpr h₁))
    have h₂ := posSemidef_conjTranspose_mul_self (blankProj (Γ.blanks (.disk v)) : Op (Reg L) q)
    rwa [blankProj_conjTranspose, blankProj_mul_self] at h₂

theorem lower_corridor (hm1 : m ≤ 1) (e : Edg n) (y : Step n → Fin k → Fin q) :
    (d.kappa m nb : ℂ) • (1 : Op (Reg L) q) ≤ (d.opCorridor e y)ᴴ * d.opCorridor e y := by
  by_cases h : (e.1 ∉ d.exc y ∧ tip e ∉ d.exc y) ∧ |d.b₂ y e| ≤ d.ζ₂
  · rw [d.gram_corridor h]
    have h₁ := smul_mono (dup_pos d.sc (y (.corridor e))).le (refine_ge (d.cut₂ (d.ξ y) e) d.ζ₂_le h.2
      (d.term₂_ge (d.ξ y) e (d.sc (y (.corridor e)))))
    rw [smul_smul, ← Complex.ofReal_mul] at h₁
    have h₂ := (smul_one_mono (V := Site L) (q := q) (d.kappa_le_refine (nb := nb) hm1
      (dup_ge d.sc (y (.corridor e))))).trans h₁
    have h₃ := extendOp_mono (Γ.second (d.exc y)) h₂
    rw [map_smul, map_one] at h₃
    exact h₃
  · have h₁ : d.kappa m nb ≤ d.unif := d.kappa_le_unif hm1
    have h₂ := d.gram_unif (∅ : Finset (Reg L))
    rw [blankProj_empty, Matrix.mul_one] at h₂
    rw [opCorridor, if_neg h, h₂]
    exact smul_one_mono h₁

/-- **Every outcome of a step has a weight of at least `kappa`.** -/
theorem lower_op (hm : 0 < m) (hm1 : m ≤ 1) (hm₁ : ∀ c, m ≤ p₁ c) (hm₂ : ∀ c, m ≤ p₂ c)
    (hb₁ : ∀ v, #(d.C₁.members v) ≤ nb) (hb₂ : ∀ v, #(d.C₂.members v) ≤ nb) (p : Step n)
    (y : Step n → Fin k → Fin q) : (d.kappa m nb : ℂ) • (blankProj (Γ.blanks p) : Op (Reg L) q) ≤
      (d.op p y * blankProj (Γ.blanks p))ᴴ * (d.op p y * blankProj (Γ.blanks p)) := by
  rcases p with v | v | v | e
  · simp only [MeshRegions.blanks, blankProj_empty, Matrix.mul_one]; exact d.lower_box₁ hm hm₁ v (hb₁ v) y
  · exact d.lower_disk hm1 v y
  · simp only [MeshRegions.blanks, blankProj_empty, Matrix.mul_one]; exact d.lower_box₂ hm hm₂ v (hb₂ v) y
  · simp only [MeshRegions.blanks, blankProj_empty, Matrix.mul_one]; exact d.lower_corridor hm1 e y

end Design

/-- All registers of the measurement: the registers of the copy, and `k` digits for every step. -/
abbrev Wires (L n k : ℕ) := Reg L ⊕ (Step n × Fin k)

/-- The digits. -/
def flags (L n k : ℕ) [NeZero n] : Finset (Wires L n k) := univ.map Function.Embedding.inr

/-- The positions of the registers. The digits of the steps at the junction `v` stand at the site `x₀ v`. -/
def digitPos {L n : ℕ} (x₀ : Vtx n → Site L) (k : ℕ) : Wires L n k → Site L :=
  Sum.elim Prod.fst fun f => x₀ f.1.loc

/-- The positions of the registers for a first pass. The digits of a step stand at the free site of the disk
at its vertex. -/
def wirePos {L : ℕ} [NeZero L] {q : ℕ} {n : ℕ} [NeZero n] {sq : Site L → Vtx n} {δ₁ Λ₁ η : ℝ} {c₁ ρ : ℕ}
    (D : DiskPass q sq δ₁ Λ₁ c₁ η ρ) (k : ℕ) : Wires L n k → Site L := digitPos D.x₀ k

/-- The diameter of the region of a step, if squares at mesh distance `d` have the distance at most
`(d + 1) r₀`. -/
def stepRadius (D₁ D₂ r₀ : ℕ) : ℕ := (2 * stepReach D₁ D₂ + 3) * r₀

namespace StepChoices

variable {q n : ℕ} [NeZero q] [NeZero n] {M₁ M₂ : ℕ} {p₁ : Fin M₁ → ℝ} {p₂ : Fin M₂ → ℝ}
  {D₁ D₂ k Nc N₁ N₂ : ℕ} (ch : StepChoices q n p₁ p₂ D₁ D₂ k Nc N₁ N₂)

/-! ### The order of the steps -/

/-- The steps of one round. -/
def round (t : ℕ) : List (Step n) := ({p | ch.time p = t} : Finset (Step n)).toList

theorem mem_round {t : ℕ} {p : Step n} : p ∈ ch.round t ↔ ch.time p = t := by simp [round]

/-- The steps of the first `T` rounds, the last round first. -/
def order (T : ℕ) : List (Step n) := ((List.range T).reverse.map ch.round).flatten

theorem order_succ (T : ℕ) : ch.order (T + 1) = ch.round T ++ ch.order T := by
  rw [order, List.range_succ, List.reverse_append]
  rfl

theorem mem_order {T : ℕ} {p : Step n} : p ∈ ch.order T ↔ ch.time p < T := by
  induction T with
  | zero => simp [order]
  | succ T ih =>
    rw [order_succ, List.mem_append, mem_round, ih]
    omega

/-- The list goes back in time, and no step occurs twice. -/
theorem order_pairwise (T : ℕ) : (ch.order T).Pairwise fun p p' => p ≠ p' ∧ ch.time p' ≤ ch.time p := by
  induction T with
  | zero => simp [order]
  | succ T ih =>
    rw [order_succ, List.pairwise_append]
    refine ⟨?_, ih, fun p hp p' hp' => ?_⟩
    · refine (nodup_toList _).imp_of_mem fun {p p'} hp hp' hne => ⟨hne, ?_⟩
      rw [ch.mem_round.mp hp, ch.mem_round.mp hp']
    · have h₁ := ch.mem_round.mp hp
      have h₂ := ch.mem_order.mp hp'
      exact ⟨fun e => by rw [e] at h₁; omega, by omega⟩

end StepChoices

namespace Design

open SeparatedSigns (supDist_comm supDist_triangle)

variable {q : ℕ} [NeZero q] {L n : ℕ} [NeZero L] [NeZero n] {Γ : MeshRegions L n} {M₁ M₂ : ℕ}
  {p₁ : Fin M₁ → ℝ} {p₂ : Fin M₂ → ℝ} {D₁ D₂ k Nc N₁ N₂ : ℕ} {t : ℝ}
  (d : Design q Γ p₁ p₂ D₁ D₂ k Nc N₁ N₂ t)

/-! ### The steps -/

variable {κ : ℝ}

/-- All outcomes of all steps have a weight of at least `κ`. -/
def Lower (κ : ℝ) : Prop := ∀ p y, (κ : ℂ) • (blankProj (Γ.blanks p) : Op (Reg L) q) ≤
  (d.op p y * blankProj (Γ.blanks p))ᴴ * (d.op p y * blankProj (Γ.blanks p))

variable (hκ : d.Lower κ)

/-- **The step `p` of the measurement.** -/
def flagStep (p : Step n) : FlagStep (Wires L n k) q (flags L n k) κ :=
  familyStep p (d.op p) (d.regs Γ p) (Γ.blanks p) (d.reads p) (d.blanks_subset p) (d.self_mem_reads p)
    (d.supp_op p) (fun _ _ h => d.op_congr p h) (d.iso_op p) (hκ p)

theorem flagStep_region (p : Step n) : (d.flagStep hκ p).region = d.region Γ p := rfl

theorem flagStep_blank (p : Step n) : (d.flagStep hκ p).blank = stepSupport k (Γ.blanks p) {p} := rfl

theorem flagStep_digits (p : Step n) : (d.flagStep hκ p).digits = stepSupport k ∅ {p} := rfl

theorem flagStep_X (p : Step n) : (d.flagStep hκ p).X = writeOp p (d.op p) := rfl

/-- The square of the position of a register in the region of a step. -/
theorem dist_digitPos {p : Step n} {w : Wires L n k} (hw : w ∈ d.region Γ p) :
    supDist (Γ.sq (digitPos Γ.x₀ k w)) p.loc ≤ stepReach D₁ D₂ + 1 := by
  rcases w with w | f
  · exact (((d.mem_regs Γ).mp (inl_mem_stepSupport.mp hw)).1).trans (Nat.le_succ _)
  · have h₁ := (d.mem_reads.mp (inr_mem_stepSupport.mp hw)).1
    have h₂ := dist_of_around (d.square_x₀ f.1.loc)
    have h₃ := supDist_triangle (Γ.sq (Γ.x₀ f.1.loc)) f.1.loc p.loc
    change supDist (Γ.sq (Γ.x₀ f.1.loc)) p.loc ≤ _
    omega

/-- **The measurement of Section 4.3 as a local instrument.** -/
def instrument {r₀ : ℕ} (hsq : ∀ x y, Site.dist x y ≤ (supDist (Γ.sq x) (Γ.sq y) + 1) * r₀) :
    Instrument (Wires L n k) q (digitPos Γ.x₀ k) (flags L n k) κ (stepRadius D₁ D₂ r₀) where
  rounds := (List.range (4 * Nc)).reverse.map fun t => (d.round t).map (d.flagStep hκ)
  disjoint := fun l hl => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hl
    refine List.pairwise_map.mpr ((nodup_toList _).imp_of_mem fun {p p'} hp hp' hne => ?_)
    exact d.disjoint_region hne ((d.mem_round.mp hp).trans (d.mem_round.mp hp').symm)
  diam := fun l hl s hs x hx y hy => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hl
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hs
    refine (hsq _ _).trans (Nat.mul_le_mul_right r₀ ?_)
    have h₁ := d.dist_digitPos hx
    have h₂ := d.dist_digitPos hy
    have h₃ := supDist_triangle (Γ.sq (digitPos Γ.x₀ k x)) p.loc (Γ.sq (digitPos Γ.x₀ k y))
    rw [supDist_comm p.loc] at h₃
    omega
  fresh := by
    have h := d.order_pairwise (4 * Nc)
    rw [Fresh, List.pairwise_map]
    have e : ((List.range (4 * Nc)).reverse.map fun t => (d.round t).map (d.flagStep hκ)).flatten =
        (d.order (4 * Nc)).map (d.flagStep hκ) := by
      rw [StepChoices.order, List.map_flatten, List.map_map]; rfl
    rw [e, List.pairwise_map]
    exact h.imp fun {p p'} hp => d.disjoint_blank hp.1 hp.2
  digits_disjoint := by
    have h := d.order_pairwise (4 * Nc)
    have e : ((List.range (4 * Nc)).reverse.map fun t => (d.round t).map (d.flagStep hκ)).flatten =
        (d.order (4 * Nc)).map (d.flagStep hκ) := by
      rw [StepChoices.order, List.map_flatten, List.map_map]; rfl
    rw [e, List.pairwise_map]
    refine h.imp fun {p p'} hp => disjoint_left.mpr ?_
    rintro (w | f) h₁ h₂
    · exact notMem_empty _ (inl_mem_stepSupport.mp h₁)
    · exact hp.1 ((mem_singleton.mp (inr_mem_stepSupport.mp h₁)).symm.trans
        (mem_singleton.mp (inr_mem_stepSupport.mp h₂)))
  cover := fun f hf => by
    obtain ⟨⟨p, a⟩, -, rfl⟩ := mem_map.mp hf
    refine ⟨d.flagStep hκ p, ?_, inr_mem_stepSupport.mpr (mem_singleton_self p)⟩
    refine List.mem_flatten.mpr ⟨(d.round (d.time p)).map (d.flagStep hκ),
      List.mem_map.mpr ⟨d.time p, ?_, rfl⟩, List.mem_map.mpr ⟨p, d.mem_round.mpr rfl, rfl⟩⟩
    rw [List.mem_reverse, List.mem_range]
    exact d.time_lt p

/-! ### Branches -/

/-- The product of the steps of a list. -/
theorem stepProd_map (l : List (Step n)) :
    stepProd (l.map (d.flagStep hκ)) = (l.map fun p => writeOp p (d.op p)).prod := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [List.map_cons, stepProd_cons, ih, List.map_cons, List.prod_cons, flagStep_X]

/-- **The branches**: if the steps of a part of the order are made, the matrix for the record `y` is the
product of the operators for this record. It vanishes unless the digits of the other steps are zero. -/
theorem stepProd_apply {l : List (Step n)} (hl : l.Sublist (d.order (4 * Nc))) (u u' : Word (Reg L) q)
    (y : Step n → Fin k → Fin q) : stepProd (l.map (d.flagStep hκ)) (join u y) (join u' 0) =
      if ∀ s ∉ l, y s = 0 then (l.map fun p => d.op p y).prod u u' else 0 := by
  rw [stepProd_map]
  refine prod_writeOp_apply d.op (((d.order_pairwise (4 * Nc)).sublist hl).imp fun {p p'} hp y a => ?_) u y u'
  refine d.op_congr p' fun s hs => Function.update_of_ne ?_ _ _
  rintro rfl
  obtain ⟨h₁, h₂⟩ := d.mem_reads.mp hs
  have h₃ := d.far_of_time_eq hp.1 (le_antisymm h₂ hp.2)
  omega

/-- **The far steps** of the instrument are those that do not come near the set `X₀`. The bound for the
distance grows from round to round. -/
theorem farPart_eq {pos : Wires L n k → Site L} {r : ℕ} (X₀ : Finset (Site L)) (T : ℕ) :
    farPart pos r X₀ ((List.range T).reverse.map fun t => (d.round t).map (d.flagStep hκ)) =
      ((d.order T).filter fun p => ¬ NearStep pos X₀ ((d.time p + 1) * r) (d.flagStep hκ p)).map
        (d.flagStep hκ) := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have e : (List.range (T + 1)).reverse = T :: (List.range T).reverse := by
      rw [List.range_succ, List.reverse_append]; rfl
    rw [e, List.map_cons, farPart, ih, StepChoices.order_succ, List.filter_append, List.map_append,
      List.length_map, List.length_reverse, List.length_range, List.filter_map]
    congr 2
    refine List.filter_congr fun p hp => ?_
    rw [d.mem_round.mp hp]
    rfl

end Design

end LocalExpectations
