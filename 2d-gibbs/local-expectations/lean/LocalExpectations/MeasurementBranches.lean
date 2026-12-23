import LocalExpectations.MeasurementSteps
import LocalExpectations.Passes

/-!
# The branches of the measurement

For every record `y` of the digits, the product of all steps gives an operator from words on the copy to words
on the registers. This file proves that it is a positive multiple of the adjoint of the operations of a label
pattern. The same holds if some steps are left out.

**The state.** Let `Q` be the set of the steps that have been made. `Design.state y Q` is the operator after
these steps, up to a positive factor. It is a product of the second pass, the replacement of the refined
disks, and the first pass. `Design.step_state` proves that every further step turns `state y Q` into a
positive multiple of `state y (insert p Q)`. The four cases are the boxes, which telescope, and the two
refinements.

**Omitted steps.** A set of steps is `ForwardClosed` if it contains every later step that meets one of its
steps. Then the other steps do not read the digits of the omitted steps, and `Design.branchMat_rest` gives the
operator of the other steps.

**The pattern.** `Design.pattern` is the label pattern of a branch. All its fields are explicit functions of
the digits and of the data. The labelling of the squares is the finest one that is constant at the exceptional
places, `meshLab`. Every other such labelling is coarser, `eq_of_meshLab_eq`, so the bounds for one labelling
hold for this one.

**The near steps.** For a set `X₀` of sites, `StepChoices.nearSteps` contains the steps near `X₀`. They are
the steps that `farPart` leaves out. If `X₀` has at most two elements, the groups of exceptional places are
still small, `Design.smallGroups`. So the sites with the label `S` lie in a fixed ball around the square `S`,
`Design.SmallGroups.mem_home`. The conclusion is `Design.branch_eq_pattern`.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

section Branch
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {n : ℕ} [NeZero n] {k : ℕ}

/-- The word at the start: the letters of `w` on the copy, and zeros elsewhere. -/
def startWord (k : ℕ) (w : Word (Site L) q) : Word (Wires L n k) q :=
  Sum.elim (fun y => if y.2 = 0 then w y.1 else 0) 0

/-- The matrix `⟨z| X |blank⟩` from words on the copy to words on the registers. -/
def branchMat (X : Op (Wires L n k) q) (z : Word (Step n × Fin k) q) :
    Matrix (Word (Reg L) q) (Word (Site L) q) ℂ :=
  X.submatrix (fun u => Sum.elim u z) (startWord k)

variable {sq : Site L → Vtx n} {δ₁ Λ₁ δ₂ Λ₂ η : ℝ} {c₁ c₂ ρ : ℕ} {D : DiskPass q sq δ₁ Λ₁ c₁ η ρ}
  {exc : Finset (Vtx n)} {ξ : ∀ v, D.Ξ v} {C : CorridorPass D δ₂ Λ₂ c₂ exc ξ} {ζ₁ ζ₂ : ℝ}

/-- The operations of a pattern on the copy, without the amplitude. -/
def Pattern.operations (𝒬 : Pattern C ζ₁ ζ₂) : Matrix (Word (Site L) q) (Word (Reg L) q) ℂ :=
  𝒬.firstPass * replacement D exc ξ * extendOp (second D exc) 𝒬.secondPass

theorem Pattern.matrix_eq (𝒬 : Pattern C ζ₁ ζ₂) : 𝒬.matrix = D.A * 𝒬.operations := by
  simp only [Pattern.matrix, Pattern.operations, Matrix.mul_assoc]

end Branch

open LocalMeasurement

/-! ### The places after a set of steps: functions of the choices and of the digits -/

namespace StepChoices

variable {q n : ℕ} [NeZero q] [NeZero n] {M₁ M₂ : ℕ} {p₁ : Fin M₁ → ℝ} {p₂ : Fin M₂ → ℝ}
  {D₁ D₂ k Nc N₁ N₂ : ℕ} (ch : StepChoices q n p₁ p₂ D₁ D₂ k Nc N₁ N₂)
variable (y : Step n → Fin k → Fin q) (Q : Finset (Step n))

/-- The boxes of the first pass in `Q`. -/
def made₁ (Q : Finset (Step n)) : Finset (Vtx n) := {v | .box₁ v ∈ Q}

/-- The boxes of the second pass in `Q`. -/
def made₂ (Q : Finset (Step n)) : Finset (Vtx n) := {v | .box₂ v ∈ Q}

/-- The junctions that have not been refined. -/
def left₁ : Finset (Vtx n) := {v | ¬(.disk v ∈ Q ∧ |ch.b₁ y v| ≤ ch.ζ₁)}

/-- The corridors between refined junctions. -/
def tested₂ : Finset (Edg n) := {e | e.1 ∉ ch.left₁ y Q ∧ tip e ∉ ch.left₁ y Q}

/-- The corridors that have been refined. -/
def good₂ : Finset (Edg n) := {e ∈ ch.tested₂ y Q | .corridor e ∈ Q ∧ |ch.b₂ y e| ≤ ch.ζ₂}

variable {y Q}

theorem mem_made₁ {v : Vtx n} : v ∈ made₁ Q ↔ .box₁ v ∈ Q := mem_filter_univ v

theorem mem_made₂ {v : Vtx n} : v ∈ made₂ Q ↔ .box₂ v ∈ Q := mem_filter_univ v

theorem mem_left₁ {v : Vtx n} : v ∈ ch.left₁ y Q ↔ ¬(.disk v ∈ Q ∧ |ch.b₁ y v| ≤ ch.ζ₁) := mem_filter_univ v

theorem mem_tested₂ {e : Edg n} : e ∈ ch.tested₂ y Q ↔ e.1 ∉ ch.left₁ y Q ∧ tip e ∉ ch.left₁ y Q :=
  mem_filter_univ e

theorem mem_good₂ {e : Edg n} :
    e ∈ ch.good₂ y Q ↔ e ∈ ch.tested₂ y Q ∧ .corridor e ∈ Q ∧ |ch.b₂ y e| ≤ ch.ζ₂ :=
  mem_filter

theorem good₂_subset : ch.good₂ y Q ⊆ ch.tested₂ y Q := filter_subset _ _

end StepChoices

namespace Design

open StepChoices (made₁ made₂ mem_made₁ mem_made₂)

variable {q : ℕ} [NeZero q] {L n : ℕ} [NeZero L] [NeZero n] {Γ : MeshRegions L n} {M₁ M₂ : ℕ}
  {p₁ : Fin M₁ → ℝ} {p₂ : Fin M₂ → ℝ} {D₁ D₂ k Nc N₁ N₂ : ℕ} {t : ℝ}
  (d : Design q Γ p₁ p₂ D₁ D₂ k Nc N₁ N₂ t)

/-! ### The state after a set of steps -/

/-- The amplitudes of the opened disks and the ratios at their cuts. -/
def openedDisks (exc : Finset (Vtx n)) (ξ : Vtx n → Fin N₁) : Op (Site L) q :=
  cprod excᶜ (fun v => d.M v (ξ v)) * cprod excᶜ d.g

/-- **The replacement of the disks off `exc`** on the registers, applied to the letters on the copy. -/
def repl (exc : Finset (Vtx n)) (ξ : Vtx n → Fin N₁) : Matrix (Word (Reg L) q) (Word (Site L) q) ℂ :=
  diskRep (Γ.opened exc) (d.openedDisks exc ξ) * addWord (reg 0) 0

variable (y : Step n → Fin k → Fin q) (Q : Finset (Step n))

/-- The root at the disk `v`. -/
def G₁ (v : Vtx n) (b : ℝ) : Op (Site L) q := root (Γ.zone₁ v) (effect (d.lam₁ ^ 4) (d.K₁ v) (d.S₁ v) b)

/-- The small change at the disk `v`. -/
def H₁ (v : Vtx n) : Gate (Site L) q :=
  congGate (Γ.zone₁ v) (d.S₁ v) (interp (d.lam₁ ^ 4) (d.K₁ v) (d.S₁ v) (d.b₁ y v)) d.ζ₁

/-- The root at the corridor `e`. -/
def G₂ (e : Edg n) (b : ℝ) : Op (Site L) q :=
  root (Γ.zone₂ e) (effect (d.lam₂ ^ 4) (d.K₂ (d.ξ y) e) (d.S₂ (d.ξ y) e) b)

/-- The small change at the corridor `e`. -/
def H₂ (e : Edg n) : Gate (Site L) q :=
  congGate (Γ.zone₂ e) (d.S₂ (d.ξ y) e)
    (interp (d.lam₂ ^ 4) (d.K₂ (d.ξ y) e) (d.S₂ (d.ξ y) e) (d.b₂ y e)) d.ζ₂

/-- The product of the two factors that the digits of the corridor `e` choose. -/
def E₂ (e : Edg n) : Op (Site L) q :=
  d.EA (d.ξ y) e (d.sc (y (.corridor e))) * d.EB (d.ξ y) e (d.sc (y (.corridor e)))

/-- The result of the refinement of the disk `v`, without the replacement. -/
def X₁ (v : Vtx n) : Op (Site L) q := (d.H₁ y v).opᴴ * ((d.K₁ v)⁻¹)ᴴ

/-- The result of the refinement of the corridor `e`. -/
def X₂ (e : Edg n) : Op (Site L) q := (d.E₂ y e)ᴴ * ((d.H₂ y e).opᴴ * ((d.K₂ (d.ξ y) e)⁻¹)ᴴ)

/-- The first pass after the steps in `Q`. -/
def firstOp : Op (Site L) q := cprod (d.left₁ y Q) (fun v => d.G₁ v (d.C₁.value (made₁ Q) (d.ω₁ y) v)) *
  cprod (d.left₁ y Q)ᶜ (d.X₁ y)

/-- The second pass after the steps in `Q`. -/
def secondOp : Op (Site L) q :=
  cprod (d.tested₂ y Q \ d.good₂ y Q) (fun e => d.G₂ y e (d.C₂.value (made₂ Q) (d.ω₂ y) e)) *
    cprod (d.good₂ y Q) (d.X₂ y)

/-- **The state after the steps in `Q`**, as a matrix from words on the copy to words on the registers. -/
def state : Matrix (Word (Reg L) q) (Word (Site L) q) ℂ :=
  extendOp (Γ.second (d.left₁ y Q)) (d.secondOp y Q) * d.repl (d.left₁ y Q) (d.ξ y) * d.firstOp y Q

variable {y Q}

theorem supp_G₁ (v : Vtx n) (R : Finset (Vtx n)) (ω : Vtx n → Fin M₁) :
    SupportedOn (Γ.zone₁ v) (d.G₁ v (d.C₁.value R ω v)) := ((d.cut₁ v).root_spec (d.abs_value₁ _ _ _)).1

theorem supp_X₁ (v : Vtx n) : SupportedOn (Γ.zone₁ v) (d.X₁ y v) := by
  have h := (d.H₁ y v).supp_op
  rw [H₁, congGate_supp] at h
  exact h.conjTranspose.mul (d.cut₁ v).supp_K.inv.conjTranspose

theorem supp_G₂ (e : Edg n) (R : Finset (Vtx n)) (ω : Vtx n → Fin M₂) :
    SupportedOn (Γ.zone₂ e) (d.G₂ y e (d.C₂.value R ω e)) :=
  ((d.cut₂ (d.ξ y) e).root_spec (d.abs_value₂ _ _ _)).1

theorem supp_X₂ (e : Edg n) : SupportedOn (Γ.zone₂ e) (d.X₂ y e) := by
  have h := (d.H₂ y e).supp_op
  rw [H₂, congGate_supp] at h
  exact (d.supp_EAB (d.ξ y) e _).conjTranspose.mul
    (h.conjTranspose.mul (d.cut₂ (d.ξ y) e).supp_K.inv.conjTranspose)

/-- Without disks and corridors nothing is tested. -/
theorem secondOp_eq_one_of_left (h : d.left₁ y Q = univ) : d.secondOp y Q = 1 := by
  have h₁ : d.tested₂ y Q = ∅ := by
    ext e
    simp [d.mem_tested₂, h]
  have h₂ : d.good₂ y Q = ∅ := subset_empty.mp (h₁ ▸ d.good₂_subset)
  rw [secondOp, h₁, h₂, empty_sdiff, cprod_empty, cprod_empty, Matrix.one_mul]

/-- Before the boxes of the second pass its roots are trivial. -/
theorem secondOp_eq_one_of_made (h : ∀ p ∈ Q, p.stage ≤ 1) : d.secondOp y Q = 1 := by
  have h₁ : made₂ Q = ∅ := by
    ext v
    simp only [mem_made₂, notMem_empty, iff_false]
    exact fun hv => absurd (h _ hv) (by simp [Step.stage])
  have h₂ : d.good₂ y Q = ∅ := by
    ext e
    simp only [d.mem_good₂, notMem_empty, iff_false]
    exact fun he => absurd (h _ he.2.1) (by simp [Step.stage])
  rw [secondOp, h₁, h₂, cprod_empty, Matrix.mul_one]
  refine (cprod_congr fun e _ => ?_).trans cprod_one
  rw [d.C₂.value_empty, G₂, (d.cut₂ (d.ξ y) e).effect_self, root_one]

theorem repl_univ (ξ : Vtx n → Fin N₁) : d.repl univ ξ = addWord (reg 0) 0 := by
  have h₁ : Γ.opened univ = ∅ := by simp [MeshRegions.opened]
  have h₂ : d.openedDisks univ ξ = 1 := by
    rw [openedDisks, compl_univ, cprod_empty, cprod_empty, Matrix.one_mul]
  rw [repl, h₁, h₂, diskRep_empty, Matrix.one_mul]

/-- **The start**: before the first step the letters are on the copy. -/
theorem state_empty (y : Step n → Fin k → Fin q) : d.state y ∅ = addWord (reg 0) 0 := by
  have h₁ : d.left₁ y ∅ = univ := by ext v; simp [d.mem_left₁]
  have h₂ : made₁ (∅ : Finset (Step n)) = ∅ := by ext v; simp [mem_made₁]
  rw [state, d.secondOp_eq_one_of_left h₁, map_one, Matrix.one_mul, h₁, d.repl_univ, firstOp, h₁, h₂,
    compl_univ, cprod_empty, Matrix.mul_one, cprod_congr (g := fun _ => 1) fun v _ => ?_, cprod_one,
    Matrix.mul_one]
  rw [d.C₁.value_empty, G₁, (d.cut₁ v).effect_self, root_one]

/-! ### One more step -/

open SeparatedSigns (supDist_comm supDist_triangle)

/-- The step `p` is the next one after the steps in `Q`: all earlier steps near `p` have been made, and no
later one. -/
structure Ready (Q : Finset (Step n)) (p : Step n) : Prop where
  notMem : p ∉ Q
  earlier : ∀ p', d.time p' < d.time p → supDist p'.loc p.loc ≤ stepReach D₁ D₂ → p' ∈ Q
  past : ∀ p' ∈ Q, d.time p' ≤ d.time p

variable {d}

theorem Ready.stage {p : Step n} (h : d.Ready Q p) : ∀ p' ∈ Q, p'.stage ≤ p.stage := fun p' hp' =>
  d.stage_le_of_time (h.past p' hp')

/-- A step near `p` that is in `Q` was made in an earlier round. -/
theorem Ready.lt {p p' : Step n} (h : d.Ready Q p) (hp' : p' ∈ Q)
    (hd : supDist p'.loc p.loc ≤ 2 * stepReach D₁ D₂) : d.time p' < d.time p := by
  refine lt_of_le_of_ne (h.past p' hp') fun e => ?_
  have h₁ := d.far_of_time_eq (p := p') (p' := p) (fun e' => h.notMem (e' ▸ hp')) e
  omega

variable (d)

/-- The state depends on `Q` only through the boxes, the refined disks and the refined corridors. -/
theorem state_congr {Q Q' : Finset (Step n)} (h₁ : d.left₁ y Q = d.left₁ y Q') (h₂ : made₁ Q = made₁ Q')
    (h₃ : made₂ Q = made₂ Q') (h₄ : d.good₂ y Q = d.good₂ y Q') : d.state y Q = d.state y Q' := by
  have h₅ : d.tested₂ y Q = d.tested₂ y Q' := by
    ext e; rw [d.mem_tested₂, d.mem_tested₂, h₁]
  rw [state, state, secondOp, secondOp, firstOp, firstOp, h₁, h₂, h₃, h₄, h₅]

theorem left₁_insert {p : Step n} (hp : p.stage ≠ 1) : d.left₁ y (insert p Q) = d.left₁ y Q := by
  ext v
  rw [d.mem_left₁, d.mem_left₁, mem_insert]
  have h : (.disk v : Step n) ≠ p := by rintro rfl; exact hp rfl
  simp [h]

theorem made₁_insert {p : Step n} (hp : p.stage ≠ 0) : made₁ (insert p Q) = made₁ Q := by
  ext v
  rw [mem_made₁, mem_made₁, mem_insert]
  have h : (.box₁ v : Step n) ≠ p := by rintro rfl; exact hp rfl
  simp [h]

theorem made₂_insert {p : Step n} (hp : p.stage ≠ 2) : made₂ (insert p Q) = made₂ Q := by
  ext v
  rw [mem_made₂, mem_made₂, mem_insert]
  have h : (.box₂ v : Step n) ≠ p := by rintro rfl; exact hp rfl
  simp [h]

/-- **A box of the first pass.** -/
theorem step_box₁ {v : Vtx n} (h : d.Ready Q (.box₁ v)) : d.opBox₁ v y * d.state y Q =
    ((√(p₁ (d.ω₁ y v) * dup d.s₁ (y (.box₁ v))) : ℝ) : ℂ) • d.state y (insert (.box₁ v) Q) := by
  have hs := h.stage
  have hl : d.left₁ y Q = univ := by
    ext v'
    simp only [d.mem_left₁, mem_univ, iff_true]
    exact fun h' => absurd (hs _ h'.1) (by simp [Step.stage])
  have hl' : d.left₁ y (insert (.box₁ v) Q) = univ := by rw [d.left₁_insert (by simp [Step.stage]), hl]
  have hm : made₁ (insert (.box₁ v) Q) = insert v (made₁ Q) := by
    ext v'
    rw [mem_made₁, mem_insert, mem_insert, mem_made₁, Step.box₁.injEq]
  -- the numbers before and after the step
  have key : ∀ i ∈ d.C₁.members v, ∀ v', i ∈ d.C₁.members v' → (v' ∈ d.before₁ v ↔ v' ∈ made₁ Q) := by
    intro i hi v' hi'
    have hd := d.near₁ hi hi'
    rw [d.mem_before₁, mem_made₁]
    exact ⟨fun ht => h.earlier _ ht (hd.trans (by rw [stepReach]; omega)),
      fun hQ => h.lt hQ (hd.trans (by rw [stepReach]; omega))⟩
  set A : Op (Site L) q := cprod (d.C₁.members v) fun i => ratio (d.lam₁ ^ 4) Γ.zone₁ d.K₁ d.S₁ i
    (d.C₁.value (insert v (made₁ Q)) (d.ω₁ y) i) (d.C₁.value (made₁ Q) (d.ω₁ y) i) with hA
  have e₁ : (cprod (d.C₁.members v) fun i => ratio (d.lam₁ ^ 4) Γ.zone₁ d.K₁ d.S₁ i
      (d.C₁.value (insert v (d.before₁ v)) (d.ω₁ y) i) (d.C₁.value (d.before₁ v) (d.ω₁ y) i)) = A := by
    refine cprod_congr fun i hi => ?_
    rw [value_set_congr d.C₁ (R := d.before₁ v) (key i hi), value_set_congr d.C₁ (R := insert v (d.before₁ v))
      (R' := insert v (made₁ Q)) fun v' hv' => by rw [mem_insert, mem_insert, key i hi v' hv']]
  have e₂ := ratio_mul_roots (μ := d.lam₁ ^ 4) (Z := Γ.zone₁) (K := d.K₁) (S := d.S₁)
    d.disjoint_zone₁ d.cut₁ (b := fun i => d.C₁.value (insert v (made₁ Q)) (d.ω₁ y) i)
    (b' := fun i => d.C₁.value (made₁ Q) (d.ω₁ y) i) (fun _ => d.abs_value₁ _ _ _)
    (fun _ => d.abs_value₁ _ _ _) (J := d.C₁.members v) (s := univ) (subset_univ _)
    fun i _ hi => d.C₁.value_insert_of_notMem hi _
  have e₄ : A * d.firstOp y Q = d.firstOp y (insert (.box₁ v) Q) := by
    rw [firstOp, firstOp, hl, hl', hm, compl_univ, cprod_empty, Matrix.mul_one, Matrix.mul_one]
    exact e₂
  rw [state, state, d.secondOp_eq_one_of_left hl, d.secondOp_eq_one_of_left hl', hl, hl', map_one,
    Matrix.one_mul, repl_univ, opBox₁, e₁, ← e₄, Matrix.smul_mul, ← Matrix.mul_assoc, extendOp_mul_addWord,
    Matrix.mul_assoc]

/-- What the steps of the second pass know about the disks near them. -/
theorem Ready.exc_iff {p : Step n} (h : d.Ready Q p) (hs : 1 < p.stage) {u : Vtx n}
    (hu : supDist u p.loc ≤ stepReach D₁ D₂) : u ∈ d.exc y ↔ u ∈ d.left₁ y Q := by
  have h₁ : (.disk u : Step n) ∈ Q := h.earlier _ (d.time_lt_of_stage (p := .disk u) hs) hu
  rw [d.mem_exc, d.mem_left₁, ← not_le]
  simp [h₁]

/-- The edge `e` is near the step `p` of the second pass. -/
theorem Ready.edge {p : Step n} (h : d.Ready Q p) (hs : 1 < p.stage) {e : Edg n}
    (he : supDist e.1 p.loc ≤ D₂) :
    ((e.1 ∉ d.exc y ∧ tip e ∉ d.exc y) ↔ e ∈ d.tested₂ y Q) ∧
      ∀ x ∈ Γ.zone₂ e, Γ.second (d.exc y) x = Γ.second (d.left₁ y Q) x := by
  have ht : supDist (tip e) p.loc ≤ D₂ + 1 := by
    have h₁ := supDist_triangle (tip e) e.1 p.loc
    have h₂ := dist_tip e
    omega
  refine ⟨?_, fun x hx => MeshRegions.second_congr fun u hu => h.exc_iff d hs ?_⟩
  · rw [d.mem_tested₂, h.exc_iff d hs (he.trans (by rw [stepReach]; omega)),
      h.exc_iff d hs (ht.trans (by rw [stepReach]; omega))]
  · have h₁ := supDist_triangle u e.1 p.loc
    have h₂ := d.dist_used_zone₂ hx hu
    rw [stepReach]
    omega

/-- **A box of the second pass.** -/
theorem step_box₂ {v : Vtx n} (h : d.Ready Q (.box₂ v)) : d.opBox₂ v y * d.state y Q =
    ((√(p₂ (d.ω₂ y v) * dup d.s₂ (y (.box₂ v))) : ℝ) : ℂ) • d.state y (insert (.box₂ v) Q) := by
  have hs := h.stage
  have hl : d.left₁ y (insert (.box₂ v) Q) = d.left₁ y Q := d.left₁_insert (by simp [Step.stage])
  have hm₁ : made₁ (insert (.box₂ v) Q) = made₁ Q := made₁_insert (by simp [Step.stage])
  have hm : made₂ (insert (.box₂ v) Q) = insert v (made₂ Q) := by
    ext v'
    rw [mem_made₂, mem_insert, mem_insert, mem_made₂, Step.box₂.injEq]
  have ht : d.tested₂ y (insert (.box₂ v) Q) = d.tested₂ y Q := by
    ext e; rw [d.mem_tested₂, d.mem_tested₂, hl]
  have hg : ∀ Q' : Finset (Step n), (∀ p ∈ Q', p.stage ≤ 2) → d.good₂ y Q' = ∅ := fun Q' hQ' => by
    ext e
    simp only [d.mem_good₂, notMem_empty, iff_false]
    exact fun he => absurd (hQ' _ he.2.1) (by simp [Step.stage])
  have hg₁ : d.good₂ y Q = ∅ := hg Q hs
  have hg₂ : d.good₂ y (insert (.box₂ v) Q) = ∅ := hg _ fun p hp => by
    rcases mem_insert.mp hp with rfl | hp
    exacts [le_rfl, hs p hp]
  have hd : ∀ e ∈ d.C₂.members v, supDist e.1 (Step.box₂ v).loc ≤ D₂ := fun e he => by
    rw [supDist_comm]; exact d.C₂.near v e he
  have hE := fun e he => h.edge d (stage_box₂ v) (y := y) (hd e he)
  -- the numbers before and after the step
  have key : ∀ e ∈ d.C₂.members v, ∀ v', e ∈ d.C₂.members v' → (v' ∈ d.before₂ v ↔ v' ∈ made₂ Q) := by
    intro e he v' he'
    have hd := d.near₂ he he'
    rw [d.mem_before₂, mem_made₂]
    exact ⟨fun ht => h.earlier _ ht (hd.trans (by rw [stepReach]; omega)),
      fun hQ => h.lt hQ (hd.trans (by rw [stepReach]; omega))⟩
  set J : Finset (Edg n) := {e ∈ d.C₂.members v | e ∈ d.tested₂ y Q} with hJ
  have hJ' : ({e ∈ d.C₂.members v | e.1 ∉ d.exc y ∧ tip e ∉ d.exc y} : Finset (Edg n)) = J :=
    filter_congr fun e he => (hE e he).1
  set A : Op (Site L) q := cprod J fun e => ratio (d.lam₂ ^ 4) Γ.zone₂ (d.K₂ (d.ξ y)) (d.S₂ (d.ξ y)) e
    (d.C₂.value (insert v (made₂ Q)) (d.ω₂ y) e) (d.C₂.value (made₂ Q) (d.ω₂ y) e) with hA
  have e₁ : (cprod J fun e => ratio (d.lam₂ ^ 4) Γ.zone₂ (d.K₂ (d.ξ y)) (d.S₂ (d.ξ y)) e
      (d.C₂.value (insert v (d.before₂ v)) (d.ω₂ y) e) (d.C₂.value (d.before₂ v) (d.ω₂ y) e)) = A := by
    refine cprod_congr fun e he => ?_
    have he := (mem_filter.mp he).1
    rw [value_set_congr d.C₂ (R := d.before₂ v) (key e he), value_set_congr d.C₂ (R := insert v (d.before₂ v))
      (R' := insert v (made₂ Q)) fun v' hv' => by rw [mem_insert, mem_insert, key e he v' hv']]
  have e₂ : (extendOp (Γ.second (d.exc y)) A : Op (Reg L) q) = extendOp (Γ.second (d.left₁ y Q)) A := by
    refine BranchVector.extendOp_congr (Z := (d.C₂.members v).biUnion Γ.zone₂) (fun x hx => ?_) ?_
    · obtain ⟨e, he, hx⟩ := mem_biUnion.mp hx
      exact (hE e he).2 x hx
    · exact supportedOn_cprod fun e he => (d.supp_ratio₂ _ e _ _ _ _).mono
        (subset_biUnion_of_mem Γ.zone₂ (mem_filter.mp he).1)
  have e₃ := ratio_mul_roots (μ := d.lam₂ ^ 4) (Z := Γ.zone₂) (K := d.K₂ (d.ξ y)) (S := d.S₂ (d.ξ y))
    d.disjoint₂ (d.cut₂ (d.ξ y)) (b := fun e => d.C₂.value (insert v (made₂ Q)) (d.ω₂ y) e)
    (b' := fun e => d.C₂.value (made₂ Q) (d.ω₂ y) e) (fun _ => d.abs_value₂ _ _ _)
    (fun _ => d.abs_value₂ _ _ _) (J := J) (s := d.tested₂ y Q) (fun e he => (mem_filter.mp he).2)
    fun e he hi => d.C₂.value_insert_of_notMem (fun h' => hi (mem_filter.mpr ⟨h', he⟩)) _
  have e₄ : A * d.secondOp y Q = d.secondOp y (insert (.box₂ v) Q) := by
    rw [secondOp, secondOp, hg₁, hg₂, ht, hm, sdiff_empty, cprod_empty, Matrix.mul_one, Matrix.mul_one]
    exact e₃
  rw [state, state, opBox₂, hJ', e₁, e₂, hl, firstOp, firstOp, hl, hm₁, ← e₄, map_mul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

/-! #### The disks -/

/-- All sites of the disks off `exc`. -/
def regions (Γ : MeshRegions L n) (exc : Finset (Vtx n)) : Finset (Site L) :=
  excᶜ.biUnion fun v => Γ.zone₁ v ∪ Γ.used v

omit [NeZero L] in
theorem opened_subset (exc : Finset (Vtx n)) : Γ.opened exc ⊆ regions Γ exc :=
  biUnion_mono fun _ _ => subset_union_right

theorem supp_openedDisks (exc : Finset (Vtx n)) (ξ : Vtx n → Fin N₁) :
    SupportedOn (regions Γ exc) (d.openedDisks exc ξ) :=
  (supportedOn_cprod fun v hv => (d.supp_M v _).mono (subset_union_right.trans
    (subset_biUnion_of_mem (fun v => Γ.zone₁ v ∪ Γ.used v) hv))).mul
    (supportedOn_cprod fun v hv => (d.supp_g v).mono (subset_union_left.trans
      (subset_biUnion_of_mem (fun v => Γ.zone₁ v ∪ Γ.used v) hv)))

include d in
theorem disjoint_regions {exc : Finset (Vtx n)} {v : Vtx n} (hv : v ∈ exc) :
    Disjoint (Γ.zone₁ v ∪ Γ.used v) (regions Γ exc) := (disjoint_biUnion_right _ _ _).mpr fun v' hv' =>
  d.disjoint₁ v v' fun e => mem_compl.mp hv' (e ▸ hv)

/-- **One more disk is opened.** -/
theorem repl_erase {exc : Finset (Vtx n)} {v : Vtx n} (hv : v ∈ exc) (ξ : Vtx n → Fin N₁) :
    d.repl (exc.erase v) ξ = diskRep (Γ.used v) (d.M v (ξ v) * d.g v) * d.repl exc ξ := by
  have hvc : v ∉ excᶜ := fun h => mem_compl.mp h hv
  have hc : (exc.erase v)ᶜ = insert v excᶜ := compl_erase
  have hM : ∀ v', SupportedOn (Γ.zone₁ v' ∪ Γ.used v') (d.M v' (ξ v')) := fun v' =>
    (d.supp_M v' _).mono subset_union_right
  have hg : ∀ v', SupportedOn (Γ.zone₁ v' ∪ Γ.used v') (d.g v') := fun v' =>
    (d.supp_g v').mono subset_union_left
  have hdr := d.disjoint₁
  have e₁ : Γ.opened (exc.erase v) = Γ.used v ∪ Γ.opened exc := by
    rw [MeshRegions.opened, hc, biUnion_insert, MeshRegions.opened]
  have e₂ : d.openedDisks (exc.erase v) ξ = d.M v (ξ v) * d.g v * d.openedDisks exc ξ := by
    have c : Commute (d.g v) (cprod excᶜ fun v => d.M v (ξ v)) := commute_cprod fun v' hv' =>
      commute_of_supp hdr hg hM v v' fun e => hvc (e ▸ hv')
    rw [openedDisks, openedDisks, hc, cprod_insert hvc (commute_of_supp hdr hM hM),
      cprod_insert hvc (commute_of_supp hdr hg hg)]
    calc d.M v (ξ v) * cprod excᶜ (fun v => d.M v (ξ v)) * (d.g v * cprod excᶜ d.g)
        = d.M v (ξ v) * (cprod excᶜ (fun v => d.M v (ξ v)) * d.g v) * cprod excᶜ d.g := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [← c.eq]; simp only [Matrix.mul_assoc]
  rw [repl, repl, e₁, e₂, diskRep_union subset_union_right (opened_subset exc) (d.disjoint_regions hv)
    ((hM v).mul (hg v)) (d.supp_openedDisks exc ξ), Matrix.mul_assoc]

/-- The replacement of other disks does not touch the copy at the disk `v`. -/
theorem copy_mul_repl {exc : Finset (Vtx n)} {v : Vtx n} (hv : v ∈ exc) (ξ : Vtx n → Fin N₁)
    {F : Op (Site L) q} (hF : SupportedOn (Γ.zone₁ v) F) :
    extendOp (reg 0) F * d.repl exc ξ = d.repl exc ξ * F := by
  rw [repl, ← Matrix.mul_assoc, copy_mul_diskRep (opened_subset exc) (d.supp_openedDisks exc ξ) hF
    ((d.disjoint_regions hv).mono_left subset_union_left), Matrix.mul_assoc, extendOp_mul_addWord,
    Matrix.mul_assoc]

/-- **The refinement of a disk.** -/
theorem step_disk {v : Vtx n} (h : d.Ready Q (.disk v)) (hb : |d.b₁ y v| ≤ d.ζ₁) :
    d.opDisk v y * d.state y Q =
      ((√(d.a v (d.ξ y v) * dup d.sd (y (.disk v))) : ℝ) : ℂ) • d.state y (insert (.disk v) Q) := by
  have hs := h.stage
  have hs' : ∀ p ∈ insert (.disk v) Q, p.stage ≤ 1 := fun p hp => by
    rcases mem_insert.mp hp with rfl | hp
    exacts [le_rfl, hs p hp]
  have hv : v ∈ d.left₁ y Q := d.mem_left₁.mpr fun h' => h.notMem h'.1
  have hl : d.left₁ y (insert (.disk v) Q) = (d.left₁ y Q).erase v := by
    ext v'
    rw [mem_erase, d.mem_left₁, d.mem_left₁, mem_insert, Step.disk.injEq]
    by_cases hvv : v' = v
    · subst hvv; simp [hb]
    · simp [hvv]
  have hm : made₁ (insert (.disk v) Q) = made₁ Q := made₁_insert (by simp [Step.stage])
  -- the number at `v` is known
  have hval : d.C₁.value (made₁ Q) (d.ω₁ y) v = d.b₁ y v := by
    refine value_set_congr d.C₁ (fun v' hv' => ?_) _
    simp only [mem_univ, iff_true, mem_made₁]
    refine h.earlier _ (d.time_lt_of_stage (p := .box₁ v') (p' := .disk v) Nat.zero_lt_one) ?_
    exact (d.C₁.near v' v hv').trans (by rw [stepReach]; omega)
  have hF : SupportedOn (Γ.zone₁ v) (d.F₁ y v) := (d.cut₁ v).supp_refineOp d.ζ₁_le hb
  have e₁ : d.F₁ y v * d.firstOp y Q = d.firstOp y (insert (.disk v) Q) := by
    rw [firstOp, firstOp, hl, hm, compl_erase]
    refine cprod_move (Z := Γ.zone₁) d.disjoint_zone₁ (fun v => d.supp_G₁ v _ _) (fun v => d.supp_X₁ v) hv
      (fun h' => mem_compl.mp h' hv) ?_
    rw [hval]
    exact (d.cut₁ v).refineOp_mul_root d.ζ₁_le hb
  rw [state, state, d.secondOp_eq_one_of_made hs, d.secondOp_eq_one_of_made hs', map_one, map_one,
    Matrix.one_mul, Matrix.one_mul, opDisk, if_pos hb, hl, d.repl_erase hv, ← e₁, Matrix.smul_mul]
  congr 1
  change diskRep _ _ * extendOp (reg 0) (d.F₁ y v) * _ = _
  calc diskRep (Γ.used v) (d.M v (d.ξ y v) * d.g v) * extendOp (reg 0) (d.F₁ y v) *
        (d.repl (d.left₁ y Q) (d.ξ y) * d.firstOp y Q)
      = diskRep (Γ.used v) (d.M v (d.ξ y v) * d.g v) *
          (extendOp (reg 0) (d.F₁ y v) * d.repl (d.left₁ y Q) (d.ξ y)) * d.firstOp y Q := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [d.copy_mul_repl hv _ hF]; simp only [Matrix.mul_assoc]

theorem step_disk_bad {v : Vtx n} (hb : ¬ |d.b₁ y v| ≤ d.ζ₁) : d.opDisk v y * d.state y Q =
    ((√d.unif : ℝ) : ℂ) • d.state y (insert (.disk v) Q) := by
  have hl : d.left₁ y (insert (.disk v) Q) = d.left₁ y Q := by
    ext v'
    rw [d.mem_left₁, d.mem_left₁, mem_insert, Step.disk.injEq]
    by_cases hvv : v' = v
    · subst hvv; simp [hb]
    · simp [hvv]
  have hg : d.good₂ y (insert (.disk v) Q) = d.good₂ y Q := by
    ext e
    rw [d.mem_good₂, d.mem_good₂, d.mem_tested₂, d.mem_tested₂, hl, mem_insert]
    simp
  rw [opDisk, if_neg hb, Matrix.smul_mul, Matrix.one_mul, d.state_congr hl
    (made₁_insert (by simp [Step.stage])) (made₂_insert (by simp [Step.stage])) hg]

/-! #### The corridors -/

/-- **The refinement of a corridor.** -/
theorem step_corridor {e : Edg n} (h : d.Ready Q (.corridor e))
    (hc : (e.1 ∉ d.exc y ∧ tip e ∉ d.exc y) ∧ |d.b₂ y e| ≤ d.ζ₂) : d.opCorridor e y * d.state y Q =
      ((√(dup d.sc (y (.corridor e))) : ℝ) : ℂ) • d.state y (insert (.corridor e) Q) := by
  have hl : d.left₁ y (insert (.corridor e) Q) = d.left₁ y Q := d.left₁_insert (by simp [Step.stage])
  have hm₁ : made₁ (insert (.corridor e) Q) = made₁ Q := made₁_insert (by simp [Step.stage])
  have hm₂ : made₂ (insert (.corridor e) Q) = made₂ Q := made₂_insert (by simp [Step.stage])
  have hE := h.edge d (stage_corridor e) (y := y) (e := e) (by
    change supDist e.1 e.1 ≤ _; rw [supDist_self]; exact Nat.zero_le _)
  have ht : e ∈ d.tested₂ y Q := hE.1.mp hc.1
  have htQ : d.tested₂ y (insert (.corridor e) Q) = d.tested₂ y Q := by
    ext e'; rw [d.mem_tested₂, d.mem_tested₂, hl]
  have hg : e ∉ d.good₂ y Q := fun h' => h.notMem (d.mem_good₂.mp h').2.1
  have hgi : d.good₂ y (insert (.corridor e) Q) = insert e (d.good₂ y Q) := by
    ext e'
    rw [mem_insert, d.mem_good₂, d.mem_good₂, htQ, mem_insert, Step.corridor.injEq]
    by_cases hee : e' = e
    · subst hee; simp [ht, hc.2]
    · simp [hee]
  have hval : d.C₂.value (made₂ Q) (d.ω₂ y) e = d.b₂ y e := by
    refine value_set_congr d.C₂ (fun v hv => ?_) _
    simp only [mem_univ, iff_true, mem_made₂]
    refine h.earlier _ (d.time_lt_of_stage (p := .box₂ v) (p' := .corridor e) (Nat.lt_succ_self 2)) ?_
    exact (d.C₂.near v e hv).trans (by rw [stepReach]; omega)
  have hF := (d.cut₂ (d.ξ y) e).supp_refineOp d.ζ₂_le hc.2
  have e₁ : ((d.E₂ y e)ᴴ * d.F₂ y e) * d.secondOp y Q = d.secondOp y (insert (.corridor e) Q) := by
    rw [secondOp, secondOp, htQ, hgi, hm₂, sdiff_insert]
    refine cprod_move (Z := Γ.zone₂) d.disjoint₂ (fun e => d.supp_G₂ e _ _) (fun e => d.supp_X₂ e)
      (mem_sdiff.mpr ⟨ht, hg⟩) hg ?_
    rw [hval, Matrix.mul_assoc]
    exact congrArg _ ((d.cut₂ (d.ξ y) e).refineOp_mul_root d.ζ₂_le hc.2)
  have e₂ : (extendOp (Γ.second (d.exc y)) ((d.E₂ y e)ᴴ * d.F₂ y e) : Op (Reg L) q) =
      extendOp (Γ.second (d.left₁ y Q)) ((d.E₂ y e)ᴴ * d.F₂ y e) :=
    BranchVector.extendOp_congr hE.2 ((d.supp_EAB (d.ξ y) e _).conjTranspose.mul hF)
  have e₃ : d.opCorridor e y = ((√(dup d.sc (y (.corridor e))) : ℝ) : ℂ) •
      extendOp (Γ.second (d.exc y)) ((d.E₂ y e)ᴴ * d.F₂ y e) := by rw [opCorridor, if_pos hc]; rfl
  rw [e₃, e₂, state, state, hl, firstOp, firstOp, hl, hm₁, ← e₁, map_mul _ ((d.E₂ y e)ᴴ * d.F₂ y e),
    Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

theorem step_corridor_bad {e : Edg n} (h : d.Ready Q (.corridor e))
    (hc : ¬((e.1 ∉ d.exc y ∧ tip e ∉ d.exc y) ∧ |d.b₂ y e| ≤ d.ζ₂)) : d.opCorridor e y * d.state y Q =
      ((√d.unif : ℝ) : ℂ) • d.state y (insert (.corridor e) Q) := by
  have hl : d.left₁ y (insert (.corridor e) Q) = d.left₁ y Q := d.left₁_insert (by simp [Step.stage])
  have hE := h.edge d (stage_corridor e) (y := y) (e := e) (by
    change supDist e.1 e.1 ≤ _; rw [supDist_self]; exact Nat.zero_le _)
  have htQ : d.tested₂ y (insert (.corridor e) Q) = d.tested₂ y Q := by
    ext e'; rw [d.mem_tested₂, d.mem_tested₂, hl]
  have hg : d.good₂ y (insert (.corridor e) Q) = d.good₂ y Q := by
    ext e'
    rw [d.mem_good₂, d.mem_good₂, htQ, mem_insert, Step.corridor.injEq]
    by_cases hee : e' = e
    · subst hee
      refine ⟨fun h' => absurd ⟨hE.1.mpr h'.1, h'.2.2⟩ hc, fun h' => absurd ⟨hE.1.mpr h'.1, h'.2.2⟩ hc⟩
    · simp [hee]
  rw [opCorridor, if_neg hc, Matrix.smul_mul, Matrix.one_mul, d.state_congr hl
    (made₁_insert (by simp [Step.stage])) (made₂_insert (by simp [Step.stage])) hg]

/-! #### All steps -/

/-- **Every step continues the state**, up to a positive factor. -/
theorem step_state {p : Step n} (h : d.Ready Q p) :
    ∃ c : ℝ, 0 < c ∧ d.op p y * d.state y Q = (c : ℂ) • d.state y (insert p Q) := by
  rcases p with v | v | v | e
  · exact ⟨_, Real.sqrt_pos.mpr (mul_pos (d.p₁_pos _) (dup_pos _ _)), d.step_box₁ h⟩
  · by_cases hb : |d.b₁ y v| ≤ d.ζ₁
    · exact ⟨_, Real.sqrt_pos.mpr (mul_pos (d.a_pos _ _) (dup_pos _ _)), d.step_disk h hb⟩
    · exact ⟨_, Real.sqrt_pos.mpr d.unif_pos, d.step_disk_bad hb⟩
  · exact ⟨_, Real.sqrt_pos.mpr (mul_pos (d.p₂_pos _) (dup_pos _ _)), d.step_box₂ h⟩
  · by_cases hc : (e.1 ∉ d.exc y ∧ tip e ∉ d.exc y) ∧ |d.b₂ y e| ≤ d.ζ₂
    · exact ⟨_, Real.sqrt_pos.mpr (dup_pos _ _), d.step_corridor h hc⟩
    · exact ⟨_, Real.sqrt_pos.mpr d.unif_pos, d.step_corridor_bad h hc⟩

end Design

namespace LocalMeasurement

/-! ### The groups of squares at the exceptional places -/

section Groups
variable {n : ℕ} [NeZero n] (exc : Finset (Vtx n)) (bad : Finset (Edg n))

/-- Two squares are linked if both lie around one junction in `exc`, or at one edge in `bad`. -/
def Linked (S S' : Vtx n) : Prop :=
  (∃ v ∈ exc, S ∈ Assembly.around v ∧ S' ∈ Assembly.around v) ∨
    ∃ e ∈ bad, (S = side1 e ∨ S = side2 e) ∧ (S' = side1 e ∨ S' = side2 e)

open Classical in
/-- The group of a square: all squares that are connected with it by links. -/
def squareGroup (S : Vtx n) : Finset (Vtx n) := {S' | Relation.ReflTransGen (Linked exc bad) S S'}

/-- One element of a set. -/
def pickFrom (A : Finset (Vtx n)) : Vtx n := if h : A.Nonempty then h.choose else 0

/-- **The finest labelling of the squares** that is constant around the junctions in `exc` and across the
edges in `bad`. The label of a square is a function of its group. -/
def meshLab (S : Vtx n) : Vtx n := pickFrom (squareGroup exc bad S)

variable {exc bad}

theorem mem_squareGroup {S S' : Vtx n} :
    S' ∈ squareGroup exc bad S ↔ Relation.ReflTransGen (Linked exc bad) S S' := by
  classical
  rw [squareGroup]
  exact mem_filter_univ S'

omit [NeZero n] in
theorem linked_symm : Symmetric (Linked exc bad) := fun _ _ h => by
  rcases h with ⟨v, hv, h₁, h₂⟩ | ⟨e, he, h₁, h₂⟩
  exacts [Or.inl ⟨v, hv, h₂, h₁⟩, Or.inr ⟨e, he, h₂, h₁⟩]

theorem squareGroup_eq {S S' : Vtx n} (h : S' ∈ squareGroup exc bad S) :
    squareGroup exc bad S' = squareGroup exc bad S := by
  have h := mem_squareGroup.mp h
  ext T
  rw [mem_squareGroup, mem_squareGroup]
  exact ⟨fun h' => h.trans h', fun h' => (h.symmetric linked_symm).trans h'⟩

theorem meshLab_mem (S : Vtx n) : meshLab exc bad S ∈ squareGroup exc bad S := by
  have h : (squareGroup exc bad S).Nonempty := ⟨S, mem_squareGroup.mpr .refl⟩
  rw [meshLab, pickFrom, dif_pos h]
  exact h.choose_spec

/-- Two squares have the same label if and only if they are in one group. -/
theorem meshLab_eq_iff {S S' : Vtx n} :
    meshLab exc bad S = meshLab exc bad S' ↔ S' ∈ squareGroup exc bad S := by
  constructor
  · intro h
    have h₁ := squareGroup_eq (meshLab_mem (exc := exc) (bad := bad) S)
    have h₂ := squareGroup_eq (meshLab_mem (exc := exc) (bad := bad) S')
    rw [h] at h₁
    rw [← h₁, h₂]
    exact mem_squareGroup.mpr .refl
  · intro h
    rw [meshLab, meshLab, squareGroup_eq h]

theorem meshLab_exc {v S : Vtx n} (hv : v ∈ exc) (hS : S ∈ Assembly.around v) :
    meshLab exc bad S = meshLab exc bad v :=
  meshLab_eq_iff.mpr (mem_squareGroup.mpr (.single (Or.inl ⟨v, hv, hS, mem_around_self v⟩)))

theorem meshLab_bad {e : Edg n} (he : e ∈ bad) : meshLab exc bad (side1 e) = meshLab exc bad (side2 e) :=
  meshLab_eq_iff.mpr (mem_squareGroup.mpr (.single (Or.inr ⟨e, he, Or.inl rfl, Or.inr rfl⟩)))

/-- **Every other labelling with the two properties is coarser.** So all bounds for its level sets hold for
the groups. -/
theorem eq_of_meshLab_eq {lab : Vtx n → Vtx n} (h₁ : ∀ v ∈ exc, ∀ R ∈ Assembly.around v, lab R = lab v)
    (h₂ : ∀ e ∈ bad, lab (side1 e) = lab (side2 e)) {S S' : Vtx n}
    (h : meshLab exc bad S = meshLab exc bad S') : lab S = lab S' := by
  replace h := mem_squareGroup.mp (meshLab_eq_iff.mp h)
  induction h with
  | refl => rfl
  | tail _ hl ih =>
    refine ih.trans ?_
    rcases hl with ⟨v, hv, h₃, h₄⟩ | ⟨e, he, h₃, h₄⟩
    · rw [h₁ v hv _ h₃, h₁ v hv _ h₄]
    · rcases h₃ with rfl | rfl <;> rcases h₄ with rfl | rfl
      · rfl
      · exact h₂ e he
      · exact (h₂ e he).symm
      · rfl

/-- **The label of a square depends only on the exceptional places at its group.** -/
theorem meshLab_congr {exc' : Finset (Vtx n)} {bad' : Finset (Edg n)} {S : Vtx n}
    (h₁ : ∀ v, (∃ T ∈ squareGroup exc bad S, T ∈ Assembly.around v) → (v ∈ exc ↔ v ∈ exc'))
    (h₂ : ∀ e, (side1 e ∈ squareGroup exc bad S ∨ side2 e ∈ squareGroup exc bad S) → (e ∈ bad ↔ e ∈ bad')) :
    squareGroup exc' bad' S = squareGroup exc bad S ∧ meshLab exc' bad' S = meshLab exc bad S := by
  -- at a square of the group the links are the same
  have key : ∀ {T T' : Vtx n}, T ∈ squareGroup exc bad S → (Linked exc bad T T' ↔ Linked exc' bad' T T') := by
    intro T T' hT
    constructor
    · rintro (⟨v, hv, h₃, h₄⟩ | ⟨e, he, h₃, h₄⟩)
      · exact Or.inl ⟨v, (h₁ v ⟨T, hT, h₃⟩).mp hv, h₃, h₄⟩
      · exact Or.inr ⟨e, (h₂ e (h₃.imp (fun h : T = side1 e => h ▸ hT) fun h : T = side2 e => h ▸ hT)).mp he,
          h₃, h₄⟩
    · rintro (⟨v, hv, h₃, h₄⟩ | ⟨e, he, h₃, h₄⟩)
      · exact Or.inl ⟨v, (h₁ v ⟨T, hT, h₃⟩).mpr hv, h₃, h₄⟩
      · exact Or.inr ⟨e, (h₂ e (h₃.imp (fun h : T = side1 e => h ▸ hT) fun h : T = side2 e => h ▸ hT)).mpr he,
          h₃, h₄⟩
  have e : squareGroup exc' bad' S = squareGroup exc bad S := by
    ext T
    constructor
    · intro h
      replace h := mem_squareGroup.mp h
      induction h with
      | refl => exact mem_squareGroup.mpr .refl
      | tail _ hl ih => exact mem_squareGroup.mpr ((mem_squareGroup.mp ih).tail ((key ih).mpr hl))
    · intro h
      replace h := mem_squareGroup.mp h
      induction h with
      | refl => exact mem_squareGroup.mpr .refl
      | tail hp hl ih =>
        exact mem_squareGroup.mpr ((mem_squareGroup.mp ih).tail ((key (mem_squareGroup.mpr hp)).mp hl))
  exact ⟨e, by rw [meshLab, meshLab, e]⟩

end Groups

/-- A product over a subtype. -/
theorem cprod_subtype {I M : Type*} [Monoid M] {p : I → Prop} (s : Finset {i // p i}) {f : I → M}
    (hc : ∀ i j, i ≠ j → Commute (f i) (f j)) :
    cprod s (fun i => f i.1) = cprod (s.map (Function.Embedding.subtype p)) f := by
  rw [cprod_eq_prod (L := s.toList.map Subtype.val) (s.nodup_toList.map Subtype.val_injective)
    (fun i => ?_) hc, List.map_map]
  · rfl
  · simp

end LocalMeasurement

namespace Design

open StepChoices (made₁ made₂ mem_made₁ mem_made₂)

variable {q : ℕ} [NeZero q] {L n : ℕ} [NeZero L] [NeZero n] {Γ : MeshRegions L n} {M₁ M₂ : ℕ}
  {p₁ : Fin M₁ → ℝ} {p₂ : Fin M₂ → ℝ} {D₁ D₂ k Nc N₁ N₂ : ℕ} {t : ℝ}
  (d : Design q Γ p₁ p₂ D₁ D₂ k Nc N₁ N₂ t)
  {y : Step n → Fin k → Fin q} {Q : Finset (Step n)}

/-! ### All steps except a forward closed set -/

/-- `Y` contains every later step whose region meets the region of a step in `Y`. -/
def ForwardClosed (Y : Finset (Step n)) : Prop :=
  ∀ p ∈ Y, ∀ p', d.time p < d.time p' → ¬ Disjoint (d.region Γ p) (d.region Γ p') → p' ∈ Y

/-- The state after a list of steps in the right order. -/
theorem prod_state (y : Step n → Fin k → Fin q) : ∀ l : List (Step n),
    (∀ l₁ p l₂, l = l₁ ++ p :: l₂ → d.Ready l₂.toFinset p) →
      ∃ c : ℝ, 0 < c ∧ (l.map fun p => d.op p y).prod * d.state y ∅ = (c : ℂ) • d.state y l.toFinset
  | [], _ => ⟨1, one_pos, by simp⟩
  | p :: l, h => by
    obtain ⟨c, hc, h₁⟩ := prod_state y l fun l₁ p' l₂ e => h (p :: l₁) p' l₂ (by rw [e, List.cons_append])
    obtain ⟨c', hc', h₂⟩ := d.step_state (y := y) (h [] p l rfl)
    refine ⟨c * c', mul_pos hc hc', ?_⟩
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, h₁, Matrix.mul_smul, h₂, smul_smul,
      List.toFinset_cons, Complex.ofReal_mul]

/-- The steps that are not in `Y`, in the order of the operator product. -/
def rest (Y : Finset (Step n)) : List (Step n) := (d.order (4 * Nc)).filter (· ∉ Y)

theorem mem_rest {Y : Finset (Step n)} {p : Step n} : p ∈ d.rest Y ↔ p ∉ Y := by
  rw [rest, List.mem_filter, d.mem_order]
  simp [d.time_lt p]

theorem ready_rest {Y : Finset (Step n)} (hY : d.ForwardClosed Y) (l₁ : List (Step n)) (p : Step n)
    (l₂ : List (Step n)) (e : d.rest Y = l₁ ++ p :: l₂) : d.Ready l₂.toFinset p := by
  have h₁ : (d.rest Y).Pairwise fun p p' => p ≠ p' ∧ d.time p' ≤ d.time p :=
    (d.order_pairwise (4 * Nc)).sublist List.filter_sublist
  rw [e, List.pairwise_append, List.pairwise_cons] at h₁
  obtain ⟨-, ⟨h₂, -⟩, h₃⟩ := h₁
  have hp : p ∉ Y := d.mem_rest.mp (by rw [e]; simp)
  refine ⟨fun h => (h₂ p (List.mem_toFinset.mp h)).1 rfl, fun p' ht hd => ?_, fun p' hp' =>
    (h₂ p' (List.mem_toFinset.mp hp')).2⟩
  have h₄ : p' ∉ Y := fun h => hp (hY p' h p ht (d.meet_of_near hd ht.le))
  have h₅ := d.mem_rest.mpr h₄
  rw [e, List.mem_append, List.mem_cons] at h₅
  rcases h₅ with h₅ | h₅ | h₅
  · exact absurd (h₃ p' h₅ p List.mem_cons_self).2 (not_le.mpr ht)
  · exact absurd ht (by rw [h₅]; exact lt_irrefl _)
  · exact List.mem_toFinset.mpr h₅

theorem toFinset_rest (Y : Finset (Step n)) : (d.rest Y).toFinset = Yᶜ := by
  ext p; rw [List.mem_toFinset, d.mem_rest, mem_compl]

/-! ### The branches of the measurement -/

omit [NeZero L] [NeZero n] in
theorem startWord_eq (w : Word (Site L) q) :
    (startWord k w : Word (Wires L n k) q) = join (fillWord (reg 0) 0 w) 0 := by
  funext x
  rcases x with ⟨x, j⟩ | f
  · change (if j = 0 then w x else 0) = fillWord (reg 0) 0 w (x, j)
    by_cases hj : j = 0
    · subst hj
      rw [if_pos rfl]
      exact (fillWord_apply (reg 0) 0 w x).symm
    · rw [if_neg hj, fillWord_off]
      · rfl
      · exact fun y e => hj (reg_eq.mp e).2.symm
  · rfl

variable {κ : ℝ} (hκ : d.Lower κ)

/-- **The branches if the steps in a forward closed set are left out.** -/
theorem branchMat_rest {Y : Finset (Step n)} (hY : d.ForwardClosed Y) (z : Word (Step n × Fin k) q) :
    ((∃ p ∈ Y, ∃ a, z (p, a) ≠ 0) → branchMat (stepProd ((d.rest Y).map (d.flagStep hκ))) z = 0) ∧
      ((∀ p ∈ Y, ∀ a, z (p, a) = 0) → ∃ c : ℝ, 0 < c ∧
        branchMat (stepProd ((d.rest Y).map (d.flagStep hκ))) z =
          (c : ℂ) • d.state (fun p a => z (p, a)) Yᶜ) := by
  have key : ∀ u w, branchMat (stepProd ((d.rest Y).map (d.flagStep hκ))) z u w =
      if ∀ s ∉ d.rest Y, (fun a => z (s, a)) = 0 then
        ((d.rest Y).map fun p => d.op p fun p a => z (p, a)).prod u (fillWord (reg 0) 0 w) else 0 := by
    intro u w
    have h := d.stepProd_apply hκ (l := d.rest Y) List.filter_sublist u (fillWord (reg 0) 0 w)
      fun p a => z (p, a)
    rw [branchMat, submatrix_apply, startWord_eq]
    exact h
  constructor
  · rintro ⟨p, hp, a, ha⟩
    ext u w
    rw [key, if_neg fun h => ha (congrFun (h p fun h' => d.mem_rest.mp h' hp) a), Matrix.zero_apply]
  · intro hz
    obtain ⟨c, hc, h⟩ := d.prod_state (fun p a => z (p, a)) (d.rest Y) (d.ready_rest hY)
    refine ⟨c, hc, ?_⟩
    rw [toFinset_rest, state_empty] at h
    rw [← h]
    have h₂ : ∀ s ∉ d.rest Y, (fun a => z (s, a)) = 0 := fun s hs =>
      funext fun a => hz s (not_not.mp fun h' => hs (d.mem_rest.mpr h')) a
    ext u w
    rw [key, if_pos h₂, mul_addWord, submatrix_apply, id]

/-! ### The pattern of a branch, as an explicit function of the digits -/

variable (y Q)

/-- The exceptional corridors after the steps in `Q`: they are tested, but not refined. -/
def bad₂ : Finset (Edg n) := d.tested₂ y Q \ d.good₂ y Q

/-- The operator at an exceptional junction. -/
def patO (v : Vtx n) : Op (Site L) q := d.K₁ v * (d.G₁ v (d.C₁.value (made₁ Q) (d.ω₁ y) v))ᴴ

/-- The operator at an exceptional corridor. -/
def patO₂ (e : Edg n) : Op (Site L) q := d.K₂ (d.ξ y) e * (d.G₂ y e (d.C₂.value (made₂ Q) (d.ω₂ y) e))ᴴ

/-- The first factor at a refined corridor. -/
def patE₁ (e : Edg n) : Op (Site L) q := d.EA (d.ξ y) e (d.sc (y (.corridor e)))

/-- The second factor at a refined corridor. -/
def patE₂ (e : Edg n) : Op (Site L) q := d.EB (d.ξ y) e (d.sc (y (.corridor e)))

/-- The labelling of the squares that separates the exceptional places. -/
def patLab : Vtx n → Vtx n := meshLab (d.left₁ y Q) (d.bad₂ y Q)

variable {y Q}

section Passes
variable {sq : Site L → Vtx n} {δ₁ Λ₁ δ₂ Λ₂ η B : ℝ} {c₁ c₂ ρ N₁' N₂' : ℕ}
  {P : UniformPasses q sq δ₁ Λ₁ δ₂ Λ₂ η c₁ c₂ ρ B N₁' N₂'} {ι : ∀ v, Fin N₁ → P.D.Ξ v}

/-- **The data of a design are those of two passes.** The replacement `j` of the disk `v` is `ι v j`. -/
structure Realizes (d : Design q Γ p₁ p₂ D₁ D₂ k Nc N₁ N₂ t)
    (P : UniformPasses q sq δ₁ Λ₁ δ₂ Λ₂ η c₁ c₂ ρ B N₁' N₂') (ι : ∀ v, Fin N₁ → P.D.Ξ v) : Prop where
  sq_eq : Γ.sq = sq
  zone₁_eq : ∀ v, P.D.zone v = Γ.zone₁ v
  used_eq : ∀ v, P.D.used v = Γ.used v
  K₁_eq : ∀ v, P.D.K v = d.K₁ v
  g_eq : ∀ v, P.D.g v = d.g v
  M_eq : ∀ v j, P.D.M v (ι v j) = d.M v j
  zone₂_eq : ∀ exc ξ (e : Tested exc), (P.C exc ξ).zone e = Γ.zone₂ e.1
  sideA_eq : ∀ exc ξ (e : Tested exc),
    ({x ∈ (P.C exc ξ).zone e \ (P.C exc ξ).N e | sq x = side1 e.1} : Finset (Site L)) = Γ.sideA e.1
  sideB_eq : ∀ exc ξ (e : Tested exc),
    ({x ∈ (P.C exc ξ).zone e \ (P.C exc ξ).N e | sq x = side2 e.1} : Finset (Site L)) = Γ.sideB e.1
  K₂_eq : ∀ exc (ξ : Vtx n → Fin N₁) (e : Tested exc), (P.C exc fun v => ι v (ξ v)).K e = d.K₂ ξ e.1

variable {d}

theorem Realizes.opened_eq (hR : d.Realizes P ι) (exc : Finset (Vtx n)) : opened P.D exc = Γ.opened exc := by
  rw [opened, MeshRegions.opened]
  exact biUnion_congr rfl fun v _ => hR.used_eq v

theorem Realizes.second_eq (hR : d.Realizes P ι) (exc : Finset (Vtx n)) : second P.D exc = Γ.second exc := by
  rw [MeshRegions.second, ← hR.opened_eq]; rfl

/-- The replacement of the passes is the replacement of the design. -/
theorem Realizes.replacement_star (hR : d.Realizes P ι) (exc : Finset (Vtx n)) (ξ : Vtx n → Fin N₁) :
    (replacement P.D exc fun v => ι v (ξ v))ᴴ = d.repl exc ξ := by
  have h₁ : BranchVector.openedDisks P.D exc (fun v => ι v (ξ v)) = d.openedDisks exc ξ := by
    rw [BranchVector.openedDisks, openedDisks, cprod_congr (s := excᶜ) (fun v _ => hR.M_eq v (ξ v)),
      cprod_congr (s := excᶜ) fun v _ => hR.g_eq v]
  have h₂ : (replacement P.D exc fun v => ι v (ξ v))ᴴ =
      diskRep (opened P.D exc) (BranchVector.openedDisks P.D exc fun v => ι v (ξ v)) * addWord (reg 0) 0 :=
    replace_star BranchVector.used_subset_inside BranchVector.supportedOn_openedDisks
  rw [h₂, h₁, hR.opened_eq, repl]

/-- **The pattern of a branch.** All its fields are explicit functions of the digits `y`, of the set `Q` of
the steps that are made, and of the data of the design. -/
def pattern (hR : d.Realizes P ι) (y : Step n → Fin k → Fin q) (Q : Finset (Step n))
    (hlab : ∀ x x', d.patLab y Q (sq x) = d.patLab y Q (sq x') → Site.dist x x' ≤ ρ) :
    Pattern (P.C (d.left₁ y Q) fun v => ι v (d.ξ y v)) (2 * d.ζ₁) (2 * d.ζ₂) where
  exc₂ := {e | e.1 ∉ d.good₂ y Q}
  O := d.patO y Q
  H := d.H₁ y
  O₂ := fun e => d.patO₂ y Q e.1
  H₂ := fun e => d.H₂ y e.1
  E₁ := fun e => d.patE₁ y e.1
  E₂ := fun e => d.patE₂ y e.1
  lab := d.patLab y Q
  supp_O := fun v => by rw [hR.zone₁_eq]; exact (d.cut₁ v).supp_K.mul (d.supp_G₁ v _ _).conjTranspose
  isUnit_O := fun v => (d.cut₁ v).isUnit_K.mul ((d.cut₁ v).root_spec (d.abs_value₁ _ _ _)).2.2.star
  supp_H := fun v => by rw [hR.zone₁_eq]; exact congGate_supp _ _ _ _
  size_H := fun v => congGate_size _ _ _ d.ζ₁_nonneg
  supp_O₂ := fun e => by
    rw [hR.zone₂_eq]; exact (d.cut₂ (d.ξ y) e.1).supp_K.mul (d.supp_G₂ (y := y) e.1 _ _).conjTranspose
  isUnit_O₂ := fun e =>
    (d.cut₂ (d.ξ y) e.1).isUnit_K.mul ((d.cut₂ (d.ξ y) e.1).root_spec (d.abs_value₂ _ _ _)).2.2.star
  supp_H₂ := fun e => by rw [hR.zone₂_eq]; exact congGate_supp _ _ _ _
  size_H₂ := fun e => congGate_size _ _ _ d.ζ₂_nonneg
  supp_E₁ := fun e => by rw [hR.sideA_eq]; exact (d.supp_EA (d.ξ y) e.1 _).1
  supp_E₂ := fun e => by rw [hR.sideB_eq]; exact (d.supp_EB (d.ξ y) e.1 _).1
  isUnit_E₁ := fun e => (d.supp_EA (d.ξ y) e.1 _).2.2
  isUnit_E₂ := fun e => (d.supp_EB (d.ξ y) e.1 _).2.2
  lab_exc := fun v hv S hS => meshLab_exc hv hS
  lab_exc₂ := fun e he => meshLab_bad (mem_sdiff.mpr ⟨d.mem_tested₂.mpr e.2, (mem_filter_univ e).mp he⟩)
  lab_diam := hlab

/-- The first pass of the pattern. -/
theorem star_firstPass (hR : d.Realizes P ι)
    (hlab : ∀ x x', d.patLab y Q (sq x) = d.patLab y Q (sq x') → Site.dist x x' ≤ ρ) :
    (pattern hR y Q hlab).firstPassᴴ = d.firstOp y Q := by
  have e₁ : ∀ v, (P.D.K v)⁻¹ * d.patO y Q v = (d.G₁ v (d.C₁.value (made₁ Q) (d.ω₁ y) v))ᴴ := fun v => by
    rw [hR.K₁_eq, patO, ← Matrix.mul_assoc, (d.cut₁ v).inv_mul, Matrix.one_mul]
  have e₂ : ∀ v, (P.D.K v)⁻¹ * (d.H₁ y v).op = (d.X₁ y v)ᴴ := fun v => by
    rw [hR.K₁_eq, X₁, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose]
  have hz := d.disjoint_zone₁
  have hG' := fun v => (d.supp_G₁ v (made₁ Q) (d.ω₁ y)).conjTranspose
  have hX' := fun v => (d.supp_X₁ (y := y) v).conjTranspose
  change (cprod (d.left₁ y Q) (fun v => (P.D.K v)⁻¹ * d.patO y Q v) *
    cprod (d.left₁ y Q)ᶜ fun v => (P.D.K v)⁻¹ * (d.H₁ y v).op)ᴴ = _
  rw [cprod_congr fun v _ => e₁ v, cprod_congr (s := (d.left₁ y Q)ᶜ) fun v _ => e₂ v, conjTranspose_mul,
    conjTranspose_cprod (commute_of_supp hz hG' hG'), conjTranspose_cprod (commute_of_supp hz hX' hX')]
  simp only [conjTranspose_conjTranspose]
  exact (commute_cprod_cprod fun v hv v' hv' => commute_of_supp hz (fun v => d.supp_G₁ v _ _)
    (fun v => d.supp_X₁ v) v v' fun e => mem_compl.mp hv' (e ▸ hv)).eq.symm

/-- The second pass of the pattern. -/
theorem star_secondPass (hR : d.Realizes P ι)
    (hlab : ∀ x x', d.patLab y Q (sq x) = d.patLab y Q (sq x') → Site.dist x x' ≤ ρ) :
    (pattern hR y Q hlab).secondPassᴴ = d.secondOp y Q := by
  set C := P.C (d.left₁ y Q) fun v => ι v (d.ξ y v) with hC
  have hK : ∀ e : Tested (d.left₁ y Q), C.K e = d.K₂ (d.ξ y) e.1 := fun e => hR.K₂_eq _ _ e
  have hc₁ := commute_of_supp d.disjoint₂ (fun e => (d.supp_G₂ (y := y) e (made₂ Q) (d.ω₂ y)).conjTranspose)
    fun e => (d.supp_G₂ (y := y) e (made₂ Q) (d.ω₂ y)).conjTranspose
  have hc₂ := commute_of_supp d.disjoint₂ (fun e => (d.supp_X₂ (y := y) e).conjTranspose)
    fun e => (d.supp_X₂ (y := y) e).conjTranspose
  set A : Finset (Tested (d.left₁ y Q)) := {e | e.1 ∉ d.good₂ y Q} with hA
  have m₁ : A.map (Function.Embedding.subtype _) = d.tested₂ y Q \ d.good₂ y Q := by
    ext e
    simp only [mem_map, mem_sdiff, d.mem_tested₂]
    constructor
    · rintro ⟨e', he', rfl⟩
      exact ⟨e'.2, (mem_filter_univ e').mp he'⟩
    · rintro ⟨he, hg⟩
      exact ⟨⟨e, he⟩, (mem_filter_univ _).mpr hg, rfl⟩
  have m₂ : Aᶜ.map (Function.Embedding.subtype _) = d.good₂ y Q := by
    ext e
    simp only [mem_map, mem_compl]
    constructor
    · rintro ⟨e', he', rfl⟩
      by_contra hg
      exact he' ((mem_filter_univ e').mpr hg)
    · intro hg
      exact ⟨⟨e, d.mem_tested₂.mp (d.good₂_subset hg)⟩, fun h' => (mem_filter_univ _).mp h' hg, rfl⟩
  have a₁ : cprod A (fun e => (C.K e)⁻¹ * d.patO₂ y Q e.1) = cprod (d.tested₂ y Q \ d.good₂ y Q) fun e =>
      (d.G₂ y e (d.C₂.value (made₂ Q) (d.ω₂ y) e))ᴴ := by
    rw [← m₁, ← cprod_subtype _ hc₁]
    refine cprod_congr fun e _ => ?_
    rw [hK, patO₂, ← Matrix.mul_assoc, (d.cut₂ (d.ξ y) e.1).inv_mul, Matrix.one_mul]
  have a₂ : (cprod Aᶜ fun e => (C.K e)⁻¹ * (d.H₂ y e.1).op * (d.patE₁ y e.1 * d.patE₂ y e.1)) =
      cprod (d.good₂ y Q) fun e => (d.X₂ y e)ᴴ := by
    rw [← m₂, ← cprod_subtype _ hc₂]
    refine cprod_congr fun e _ => ?_
    change (C.K e)⁻¹ * (d.H₂ y e.1).op * d.E₂ y e.1 = _
    rw [hK, X₂]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  change (cprod A (fun e => (C.K e)⁻¹ * d.patO₂ y Q e.1) *
    cprod Aᶜ fun e => (C.K e)⁻¹ * (d.H₂ y e.1).op * (d.patE₁ y e.1 * d.patE₂ y e.1))ᴴ = _
  rw [a₁, a₂, conjTranspose_mul, conjTranspose_cprod hc₁, conjTranspose_cprod hc₂]
  simp only [conjTranspose_conjTranspose]
  rw [secondOp]
  exact (commute_cprod_cprod fun e he e' he' => commute_of_supp d.disjoint₂
    (fun e => d.supp_G₂ (y := y) e _ _) (fun e => d.supp_X₂ e) e e'
    fun h => (mem_sdiff.mp he).2 (h ▸ he')).eq.symm

/-- **The state is the adjoint of the operations of the pattern.** -/
theorem state_eq (hR : d.Realizes P ι)
    (hlab : ∀ x x', d.patLab y Q (sq x) = d.patLab y Q (sq x') → Site.dist x x' ≤ ρ) :
    d.state y Q = (pattern hR y Q hlab).operationsᴴ := by
  rw [Pattern.operations, conjTranspose_mul, conjTranspose_mul, ← extendOp_star, star_firstPass,
    star_secondPass, hR.replacement_star, hR.second_eq, state, Matrix.mul_assoc]

end Passes

end Design

/-- **The sites near the square `S`**: the ball of radius `ρ` around the site `x₀ S`. -/
def home {L n : ℕ} [NeZero L] (Γ : MeshRegions L n) (ρ : ℕ) (S : Vtx n) : Finset (Site L) :=
  {x | Site.dist x (Γ.x₀ S) ≤ ρ}

theorem mem_home {L n : ℕ} [NeZero L] {Γ : MeshRegions L n} {ρ : ℕ} {S : Vtx n} {x : Site L} :
    x ∈ home Γ ρ S ↔ Site.dist x (Γ.x₀ S) ≤ ρ := mem_filter_univ x

theorem diamLE_home {L n : ℕ} [NeZero L] (Γ : MeshRegions L n) (ρ : ℕ) (S : Vtx n) :
    DiamLE (home Γ ρ S) (2 * ρ) := fun x hx y hy => by
  have h₁ := mem_home.mp hx
  have h₂ := mem_home.mp hy
  have h₃ := Site.dist_triangle x (Γ.x₀ S) y
  rw [Site.dist_comm (Γ.x₀ S) y] at h₃
  omega

/-- The number that enters the condition for `ρ` besides the diameters of the groups. -/
def groupReach (D₁ D₂ : ℕ) : ℕ := 4 * stepReach D₁ D₂ + 13

namespace LocalMeasurement

open SeparatedSigns (supDist_comm supDist_triangle)

/-! ### Labels of the squares -/

/-- All labels that occur in `U` become equal. -/
theorem exists_merge {A : Type*} (lab : A → A) (U : Set A) : ∃ lab' : A → A,
    (∀ S S', lab S = lab S' → lab' S = lab' S') ∧ (∀ S ∈ U, ∀ S' ∈ U, lab' S = lab' S') ∧
      ∀ S S', lab' S = lab' S' → lab S = lab S' ∨ (∃ R ∈ U, lab R = lab S) ∧ ∃ R ∈ U, lab R = lab S' := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨R₀, h₀⟩
  · exact ⟨lab, fun _ _ h => h, fun S hS => absurd hS (Set.notMem_empty S), fun _ _ h => Or.inl h⟩
  refine ⟨fun S => if ∃ R ∈ U, lab R = lab S then lab R₀ else lab S, fun S S' h => ?_, fun S hS S' hS' => ?_,
    fun S S' h => ?_⟩
  · dsimp only
    rw [h]
  · dsimp only
    rw [if_pos ⟨S, hS, rfl⟩, if_pos ⟨S', hS', rfl⟩]
  · dsimp only at h
    split_ifs at h with h₁ h₂ h₂
    · exact Or.inr ⟨h₁, h₂⟩
    · exact absurd ⟨R₀, h₀, h⟩ h₂
    · exact absurd ⟨R₀, h₀, h.symm⟩ h₁
    · exact Or.inl h

section Labels
variable {L : ℕ} [NeZero L] {n : ℕ} [NeZero n] {sq : Site L → Vtx n} {r₀ t s d₀ : ℕ} {x₁ x₂ : Site L}

/-- The squares within distance `s` of a site that is within distance `t` of `x`. -/
def nearSquares (sq : Site L → Vtx n) (t s : ℕ) (x : Site L) : Set (Vtx n) :=
  {S | ∃ b, Site.dist b x ≤ t ∧ supDist S (sq b) ≤ s}

omit [NeZero L] [NeZero n] in
/-- **Groups near two sites.** If the labels have level sets of diameter at most `d₀`, all labels near `x₁`
can be made equal, and all labels near `x₂`, such that the level sets still have a bounded diameter. The bound
holds for the sites `a, a'` at the squares `S, S'` or next to them. -/
theorem exists_merged_labels (hsq : ∀ x y, Site.dist x y ≤ (supDist (sq x) (sq y) + 1) * r₀)
    {lab₀ : Vtx n → Vtx n} (h₀ : ∀ S S', lab₀ S = lab₀ S' → supDist S S' ≤ d₀) (x₁ x₂ : Site L) :
    ∃ lab : Vtx n → Vtx n,
      (∀ S S', lab₀ S = lab₀ S' → lab S = lab S') ∧
      (∀ S ∈ nearSquares sq t s x₁, ∀ S' ∈ nearSquares sq t s x₁, lab S = lab S') ∧
      (∀ S ∈ nearSquares sq t s x₂, ∀ S' ∈ nearSquares sq t s x₂, lab S = lab S') ∧
      ∀ S S' a a', lab S = lab S' → supDist (sq a) S ≤ 1 → supDist (sq a') S' ≤ 1 →
        Site.dist a a' ≤ 4 * t + (3 * d₀ + 4 * s + 5) * r₀ := by
  obtain ⟨lab₁, a₁, b₁, c₁⟩ := exists_merge lab₀ (nearSquares sq t s x₁)
  obtain ⟨lab₂, a₂, b₂, c₂⟩ := exists_merge lab₁ (nearSquares sq t s x₂)
  -- a site at a square whose label occurs near `x` is near `x`
  have hE : ∀ {x a : Site L} {S : Vtx n}, supDist (sq a) S ≤ 1 →
      (∃ R ∈ nearSquares sq t s x, lab₀ R = lab₀ S) → Site.dist a x ≤ (d₀ + s + 2) * r₀ + t := by
    rintro x a S ha ⟨R, ⟨b, hb, hR⟩, h⟩
    have h₁ := h₀ _ _ h
    have h₂ := supDist_triangle (sq a) S (sq b)
    have h₃ := supDist_triangle S R (sq b)
    rw [supDist_comm S R] at h₃
    exact (Site.dist_triangle a b x).trans
      (Nat.add_le_add ((hsq a b).trans (Nat.mul_le_mul_right r₀ (by omega))) hb)
  -- if a label occurs near both sites then they are near each other
  have hF : ∀ {R R' : Vtx n}, R ∈ nearSquares sq t s x₁ → R' ∈ nearSquares sq t s x₂ → lab₀ R = lab₀ R' →
      Site.dist x₁ x₂ ≤ (d₀ + 2 * s + 1) * r₀ + 2 * t := by
    rintro R R' ⟨b, hb, hR⟩ ⟨b', hb', hR'⟩ h
    have h₁ := h₀ _ _ h
    have h₂ := supDist_triangle (sq b) R (sq b')
    have h₃ := supDist_triangle R R' (sq b')
    rw [supDist_comm (sq b) R] at h₂
    have h₄ := (hsq b b').trans (Nat.mul_le_mul_right r₀ (by omega : _ ≤ d₀ + 2 * s + 1))
    have h₅ := Site.dist_triangle x₁ b x₂
    have h₆ := Site.dist_triangle b b' x₂
    rw [Site.dist_comm x₁ b] at h₅
    omega
  refine ⟨lab₂, fun S S' h => a₂ _ _ (a₁ _ _ h), fun S hS S' hS' => a₂ _ _ (b₁ S hS S' hS'), b₂,
    fun S S' a a' h ha ha' => ?_⟩
  have e₁ : 2 * ((d₀ + s + 2) * r₀ + t) + ((d₀ + 2 * s + 1) * r₀ + 2 * t) =
      4 * t + (3 * d₀ + 4 * s + 5) * r₀ := by ring
  -- both sites near one of the two sites
  have two : ∀ {x : Site L}, Site.dist a x ≤ (d₀ + s + 2) * r₀ + t → Site.dist a' x ≤ (d₀ + s + 2) * r₀ + t →
      Site.dist a a' ≤ 4 * t + (3 * d₀ + 4 * s + 5) * r₀ := fun {x} h₁ h₂ => by
    have h₃ := Site.dist_triangle a x a'
    rw [Site.dist_comm x a'] at h₃
    omega
  -- one site near each of them
  have mixed : ∀ {b b' : Site L}, Site.dist b x₁ ≤ (d₀ + s + 2) * r₀ + t →
      Site.dist b' x₂ ≤ (d₀ + s + 2) * r₀ + t → Site.dist x₁ x₂ ≤ (d₀ + 2 * s + 1) * r₀ + 2 * t →
        Site.dist b b' ≤ 4 * t + (3 * d₀ + 4 * s + 5) * r₀ := fun {b b'} h₁ h₂ h₃ => by
    have h₄ := Site.dist_triangle b x₁ b'
    have h₅ := Site.dist_triangle x₁ x₂ b'
    rw [Site.dist_comm x₂ b'] at h₅
    omega
  -- what is known about a site at a square whose second label occurs near `x₂`
  have alt : ∀ {b : Site L} {S : Vtx n}, supDist (sq b) S ≤ 1 →
      (∃ R ∈ nearSquares sq t s x₂, lab₁ R = lab₁ S) → Site.dist b x₂ ≤ (d₀ + s + 2) * r₀ + t ∨
        Site.dist b x₁ ≤ (d₀ + s + 2) * r₀ + t ∧ Site.dist x₁ x₂ ≤ (d₀ + 2 * s + 1) * r₀ + 2 * t := by
    rintro b S hb ⟨R, hR, h⟩
    rcases c₁ _ _ h with h | ⟨⟨R', hR', h'⟩, h''⟩
    · exact Or.inl (hE hb ⟨R, hR, h⟩)
    · exact Or.inr ⟨hE hb h'', hF hR' hR h'⟩
  rcases c₂ _ _ h with h | ⟨h, h'⟩
  · rcases c₁ _ _ h with h | ⟨h, h'⟩
    · have h₁ := h₀ _ _ h
      have h₂ := supDist_triangle (sq a) S (sq a')
      have h₃ := supDist_triangle S S' (sq a')
      rw [supDist_comm S' (sq a')] at h₃
      refine (hsq a a').trans ((Nat.mul_le_mul_right r₀ ?_).trans (Nat.le_add_left _ _))
      omega
    · exact two (hE ha h) (hE ha' h')
  · rcases alt ha h with h₁ | ⟨h₁, h₂⟩ <;> rcases alt ha' h' with h₃ | ⟨h₃, h₄⟩
    · exact two h₁ h₃
    · rw [Site.dist_comm a a']; exact mixed h₃ h₁ h₄
    · exact mixed h₁ h₃ h₂
    · exact two h₁ h₃

end Labels

end LocalMeasurement

namespace StepChoices

variable {q n : ℕ} [NeZero q] [NeZero n] {M₁ M₂ : ℕ} {p₁ : Fin M₁ → ℝ} {p₂ : Fin M₂ → ℝ}
  {D₁ D₂ k Nc N₁ N₂ : ℕ} (ch : StepChoices q n p₁ p₂ D₁ D₂ k Nc N₁ N₂) {L : ℕ} [NeZero L]
  (Γ : MeshRegions L n)

open Classical in
/-- **The steps near the sites in `X₀`.** They depend only on the choices and on the geometry. -/
def nearSteps (r : ℕ) (X₀ : Finset (Site L)) : Finset (Step n) :=
  {p | ∃ w ∈ ch.region Γ p, ∃ x ∈ X₀, Site.dist (digitPos Γ.x₀ k w) x ≤ (ch.time p + 1) * r}

theorem mem_nearSteps {r : ℕ} {X₀ : Finset (Site L)} {p : Step n} : p ∈ ch.nearSteps Γ r X₀ ↔
    ∃ w ∈ ch.region Γ p, ∃ x ∈ X₀, Site.dist (digitPos Γ.x₀ k w) x ≤ (ch.time p + 1) * r := by
  rw [nearSteps]
  exact mem_filter_univ p

end StepChoices

namespace Design

open SeparatedSigns (supDist_comm supDist_triangle)

variable {q : ℕ} [NeZero q] {L n : ℕ} [NeZero L] [NeZero n] {Γ : MeshRegions L n} {M₁ M₂ : ℕ}
  {p₁ : Fin M₁ → ℝ} {p₂ : Fin M₂ → ℝ} {D₁ D₂ k Nc N₁ N₂ : ℕ} {t : ℝ}
  (d : Design q Γ p₁ p₂ D₁ D₂ k Nc N₁ N₂ t)
  {κ : ℝ} (hκ : d.Lower κ) {r₀ : ℕ}

/-! ### The far steps of the instrument -/

/-- The far steps are the steps that are not near. -/
theorem farPart_rounds (hsq : ∀ x y, Site.dist x y ≤ (supDist (Γ.sq x) (Γ.sq y) + 1) * r₀)
    (X₀ : Finset (Site L)) : farPart (digitPos Γ.x₀ k) (stepRadius D₁ D₂ r₀) X₀ (d.instrument hκ hsq).rounds =
      (d.rest (d.nearSteps Γ (stepRadius D₁ D₂ r₀) X₀)).map (d.flagStep hκ) := by
  refine (d.farPart_eq hκ X₀ (4 * Nc)).trans (congrArg _ ?_)
  refine List.filter_congr fun p _ => ?_
  rw [decide_eq_decide, d.mem_nearSteps]
  rfl

/-- The digits that the far steps do not write are the digits of the near steps. -/
theorem notMem_stepDigits (hsq : ∀ x y, Site.dist x y ≤ (supDist (Γ.sq x) (Γ.sq y) + 1) * r₀)
    (X₀ : Finset (Site L)) (f : Step n × Fin k) : (Sum.inr f : Wires L n k) ∉
      stepDigits (farPart (digitPos Γ.x₀ k) (stepRadius D₁ D₂ r₀) X₀ (d.instrument hκ hsq).rounds) ↔
        f.1 ∈ d.nearSteps Γ (stepRadius D₁ D₂ r₀) X₀ := by
  rw [d.farPart_rounds hκ hsq X₀, mem_stepDigits, not_iff_comm]
  constructor
  · intro h
    exact ⟨d.flagStep hκ f.1, List.mem_map.mpr ⟨f.1, d.mem_rest.mpr h, rfl⟩,
      inr_mem_stepSupport.mpr (mem_singleton_self _)⟩
  · rintro ⟨s, hs, h⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    rw [mem_singleton.mp (inr_mem_stepSupport.mp h)]
    exact d.mem_rest.mp hp

/-- The regions are small. -/
theorem diam_region (hsq : ∀ x y, Site.dist x y ≤ (supDist (Γ.sq x) (Γ.sq y) + 1) * r₀) {p : Step n}
    {w w' : Wires L n k} (hw : w ∈ d.region Γ p) (hw' : w' ∈ d.region Γ p) :
    Site.dist (digitPos Γ.x₀ k w) (digitPos Γ.x₀ k w') ≤ stepRadius D₁ D₂ r₀ := by
  refine (hsq _ _).trans (Nat.mul_le_mul_right r₀ ?_)
  have h₁ := d.dist_digitPos hw
  have h₂ := d.dist_digitPos hw'
  have h₃ := supDist_triangle (Γ.sq (digitPos Γ.x₀ k w)) p.loc (Γ.sq (digitPos Γ.x₀ k w'))
  rw [supDist_comm p.loc] at h₃
  omega

/-- The near steps are closed under later steps that meet them. -/
theorem forwardClosed_nearSteps (hsq : ∀ x y, Site.dist x y ≤ (supDist (Γ.sq x) (Γ.sq y) + 1) * r₀)
    (X₀ : Finset (Site L)) : d.ForwardClosed (d.nearSteps Γ (stepRadius D₁ D₂ r₀) X₀) := by
  intro p hp p' ht hm
  rw [d.mem_nearSteps] at hp ⊢
  obtain ⟨w, hw, x, hx, hd⟩ := hp
  obtain ⟨w', hw₁, hw₂⟩ := not_disjoint_iff.mp hm
  refine ⟨w', hw₂, x, hx, ?_⟩
  have h₁ := d.diam_region hsq hw₁ hw
  have h₂ := Site.dist_triangle (digitPos Γ.x₀ k w') (digitPos Γ.x₀ k w) x
  have h₃ : (d.time p + 1) * stepRadius D₁ D₂ r₀ + stepRadius D₁ D₂ r₀ ≤
      (d.time p' + 1) * stepRadius D₁ D₂ r₀ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- The squares around a near step are near one of the sites. -/
theorem near_square {X₀ : Finset (Site L)} {p : Step n}
    (hp : p ∈ d.nearSteps Γ (stepRadius D₁ D₂ r₀) X₀) : ∃ x ∈ X₀, ∀ S ∈ Assembly.around p.loc,
      S ∈ nearSquares Γ.sq (4 * Nc * stepRadius D₁ D₂ r₀) (stepReach D₁ D₂ + 2) x := by
  obtain ⟨w, hw, x, hx, hd⟩ := (d.mem_nearSteps Γ).mp hp
  refine ⟨x, hx, fun S hS => ⟨digitPos Γ.x₀ k w, hd.trans (Nat.mul_le_mul_right _ (d.time_lt p)), ?_⟩⟩
  have h₁ := d.dist_digitPos hw
  have h₂ := dist_of_around hS
  have h₃ := supDist_triangle S p.loc (Γ.sq (digitPos Γ.x₀ k w))
  rw [supDist_comm p.loc] at h₃
  omega

/-- **A labelling for the branches without the near steps.** -/
theorem exists_labelling (hsq : ∀ x y, Site.dist x y ≤ (supDist (Γ.sq x) (Γ.sq y) + 1) * r₀)
    {d₁ w₁ d₂ w₂ ρ : ℕ} (hc₁ : ∀ ω, Clustered id {v | d.ζ₁ < |d.C₁.number ω v|} d₁ w₁) (hw₁ : 2 ≤ w₁)
    (hc₂ : ∀ ω, Clustered Prod.fst {e | d.ζ₂ < |d.C₂.number ω e|} d₂ w₂) (hw₂ : d₁ + 4 ≤ w₂)
    (hρ : 4 * (4 * Nc * stepRadius D₁ D₂ r₀) + (3 * (2 * d₁ + d₂ + 6) + groupReach D₁ D₂) * r₀ ≤ ρ)
    {X₀ : Finset (Site L)} (hX₀ : #X₀ ≤ 2) (y : Step n → Fin k → Fin q) : ∃ lab : Vtx n → Vtx n,
      (∀ v ∈ d.left₁ y (d.nearSteps Γ (stepRadius D₁ D₂ r₀) X₀)ᶜ, ∀ R ∈ Assembly.around v, lab R = lab v) ∧
      (∀ e ∈ d.tested₂ y (d.nearSteps Γ (stepRadius D₁ D₂ r₀) X₀)ᶜ \
        d.good₂ y (d.nearSteps Γ (stepRadius D₁ D₂ r₀) X₀)ᶜ, lab (side1 e) = lab (side2 e)) ∧
      ∀ S S' x x', lab S = lab S' → supDist (Γ.sq x) S ≤ 1 → supDist (Γ.sq x') S' ≤ 1 →
        Site.dist x x' ≤ ρ := by
  set Y := d.nearSteps Γ (stepRadius D₁ D₂ r₀) X₀ with hY
  -- the two sites
  obtain ⟨x₁, x₂, hX⟩ : ∃ x₁ x₂ : Site L, X₀ ⊆ {x₁, x₂} := by
    rcases Nat.le_succ_iff.mp hX₀ with h | h
    · obtain ⟨x, hx⟩ := card_le_one_iff_subset_singleton.mp h
      exact ⟨x, x, hx.trans (by simp)⟩
    · obtain ⟨x₁, x₂, -, rfl⟩ := card_eq_two.mp h
      exact ⟨x₁, x₂, Subset.rfl⟩
  obtain ⟨lab₀, a₁, a₂, a₃⟩ := exists_labels (fun e : Edg n => e) (hc₁ (d.ω₁ y)) hw₁ (hc₂ (d.ω₂ y)) hw₂
  obtain ⟨lab, b₁, b₂, b₃, b₄⟩ := exists_merged_labels (t := 4 * Nc * stepRadius D₁ D₂ r₀)
    (s := stepReach D₁ D₂ + 2) hsq a₃ x₁ x₂
  -- the squares around a near step have one label
  have hnear : ∀ p ∈ Y, ∀ S ∈ Assembly.around p.loc, ∀ S' ∈ Assembly.around p.loc, lab S = lab S' := by
    intro p hp S hS S' hS'
    obtain ⟨x, hx, h⟩ := d.near_square hp
    rcases mem_insert.mp (hX hx) with rfl | hx
    · exact b₂ S (h S hS) S' (h S' hS')
    · rw [mem_singleton.mp hx] at h
      exact b₃ S (h S hS) S' (h S' hS')
  refine ⟨lab, fun v hv R hR => ?_, fun e he => ?_,
    fun S S' x x' h hx hx' => (b₄ S S' x x' h hx hx').trans (le_trans (le_of_eq ?_) hρ)⟩
  · by_cases hvY : (.disk v : Step n) ∈ Y
    · exact hnear _ hvY R hR v (mem_around_self v)
    · refine b₁ _ _ (a₁ v (mem_filter.mpr ⟨mem_univ v, ?_⟩) R hR)
      rw [d.mem_left₁, mem_compl] at hv
      exact not_le.mp fun h => hv ⟨hvY, h⟩
  · obtain ⟨h₁, h₂⟩ := mem_sdiff.mp he
    by_cases heY : (.corridor e : Step n) ∈ Y
    · exact hnear _ heY _ (side1_mem_around e) _ (side2_mem_around e)
    · refine b₁ _ _ (a₂ e (mem_filter.mpr ⟨mem_univ e, ?_⟩))
      rw [d.mem_good₂, mem_compl] at h₂
      exact not_le.mp fun h => h₂ ⟨h₁, heY, h⟩
  · rw [groupReach]; ring

/-- **The groups are small**: the sites at the squares of one group, or next to them, have distances of at
most `ρ`. -/
def SmallGroups (y : Step n → Fin k → Fin q) (Q : Finset (Step n)) (ρ : ℕ) : Prop :=
  ∀ S S', d.patLab y Q S = d.patLab y Q S' → ∀ x x', supDist (Γ.sq x) S ≤ 1 → supDist (Γ.sq x') S' ≤ 1 →
    Site.dist x x' ≤ ρ

/-- **The groups of the explicit labelling are small**, for all digits, if only the steps near at most two
sites are left out. -/
theorem smallGroups (hsq : ∀ x y, Site.dist x y ≤ (supDist (Γ.sq x) (Γ.sq y) + 1) * r₀) {d₁ w₁ d₂ w₂ ρ : ℕ}
    (hc₁ : ∀ ω, Clustered id {v | d.ζ₁ < |d.C₁.number ω v|} d₁ w₁) (hw₁ : 2 ≤ w₁)
    (hc₂ : ∀ ω, Clustered Prod.fst {e | d.ζ₂ < |d.C₂.number ω e|} d₂ w₂) (hw₂ : d₁ + 4 ≤ w₂)
    (hρ : 4 * (4 * Nc * stepRadius D₁ D₂ r₀) + (3 * (2 * d₁ + d₂ + 6) + groupReach D₁ D₂) * r₀ ≤ ρ)
    {X₀ : Finset (Site L)} (hX₀ : #X₀ ≤ 2) (y : Step n → Fin k → Fin q) :
    d.SmallGroups y (d.nearSteps Γ (stepRadius D₁ D₂ r₀) X₀)ᶜ ρ := by
  obtain ⟨lab, h₁, h₂, h₃⟩ := d.exists_labelling hsq hc₁ hw₁ hc₂ hw₂ hρ hX₀ y
  exact fun S S' h x x' => h₃ S S' x x' (eq_of_meshLab_eq h₁ h₂ h)

variable {d}

/-- The bound for the pattern. -/
theorem SmallGroups.diam {y : Step n → Fin k → Fin q} {Q : Finset (Step n)} {ρ : ℕ} (h : d.SmallGroups y Q ρ)
    (x x' : Site L) (e : d.patLab y Q (Γ.sq x) = d.patLab y Q (Γ.sq x')) : Site.dist x x' ≤ ρ :=
  h _ _ e x x' (by rw [supDist_self]; exact Nat.zero_le 1) (by rw [supDist_self]; exact Nat.zero_le 1)

/-- **Where the group with the label `S` lies.** The set `home Γ ρ S` depends neither on the digits nor on the
Hamiltonian. -/
theorem SmallGroups.mem_home {y : Step n → Fin k → Fin q} {Q : Finset (Step n)} {ρ : ℕ}
    (h : d.SmallGroups y Q ρ) (x : Site L) : x ∈ home Γ ρ (d.patLab y Q (Γ.sq x)) :=
  LocalExpectations.mem_home.mpr (h _ _ (meshLab_eq_iff.mpr (meshLab_mem _)) x _
    (by rw [supDist_self]; exact Nat.zero_le 1) (dist_of_around (d.square_x₀ _)))

variable (d)

/-- **The branches of the measurement, for the explicit pattern.** The steps near a set `X₀` are left out. If
the digits of these steps are zero in `z`, then the operator `⟨z| (product of the other steps) |blank⟩` is a
positive multiple of the adjoint of the operations of the pattern. -/
theorem branch_eq_pattern {sq : Site L → Vtx n} {δ₁ Λ₁ δ₂ Λ₂ η B : ℝ} {c₁ c₂ ρ N₁' N₂' : ℕ}
    {P : UniformPasses q sq δ₁ Λ₁ δ₂ Λ₂ η c₁ c₂ ρ B N₁' N₂'} {ι : ∀ v, Fin N₁ → P.D.Ξ v} (hR : d.Realizes P ι)
    (hsq : ∀ x y, Site.dist x y ≤ (supDist (Γ.sq x) (Γ.sq y) + 1) * r₀) (X₀ : Finset (Site L))
    (z : Word (Step n × Fin k) q) (hz : ∀ f, Sum.inr f ∉ stepDigits (farPart (digitPos Γ.x₀ k)
      (stepRadius D₁ D₂ r₀) X₀ (d.instrument hκ hsq).rounds) → z f = 0)
    (hlab : ∀ x x', d.patLab (fun p a => z (p, a)) (d.nearSteps Γ (stepRadius D₁ D₂ r₀) X₀)ᶜ (sq x) =
      d.patLab (fun p a => z (p, a)) (d.nearSteps Γ (stepRadius D₁ D₂ r₀) X₀)ᶜ (sq x') → Site.dist x x' ≤ ρ) :
    ∃ c : ℝ, 0 < c ∧ branchMat (stepProd (farPart (digitPos Γ.x₀ k) (stepRadius D₁ D₂ r₀) X₀
      (d.instrument hκ hsq).rounds)) z =
        (c : ℂ) •
          (pattern hR (fun p a => z (p, a)) (d.nearSteps Γ (stepRadius D₁ D₂ r₀) X₀)ᶜ hlab).operationsᴴ := by
  obtain ⟨c, hc, h⟩ := (d.branchMat_rest hκ (d.forwardClosed_nearSteps hsq X₀) z).2 fun p hp a =>
    hz (p, a) ((d.notMem_stepDigits hκ hsq X₀ (p, a)).mpr hp)
  exact ⟨c, hc, by rw [d.farPart_rounds hκ hsq X₀, h, state_eq hR hlab]⟩

/-- The matrix vanishes if a digit of a near step is not zero. -/
theorem branch_eq_zero (hsq : ∀ x y, Site.dist x y ≤ (supDist (Γ.sq x) (Γ.sq y) + 1) * r₀)
    (X₀ : Finset (Site L)) (z : Word (Step n × Fin k) q)
    (hz : ∃ f, Sum.inr f ∉ stepDigits (farPart (digitPos Γ.x₀ k) (stepRadius D₁ D₂ r₀) X₀
      (d.instrument hκ hsq).rounds) ∧ z f ≠ 0) :
    branchMat (stepProd (farPart (digitPos Γ.x₀ k) (stepRadius D₁ D₂ r₀) X₀
      (d.instrument hκ hsq).rounds)) z = 0 := by
  obtain ⟨f, hf, hz⟩ := hz
  rw [d.farPart_rounds hκ hsq X₀]
  exact (d.branchMat_rest hκ (d.forwardClosed_nearSteps hsq X₀) z).1
    ⟨f.1, (d.notMem_stepDigits hκ hsq X₀ f).mp hf, f.2, hz⟩

end Design

end LocalExpectations
