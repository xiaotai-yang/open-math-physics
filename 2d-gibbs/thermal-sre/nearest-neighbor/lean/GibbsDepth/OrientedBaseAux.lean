import GibbsDepth.RegularAmplitude

/-!
# Tools for Lemma 13: moving the unitary to the physical side

Let `V† S(0) U` be the amplitude of a schedule of restorations, with the unitary steps `U` and the right
steps `V`. Lemma 13 writes it as `F (U† S(0) V~)`, where every right gate is close to the old one. This file
contains the exact identity for an arbitrary schedule as in `RegularAmplitude.lean`, and tools for the
estimates. The estimates on the torus are in `OrientedBase.lean`.

**The construction for one anchor `a`.** The exact steps on a patch around `a` satisfy `U R = S V`, where
`R` is the Gibbs root before the step `a`. For the ratio `T` of the two exact steps at `a`, `T = U_* V_*⁻¹`,
this gives `X S = S Y` with `X† = V T V⁻¹` and `Y = U T U⁻¹`, Eq. (218). Both matrices are close to
operators on a core that consists of whole cells. The normalized partial trace over the other sites commutes
with the similarity by `S`, so the link survives when both matrices are restricted to the core, Eq. (219).
Finally the coordinate change is undone with the restricted steps. The results are matrices `link` for the
two kernels, both close to `U_a V_a⁻¹`, with `link_V† A = A link_U` exactly for the amplitude `A` of the
anchors before `a`.

* `expect_mul_comm`, `expect_linked`: partial cyclicity and Eq. (219). `twist_linked`, `linked_of_exact`:
  Eqs. (217) and (218).
* `Schedule.Patches`: a core and a patch for every anchor. `Schedule.Patches.Fits` are the conditions for
  the exact identity.
* `Schedule.Patches.link`, `dev`, `devRule`: the linked matrices, their deviations `U_a⁻¹ link V_a` from the
  identity, and the deviations as a `GateRule`. The laws of a gate rule hold for all operators. If a
  deviation is not invertible, which is a condition on the operators in the patch, the identity is used
  instead.
* `Schedule.Patches.correction`, `rightRule`: the corrections of the right gates, and the right gates
  `V~_a = V_a D⁻¹ = link_U⁻¹ U_a` for the deviation `D`, as the product of two rules. `leftRule` contains
  the physical gates `P_a† = link_V V_a`.
* `Schedule.Patches.partAmp_eq_mul`: **the exact form of Eq. (214)**, also for a final segment of the
  anchors.
* `Schedule.Patches.norm_link_sub_le`, `norm_twist_sub_le`: the linked matrices are close to `U_a V_a⁻¹`.
* `Schedule.Patches.rightRule_eq_of_sameIn`: the right gates in two schedules that agree near the patch.
* `exists_threshold`, `exists_threshold_block`: the factorial tail absorbs all costs on a patch.
* `gatesOf`, `atLevel`, `reverseMap`: lists of layers with levels. `logCost`: the least cost of a gate.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### Technical lemmas -/

namespace OrientedBase

section PartialTrace
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {Z : Finset V}

/-- **Partial cyclicity** of the normalized partial trace. -/
theorem expect_mul_comm {B : Op V q} (hB : SupportedOn Z B) (A : Op V q) :
    expect Z (A * B) = expect Z (B * A) := by
  refine Matrix.ext_iff_trace_mul_right.mpr fun D => ?_
  have hc : B * expect Z D = expect Z D * B :=
    hB.mul_comm (supportedOn_expect Z D) disjoint_compl_right
  rw [trace_expect_mul, trace_expect_mul, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, trace_mul_comm,
    ← Matrix.mul_assoc]

/-- **Eq. (219).** Let `X S = S Y` for the root `S` of `K_i + K_o`, where `K_i` acts on `Q` and `K_o` outside
of `Q`. Then the partial traces of `X` and `Y` over the complement of `Q` are linked in the same way, also
if the outside part is replaced by another one. -/
theorem expect_linked {Q : Finset V} {Ki Ko Ko' X Y : Op V q} (hi : SupportedOn Q Ki)
    (ho : SupportedOn Qᶜ Ko) (ho' : SupportedOn Qᶜ Ko')
    (h : X * gibbsRoot (Ki + Ko) = gibbsRoot (Ki + Ko) * Y) :
    expect Qᶜ X * gibbsRoot (Ki + Ko') = gibbsRoot (Ki + Ko') * expect Qᶜ Y := by
  have hc : ∀ {K : Op V q}, SupportedOn Qᶜ K → gibbsRoot (Ki + K) = gibbsRoot Ki * gibbsRoot K :=
    fun hK => Restoration.gibbsRoot_add (hi.commute hK disjoint_compl_right)
  have e1 : gibbsRoot Ki * NormedSpace.exp ((1 / 2 : ℂ) • Ki) = 1 := EvoAux.exp_neg_mul_exp Ki (1 / 2)
  have e2 : NormedSpace.exp ((1 / 2 : ℂ) • Ki) * gibbsRoot Ki = 1 := EvoAux.exp_mul_exp_neg Ki (1 / 2)
  have e3 : gibbsRoot Ko * NormedSpace.exp ((1 / 2 : ℂ) • Ko) = 1 := EvoAux.exp_neg_mul_exp Ko (1 / 2)
  have e4 : NormedSpace.exp ((1 / 2 : ℂ) • Ko) * gibbsRoot Ko = 1 := EvoAux.exp_mul_exp_neg Ko (1 / 2)
  have hSi : SupportedOn Q (gibbsRoot Ki) := (hi.smul _).exp
  have hTi : SupportedOn Q (NormedSpace.exp ((1 / 2 : ℂ) • Ki)) := (hi.smul _).exp
  have hTo : SupportedOn Qᶜ (NormedSpace.exp ((1 / 2 : ℂ) • Ko)) := (ho.smul _).exp
  have hSo' : SupportedOn Qᶜ (gibbsRoot Ko') := (ho'.smul _).exp
  rw [hc ho] at h
  rw [hc ho']
  generalize gibbsRoot Ki = Si at *
  generalize NormedSpace.exp ((1 / 2 : ℂ) • Ki) = Ti at *
  generalize gibbsRoot Ko = So at *
  generalize NormedSpace.exp ((1 / 2 : ℂ) • Ko) = To at *
  generalize gibbsRoot Ko' = So' at *
  have h1 : Ti * X * Si = So * Y * To := by
    calc Ti * X * Si = Ti * (X * (Si * So)) * To := by
          simp only [Matrix.mul_assoc, e3, Matrix.mul_one]
      _ = (Ti * Si) * So * Y * To := by rw [h]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [e2, Matrix.one_mul]
  have h2 : Ti * expect Qᶜ X * Si = expect Qᶜ Y := by
    have h3 := congrArg (expect Qᶜ) h1
    rwa [expect_mul_mul (by rwa [compl_compl]) (by rwa [compl_compl]), expect_mul_comm hTo,
      ← Matrix.mul_assoc To, e4, Matrix.one_mul] at h3
  have h4 : So' * expect Qᶜ Y = expect Qᶜ Y * So' :=
    hSo'.mul_comm (supportedOn_expect_compl Q Y) disjoint_compl_left
  calc expect Qᶜ X * (Si * So') = (Si * Ti) * expect Qᶜ X * Si * So' := by
        rw [e1, Matrix.one_mul, Matrix.mul_assoc]
    _ = Si * (Ti * expect Qᶜ X * Si) * So' := by simp only [Matrix.mul_assoc]
    _ = Si * (expect Qᶜ Y * So') := by rw [h2, Matrix.mul_assoc]
    _ = _ := by rw [← h4, Matrix.mul_assoc]

end PartialTrace

section Linked
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The ratio `T = U V⁻¹` of the two factors of an exact restoration satisfies `T† R = R T` for the root
`R = e^{-K/2}` before the restoration. -/
theorem twist_linked {K P : Matrix n n ℂ} (hK : K.IsHermitian) (hP : P.IsHermitian) :
    (stepU K P * stepVi K P)ᴴ * gibbsRoot K = gibbsRoot K * (stepU K P * stepVi K P) := by
  have h1 := step_relation hK hP
  have hU : (stepU K P)ᴴ * stepU K P = 1 := (stepU_mem_unitary hK hP).1
  have hV := stepV_mul_stepVi hK hP
  have hR := Restoration.gibbsRoot_isHermitian hK
  have hR' := Restoration.gibbsRoot_isHermitian (hK.add hP)
  generalize stepU K P = U at *
  generalize stepV K P = W at *
  generalize stepVi K P = Wi at *
  generalize gibbsRoot K = R at *
  generalize gibbsRoot (K + P) = R' at *
  have e : R = U * R' * Wi := by rw [h1, Matrix.mul_assoc, hV, Matrix.mul_one]
  have e' : R = Wiᴴ * R' * Uᴴ := by
    rw [← hR, e, conjTranspose_mul, conjTranspose_mul, hR', Matrix.mul_assoc]
  calc (U * Wi)ᴴ * R = Wiᴴ * (Uᴴ * U) * R' * Wi := by
        rw [conjTranspose_mul]; nth_rewrite 1 [e]; simp only [Matrix.mul_assoc]
    _ = Wiᴴ * R' * (Uᴴ * U) * Wi := by rw [hU, Matrix.mul_one, Matrix.mul_one]
    _ = _ := by conv_rhs => rw [e']
                simp only [Matrix.mul_assoc]

/-- **Eqs. (217) and (218).** From the exact relation `U R = S V` and `T† R = R T` one obtains the link
`X S = S Y` for `X = (V T V⁻¹)†` and `Y = U T U†`. -/
theorem linked_of_exact {U W Wi R S T : Matrix n n ℂ} (hU : Uᴴ * U = 1) (hW : W * Wi = 1)
    (h : U * R = S * W) (hS : Sᴴ = S) (hR : Rᴴ = R) (hT : Tᴴ * R = R * T) :
    (W * T * Wi)ᴴ * S = S * (U * T * Uᴴ) := by
  have e : S = Wiᴴ * R * Uᴴ := by
    have e1 : S = U * R * Wi := by rw [h, Matrix.mul_assoc, hW, Matrix.mul_one]
    rw [← hS, e1, conjTranspose_mul, conjTranspose_mul, hR, Matrix.mul_assoc]
  have hW' : Wᴴ * Wiᴴ = 1 := by
    rw [← conjTranspose_mul, mul_eq_one_comm.mp hW, conjTranspose_one]
  calc (W * T * Wi)ᴴ * S = Wiᴴ * Tᴴ * (Wᴴ * Wiᴴ) * R * Uᴴ := by
        rw [conjTranspose_mul, conjTranspose_mul, e]; simp only [Matrix.mul_assoc]
    _ = Wiᴴ * (Tᴴ * R) * Uᴴ := by rw [hW', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Wiᴴ * R * (Uᴴ * U) * T * Uᴴ := by
        rw [hT, hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [e]; simp only [Matrix.mul_assoc]

end Linked

section Split
variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {q : ℕ} {σ : Schedule V ι}
  {k : σ.Ops q} {A : ι → Prop} [DecidablePred A] {X Y : Finset V}

/-- If the nonzero operators fall into two groups with disjoint supports, the product of the gates of a rule
splits. -/
theorem prod_eq_keep_mul_keep (R : GateRule σ q) (hXY : Disjoint X Y)
    (h : ∀ c ∈ σ.atoms, k c ≠ 0 → A c ∧ σ.S c ⊆ X ∨ ¬ A c ∧ σ.S c ⊆ Y) :
    R.prod k = R.prod (k.keep A) * R.prod (k.keep fun c => ¬ A c) ∧
      SupportedOn X (R.prod (k.keep A)) ∧ SupportedOn Y (R.prod (k.keep fun c => ¬ A c)) := by
  have h1 : ∀ c ∈ σ.atoms, k c ≠ 0 → decide (A c) ∈ [true, false] ∧
      σ.S c ⊆ (fun b : Bool => cond b X Y) (decide (A c)) := fun c hc h0 => by
    rcases h c hc h0 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [decide_eq_true h2]; exact ⟨by decide, h3⟩
    · rw [decide_eq_false h2]; exact ⟨by decide, h3⟩
  have hX : [true, false].Pairwise fun i j => Disjoint ((fun b : Bool => cond b X Y) i)
      ((fun b : Bool => cond b X Y) j) :=
    List.pairwise_cons.mpr ⟨fun b hb => by rw [List.mem_singleton.mp hb]; exact hXY,
      List.pairwise_singleton _ _⟩
  have h2 := GateRule.prod_eq_prod_keep (R := R) (by decide) hX h1
  have e1 : (k.keep fun c => decide (A c) = true) = k.keep A :=
    Schedule.Ops.keep_congr fun c => by rw [decide_eq_true_eq]
  have e2 : (k.keep fun c => decide (A c) = false) = k.keep fun c => ¬ A c :=
    Schedule.Ops.keep_congr fun c => by rw [decide_eq_false_iff_not]
  rw [List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton, e1, e2] at h2
  refine ⟨h2, GateRule.supportedOn_prod fun c hc h0 => ?_, GateRule.supportedOn_prod fun c hc h0 => ?_⟩
  · by_cases h3 : A c
    · rw [Schedule.Ops.keep_of_pos h3] at h0
      exact ((h c hc h0).resolve_right fun h => h.1 h3).2
    · exact absurd (Schedule.Ops.keep_of_neg h3) h0
  · by_cases h3 : A c
    · exact absurd (Schedule.Ops.keep_of_neg (A := fun c => ¬ A c) (not_not.mpr h3)) h0
    · rw [Schedule.Ops.keep_of_pos (A := fun c => ¬ A c) h3] at h0
      exact ((h c hc h0).resolve_left fun h => h3 h.1).2

/-- In this case the amplitude splits as well. -/
theorem amp_eq_keep_mul_keep (L R : GateRule σ q) (hXY : Disjoint X Y)
    (h : ∀ c ∈ σ.atoms, k c ≠ 0 → A c ∧ σ.S c ⊆ X ∨ ¬ A c ∧ σ.S c ⊆ Y) :
    L.amp R k = L.amp R (k.keep A) * L.amp R (k.keep fun c => ¬ A c) ∧
      SupportedOn X (L.amp R (k.keep A)) ∧ SupportedOn Y (L.amp R (k.keep fun c => ¬ A c)) := by
  have h1 : ∀ c ∈ σ.atoms, k c ≠ 0 → decide (A c) ∈ [true, false] ∧
      σ.S c ⊆ (fun b : Bool => cond b X Y) (decide (A c)) := fun c hc h0 => by
    rcases h c hc h0 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [decide_eq_true h2]; exact ⟨by decide, h3⟩
    · rw [decide_eq_false h2]; exact ⟨by decide, h3⟩
  have hX : [true, false].Pairwise fun i j => Disjoint ((fun b : Bool => cond b X Y) i)
      ((fun b : Bool => cond b X Y) j) :=
    List.pairwise_cons.mpr ⟨fun b hb => by rw [List.mem_singleton.mp hb]; exact hXY,
      List.pairwise_singleton _ _⟩
  have h2 := GateRule.amp_eq_prod_keep (by decide) hX h1 L R
  have e1 : (k.keep fun c => decide (A c) = true) = k.keep A :=
    Schedule.Ops.keep_congr fun c => by rw [decide_eq_true_eq]
  have e2 : (k.keep fun c => decide (A c) = false) = k.keep fun c => ¬ A c :=
    Schedule.Ops.keep_congr fun c => by rw [decide_eq_false_iff_not]
  rw [List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton, e1, e2] at h2
  refine ⟨h2, GateRule.supportedOn_amp fun c hc h0 => ?_, GateRule.supportedOn_amp fun c hc h0 => ?_⟩
  · by_cases h3 : A c
    · rw [Schedule.Ops.keep_of_pos h3] at h0
      exact ((h c hc h0).resolve_right fun h => h.1 h3).2
    · exact absurd (Schedule.Ops.keep_of_neg h3) h0
  · by_cases h3 : A c
    · exact absurd (Schedule.Ops.keep_of_neg (A := fun c => ¬ A c) (not_not.mpr h3)) h0
    · rw [Schedule.Ops.keep_of_pos (A := fun c => ¬ A c) h3] at h0
      exact ((h c hc h0).resolve_left fun h => h3 h.1).2

/-- In this case an operator on the first set only sees the first group. -/
theorem conj_keep (R : GateRule σ q) (hXY : Disjoint X Y)
    (h : ∀ c ∈ σ.atoms, k c ≠ 0 → A c ∧ σ.S c ⊆ X ∨ ¬ A c ∧ σ.S c ⊆ Y) {T : Op V q}
    (hT : SupportedOn X T) :
    R.prod k * T * R.prodInv k = R.prod (k.keep A) * T * R.prodInv (k.keep A) ∧
      R.prodInv k * T * R.prod k = R.prodInv (k.keep A) * T * R.prod (k.keep A) := by
  obtain ⟨e, h1, h2⟩ := prod_eq_keep_mul_keep R hXY h
  have a1 := R.prod_mul_prodInv (k.keep A)
  have a2 := R.prodInv_mul_prod (k.keep A)
  have b1 := R.prod_mul_prodInv (k.keep fun c => ¬ A c)
  have b2 := R.prodInv_mul_prod (k.keep fun c => ¬ A c)
  have c1 := R.prodInv_mul_prod k
  have e' : R.prodInv k = R.prodInv (k.keep fun c => ¬ A c) * R.prodInv (k.keep A) := by
    calc R.prodInv k = R.prodInv k * (R.prod (k.keep A) * (R.prod (k.keep fun c => ¬ A c) *
          R.prodInv (k.keep fun c => ¬ A c)) * R.prodInv (k.keep A)) := by
          rw [b1, Matrix.mul_one, a1, Matrix.mul_one]
      _ = R.prodInv k * (R.prod (k.keep A) * R.prod (k.keep fun c => ¬ A c)) *
          (R.prodInv (k.keep fun c => ¬ A c) * R.prodInv (k.keep A)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← e, c1, Matrix.one_mul]
  have h1' := h1.of_mul_eq_one a1
  rw [e', e]
  generalize R.prod (k.keep A) = M at *
  generalize R.prodInv (k.keep A) = Mi at *
  generalize R.prod (k.keep fun c => ¬ A c) = N at *
  generalize R.prodInv (k.keep fun c => ¬ A c) = Ni at *
  constructor
  · calc M * N * T * (Ni * Mi) = M * (N * T) * Ni * Mi := by simp only [Matrix.mul_assoc]
      _ = M * T * (N * Ni) * Mi := by
          rw [h2.mul_comm hT hXY.symm]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [b1, Matrix.mul_one]
  · calc Ni * Mi * T * (M * N) = Ni * ((Mi * T * M) * N) := by simp only [Matrix.mul_assoc]
      _ = Ni * N * (Mi * T * M) := by
          rw [((h1'.mul hT).mul h1).mul_comm h2 hXY]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [b2, Matrix.one_mul]

end Split

section UnitGate
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

open Classical in
/-- An invertible matrix as a gate. If the matrix is not invertible, the identity is used instead. -/
def unitGate (Z : Finset V) (M : Op V q) (hM : SupportedOn Z M) : Gate V q :=
  if h : IsUnit M then Gate.ofMulEqOne Z M M⁻¹ hM
    (mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp h)) else Gate.idle Z

variable {Z : Finset V} {M : Op V q} (hM : SupportedOn Z M)

theorem unitGate_supp : (unitGate Z M hM).supp = Z := by unfold unitGate; split_ifs <;> rfl

theorem unitGate_op (h : IsUnit M) : (unitGate Z M hM).op = M := by rw [unitGate, dif_pos h]; rfl

theorem unitGate_op_of_not (h : ¬ IsUnit M) : (unitGate Z M hM).op = 1 := by rw [unitGate, dif_neg h]; rfl

/-- The matrix of the gate depends on the matrix `M` only. -/
theorem unitGate_congr {Z' : Finset V} {M' : Op V q} (hM' : SupportedOn Z' M') (h : M' = M) :
    (unitGate Z' M' hM').op = (unitGate Z M hM).op := by
  subst h
  by_cases h1 : IsUnit M'
  · rw [unitGate_op _ h1, unitGate_op _ h1]
  · rw [unitGate_op_of_not _ h1, unitGate_op_of_not _ h1]

theorem supportedOn_unitGate {X : Finset V} (hX : SupportedOn X M) : SupportedOn X (unitGate Z M hM).op := by
  by_cases h1 : IsUnit M
  · rw [unitGate_op _ h1]; exact hX
  · rw [unitGate_op_of_not _ h1]; exact SupportedOn.one X

end UnitGate

end OrientedBase

open OrientedBase

/-- The inverse gates of a rule. -/
def GateRule.symm {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {q : ℕ} {σ : Schedule V ι}
    (R : GateRule σ q) : GateRule σ q where
  toLayout := R.toLayout
  gate k a := (R.gate k a).symm
  gate_supp := R.gate_supp
  gate_congr k k' a ha h := Gate.inv_eq_of_op_eq (R.gate_congr k k' a ha h)
  gate_idle k a ha h := by
    have h1 := (R.gate k a).op_inv
    rwa [R.gate_idle k a ha h, Matrix.one_mul] at h1
  gate_inside k a ha X h := (R.gate_inside k a ha X h).of_mul_eq_one (R.gate k a).op_inv
  gate_split k a ha A _ X Y hXY hA h := Gate.inv_eq_of_op_eq (R.gate_split k a ha A X Y hXY hA h)

open OrientedBase Schedule

/-! ### Patches -/

/-- **Patches for the anchors of a schedule** with the regions `Ω a`. For every anchor `a` there is a set
`patch a` that contains the region, and a set `core a`. The gates of Lemma 13 only use the atoms in the patch.
The conditions for the exact identity are stated in `Schedule.Patches.Fits`. -/
structure Schedule.Patches {V ι : Type*} [DecidableEq V] [DecidableEq ι] (σ : Schedule V ι)
    (Ω : ι → Finset V) where
  /-- The set of the matrices in the middle, a union of whole cells. -/
  core : ι → Finset V
  /-- The set of the atoms that enter the gate. -/
  patch : ι → Finset V
  subset : ∀ a ∈ σ.order, σ.S a ⊆ Ω a
  region_subset : ∀ a ∈ σ.order, Ω a ⊆ patch a

/-- **The patch of `a` is large enough.**
* `root`: the core does not cut the support of a root atom. It consists of whole cells.
* `back`: the core contains everything that is reached from `Ω a` along the anchors in the reversed order.
* `forth`: the patch contains everything that is reached from the core along the anchors. -/
structure Schedule.Patches.Fits {V ι : Type*} [DecidableEq V] [DecidableEq ι] {σ : Schedule V ι}
    {Ω : ι → Finset V} (Q : σ.Patches Ω) (a : ι) : Prop where
  root : ∀ c ∈ σ.root, σ.S c ⊆ Q.core a ∨ Disjoint (σ.S c) (Q.core a)
  back : Ω a ∪ suppUnion Ω (reached Ω (fun _ => False) σ.order.reverse (Ω a)) ⊆ Q.core a
  forth : Q.core a ∪ suppUnion Ω (reached Ω (fun _ => False) σ.order (Q.core a)) ⊆ Q.patch a

section LinkOf
variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {q : ℕ} {σ : Schedule V ι}

/-- An operator `T` is moved to the middle by the products of the rule `R'`, restricted to `C` by a partial
trace, and moved back by the products of the rule `R`. -/
def OrientedBase.linkOf (R R' : GateRule σ q) (C : Finset V) (k : σ.Ops q) (T : Op V q) : Op V q :=
  R.prodInv k * expect Cᶜ (R'.prod k * T * R'.prodInv k) * R.prod k

variable {R R' : GateRule σ q} {C : Finset V} {k : σ.Ops q} {T : Op V q} {X Y : Finset V}

theorem OrientedBase.linkOf_one : linkOf R R' C k 1 = 1 := by
  rw [linkOf, Matrix.mul_one, GateRule.prod_mul_prodInv, expect_one, Matrix.mul_one,
    GateRule.prodInv_mul_prod]

theorem OrientedBase.supportedOn_expect_of (h : SupportedOn X T) (C : Finset V) :
    SupportedOn X (expect C T) := (h.expect C).mono sdiff_subset

theorem OrientedBase.supportedOn_middle (h : ∀ c ∈ σ.atoms, k c ≠ 0 → σ.S c ⊆ X)
    (hT : SupportedOn X T) (R' : GateRule σ q) :
    SupportedOn X (R'.prod k * T * R'.prodInv k) := by
  have h1 := GateRule.supportedOn_prod (R := R') h
  exact (h1.mul hT).mul (h1.of_mul_eq_one (R'.prod_mul_prodInv k))

theorem OrientedBase.supportedOn_linkOf (h : ∀ c ∈ σ.atoms, k c ≠ 0 → σ.S c ⊆ X)
    (hT : SupportedOn X T) : SupportedOn X (linkOf R R' C k T) := by
  have h1 := GateRule.supportedOn_prod (R := R) h
  exact ((h1.of_mul_eq_one (R.prod_mul_prodInv k)).mul
    (supportedOn_expect_of (supportedOn_middle h hT R') _)).mul h1

/-- The operators of a separate group do not matter. -/
theorem OrientedBase.linkOf_keep {A : ι → Prop} [DecidablePred A] (hXY : Disjoint X Y)
    (h : ∀ c ∈ σ.atoms, k c ≠ 0 → A c ∧ σ.S c ⊆ X ∨ ¬ A c ∧ σ.S c ⊆ Y) (hT : SupportedOn X T) :
    linkOf R R' C (k.keep A) T = linkOf R R' C k T := by
  have h1 : ∀ c ∈ σ.atoms, (k.keep A) c ≠ 0 → σ.S c ⊆ X := fun c hc h0 => by
    by_cases h3 : A c
    · rw [Ops.keep_of_pos h3] at h0
      exact ((h c hc h0).resolve_right fun h => h.1 h3).2
    · exact absurd (Ops.keep_of_neg h3) h0
  rw [linkOf, linkOf, (conj_keep R' hXY h hT).1,
    (conj_keep R hXY h (supportedOn_expect_of (supportedOn_middle h1 hT R') _)).2]

end LinkOf

/-- The steps with exact real-time evolution as a gate rule. -/
def Schedule.exactRule {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {q : ℕ}
    (σ : Schedule V ι) {ν : ℝ → ℂ} (hν : RapidKernel ν) : GateRule σ q :=
  flowRule σ (fun _ => univ) (fun _ _ => subset_univ _) hν

namespace Schedule.Patches

variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {q : ℕ} {σ : Schedule V ι}
  {Ω : ι → Finset V} (Q : σ.Patches Ω)

omit [Fintype V] in
theorem subset_patch : ∀ a ∈ σ.order, σ.S a ⊆ Q.patch a := fun a ha =>
  (Q.subset a ha).trans (Q.region_subset a ha)

/-- The gates of the corrected rules at `a` act on the patch and depend on `a` and on the atoms that are
present and have supports in the patch. -/
def layout : σ.Layout := σ.flowLayout Q.patch Q.subset_patch

variable {ν : ℝ → ℂ} (hν : RapidKernel ν) (k : σ.Ops q) (a : ι)

/-- The operators that are present on the patch of `a` before `a` is restored. -/
def near : σ.Ops q := k.keep fun c => c ∈ σ.before a ∧ σ.S c ⊆ Q.patch a

/-- The ratio `U V⁻¹` of the exact step that restores `a` on the patch. -/
def twist : Op V q := stepU (Q.near k a).K (k a) * stepVi (Q.near k a).K (k a)

/-- The steps with restricted real-time evolution as a gate rule. -/
def stepRule : GateRule σ q := flowRule σ Ω Q.subset hν

/-- **The linked matrices of Eq. (219)**, after the coordinate change by the restricted products. For the
kernel of the left steps this is close to `U V⁻¹` and gives `C = U⁻¹ link`. For the kernel of the right steps
it gives `P† = link V`. -/
def link : Op V q :=
  linkOf (Q.stepRule hν) (σ.exactRule hν) (Q.core a) (Q.near k a) (Q.twist k a)

variable {k a}

omit [Fintype V] in
theorem near_ne_zero {c : ι} (h : Q.near k a c ≠ 0) :
    c ∈ σ.before a ∧ σ.S c ⊆ Q.patch a ∧ k c ≠ 0 := by
  by_cases h1 : c ∈ σ.before a ∧ σ.S c ⊆ Q.patch a
  · rw [near, Ops.keep_of_pos (A := fun c => c ∈ σ.before a ∧ σ.S c ⊆ Q.patch a) h1] at h
    exact ⟨h1.1, h1.2, h⟩
  · exact absurd (Ops.keep_of_neg (A := fun c => c ∈ σ.before a ∧ σ.S c ⊆ Q.patch a) h1) h

omit [Fintype V] in
theorem near_of_mem {c : ι} (h1 : c ∈ σ.before a) (h2 : σ.S c ⊆ Q.patch a) : Q.near k a c = k c :=
  Ops.keep_of_pos (A := fun c => c ∈ σ.before a ∧ σ.S c ⊆ Q.patch a) ⟨h1, h2⟩

omit [Fintype V] in
theorem near_of_notMem {c : ι} (h1 : c ∉ σ.before a) : Q.near k a c = 0 :=
  Ops.keep_of_neg (A := fun c => c ∈ σ.before a ∧ σ.S c ⊆ Q.patch a) fun h => h1 h.1

omit [Fintype V] in
theorem mem_data {c : ι} (h1 : c ∈ σ.before a) (h2 : σ.S c ⊆ Q.patch a) : c ∈ Q.layout.data a :=
  mem_filter.mpr ⟨mem_insert_of_mem h1, h2⟩

omit [Fintype V] in
theorem near_congr {k' : σ.Ops q} (h : ∀ c ∈ Q.layout.data a, k' c = k c) :
    Q.near k' a = Q.near k a := by
  ext1 c
  by_cases h1 : c ∈ σ.before a ∧ σ.S c ⊆ Q.patch a
  · rw [Q.near_of_mem h1.1 h1.2, Q.near_of_mem h1.1 h1.2, h c (Q.mem_data h1.1 h1.2)]
  · rw [near, near, Ops.keep_of_neg (A := fun c => c ∈ σ.before a ∧ σ.S c ⊆ Q.patch a) h1,
      Ops.keep_of_neg (A := fun c => c ∈ σ.before a ∧ σ.S c ⊆ Q.patch a) h1]

omit [Fintype V] in
theorem near_keep {A : ι → Prop} [DecidablePred A] : Q.near (k.keep A) a = (Q.near k a).keep A := by
  rw [near, near, Ops.keep_keep, Ops.keep_keep]
  exact Ops.keep_congr fun c => and_comm

variable (k a) in
omit [Fintype V] in
theorem near_K_isHermitian : (Q.near k a).K.IsHermitian := (Q.near k a).sum_isHermitian _

theorem supportedOn_twist {X : Finset V} (h : ∀ c ∈ σ.atoms, Q.near k a c ≠ 0 → σ.S c ⊆ X)
    (ha : SupportedOn X (k a)) : SupportedOn X (Q.twist k a) :=
  (supportedOn_stepU (Q.near_K_isHermitian k a) (k.herm a) (Ops.supportedOn_sum h) ha).mul
    (supportedOn_stepVi (Q.near_K_isHermitian k a) (k.herm a) (Ops.supportedOn_sum h) ha)

theorem supportedOn_link_of {X : Finset V} (h : ∀ c ∈ σ.atoms, Q.near k a c ≠ 0 → σ.S c ⊆ X)
    (ha : SupportedOn X (k a)) : SupportedOn X (Q.link hν k a) :=
  supportedOn_linkOf h (Q.supportedOn_twist h ha)

variable (k a) in
theorem supportedOn_link : SupportedOn (Q.patch a ∪ σ.S a) (Q.link hν k a) :=
  Q.supportedOn_link_of hν (fun _ _ h => (Q.near_ne_zero h).2.1.trans subset_union_left)
    ((k.supp a).mono subset_union_right)

theorem twist_of_zero (h : k a = 0) : Q.twist k a = 1 := by
  rw [twist, h, stepU, stepVi, RegularAmplitude.stepGen_zero, RegularAmplitude.stepGen_zero,
    RegularAmplitude.prop_zero_gen, Matrix.one_mul]
  have h1 := prop_mul_propInv (A := fun _ => (0 : Op V q)) continuous_const 1
  rwa [RegularAmplitude.prop_zero_gen, Matrix.one_mul] at h1

theorem link_of_zero (h : k a = 0) : Q.link hν k a = 1 := by
  rw [link, Q.twist_of_zero h, linkOf_one]

theorem link_congr {k' : σ.Ops q} (h : ∀ c ∈ Q.layout.data a, k' c = k c) (ha : k' a = k a) :
    Q.link hν k' a = Q.link hν k a := by
  rw [link, link, twist, twist, Q.near_congr h, ha]

/-- A separate group of operators does not enter the linked matrices. -/
theorem link_keep {A : ι → Prop} [DecidablePred A] {X Y : Finset V} (hXY : Disjoint X Y) (hA : A a)
    (h : ∀ c ∈ σ.atoms, Q.near k a c ≠ 0 → A c ∧ σ.S c ⊆ X ∨ ¬ A c ∧ σ.S c ⊆ Y)
    (ha : SupportedOn X (k a)) : Q.link hν (k.keep A) a = Q.link hν k a := by
  set kn := Q.near k a with hkn
  have h1 : ∀ c ∈ σ.atoms, (kn.keep A) c ≠ 0 → σ.S c ⊆ X := fun c hc h0 => by
    by_cases h3 : A c
    · rw [Ops.keep_of_pos h3] at h0
      exact ((h c hc h0).resolve_right fun h => h.1 h3).2
    · exact absurd (Ops.keep_of_neg h3) h0
  have h2 : ∀ c ∈ σ.atoms, (kn.keep fun c => ¬ A c) c ≠ 0 → σ.S c ⊆ Y := fun c hc h0 => by
    by_cases h3 : A c
    · exact absurd (Ops.keep_of_neg (A := fun c => ¬ A c) (not_not.mpr h3)) h0
    · rw [Ops.keep_of_pos (A := fun c => ¬ A c) h3] at h0
      exact ((h c hc h0).resolve_left fun h => h3 h.1).2
  have eK : kn.K = (kn.keep A).K + (kn.keep fun c => ¬ A c).K := by
    rw [Ops.K, Ops.K, Ops.K, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    change kn c = (if A c then kn c else 0) + if ¬ A c then kn c else 0
    by_cases h1 : A c <;> simp [h1]
  have hB : SupportedOn Y (kn.keep fun c => ¬ A c).K := Ops.supportedOn_sum h2
  have hAX : SupportedOn X (kn.keep A).K := Ops.supportedOn_sum h1
  have hs : ∀ ν : ℝ → ℂ, stepGen ν kn.K (k a) = stepGen ν (kn.keep A).K (k a) := fun ν => by
    rw [eK]
    exact Restoration.stepGen_add_eq ν (hB.commute hAX hXY.symm) (hB.commute ha hXY.symm)
  have hT : Q.twist (k.keep A) a = Q.twist k a := by
    rw [twist, twist, Q.near_keep, Ops.keep_of_pos hA, ← hkn, stepU, stepU, stepVi, stepVi, hs, hs]
  have hTX : SupportedOn X (Q.twist k a) := by
    rw [← hT, twist, Q.near_keep, Ops.keep_of_pos hA]
    exact (supportedOn_stepU ((kn.keep A).sum_isHermitian _) (k.herm a) hAX ha).mul
      (supportedOn_stepVi ((kn.keep A).sum_isHermitian _) (k.herm a) hAX ha)
  rw [link, link, hT, Q.near_keep]
  exact linkOf_keep hXY h hTX

variable (k a) in
/-- **The deviation of a linked matrix.** `U⁻¹ link V` for the unitary step `U` and the right step `V` at `a`.
It is close to the identity if the operators near `a` are not too large. -/
def dev : Op V q :=
  ((Q.stepRule rapid_A).gate k a).inv * Q.link hν k a * ((Q.stepRule rapid_F).gate k a).op

theorem supportedOn_dev_of {X : Finset V} (h₁ : SupportedOn X ((Q.stepRule rapid_A).gate k a).op)
    (h₂ : SupportedOn X (Q.link hν k a)) (h₃ : SupportedOn X ((Q.stepRule rapid_F).gate k a).op) :
    SupportedOn X (Q.dev hν k a) :=
  ((h₁.of_mul_eq_one ((Q.stepRule rapid_A).gate k a).op_inv).mul h₂).mul h₃

variable (k a) in
theorem supportedOn_dev : SupportedOn (Q.patch a ∪ (Ω a ∪ σ.S a)) (Q.dev hν k a) :=
  Q.supportedOn_dev_of hν (((Q.stepRule rapid_A).gate k a).supp_op.mono subset_union_right)
    ((Q.supportedOn_link hν k a).mono (union_subset_union Subset.rfl subset_union_right))
    (((Q.stepRule rapid_F).gate k a).supp_op.mono subset_union_right)

omit [Fintype V] in
theorem data_subset (ha : a ∈ σ.order) :
    (σ.flowLayout Ω Q.subset).data a ⊆ Q.layout.data a := fun c hc => by
  obtain ⟨h1, h2⟩ := mem_filter.mp hc
  exact mem_filter.mpr ⟨h1, h2.trans (Q.region_subset _ ha)⟩

/-- **The deviations as a gate rule**, for either kernel. If the deviation is not invertible the identity is
used instead. This condition only depends on the operators in the patch, so the rule obeys the laws of a gate
rule for all operators. -/
def devRule : GateRule σ q where
  toLayout := Q.layout
  gate k a := unitGate (Q.patch a ∪ (Ω a ∪ σ.S a)) (Q.dev hν k a) (Q.supportedOn_dev hν k a)
  gate_supp k a ha := by
    rw [unitGate_supp]
    exact union_subset Subset.rfl (union_subset (Q.region_subset _ ha) (Q.subset_patch a ha))
  gate_congr k k' a ha h := by
    have h1 := fun {ν : ℝ → ℂ} (hν : RapidKernel ν) => (Q.stepRule hν).gate_congr k k' a ha fun c hc =>
      h c (Q.data_subset ha hc)
    refine unitGate_congr _ _ ?_
    rw [dev, dev, Q.link_congr hν h (h a (Q.layout.self_mem a ha)), h1 rapid_F,
      Gate.inv_eq_of_op_eq (h1 rapid_A)]
  gate_idle k a ha h := by
    have h1 := (Q.stepRule rapid_A).symm.gate_idle k a ha h
    have h2 : ((Q.stepRule rapid_A).gate k a).inv = 1 := h1
    have h3 : Q.dev hν k a = 1 := by
      rw [dev, Q.link_of_zero hν h, h2, (Q.stepRule rapid_F).gate_idle k a ha h, Matrix.one_mul,
        Matrix.one_mul]
    rw [unitGate_op _ (h3 ▸ isUnit_one), h3]
  gate_inside k a ha X h := by
    have h1 := fun {ν : ℝ → ℂ} (hν : RapidKernel ν) => (Q.stepRule hν).gate_inside k a ha X fun c hc =>
      h c (Q.data_subset ha hc)
    refine supportedOn_unitGate _ (Q.supportedOn_dev_of hν (h1 rapid_A) ?_ (h1 rapid_F))
    refine Q.supportedOn_link_of hν (fun c _ h0 => ?_) ?_
    · obtain ⟨h1, h2, h3⟩ := Q.near_ne_zero h0
      exact h c (Q.mem_data h1 h2) h3
    · by_cases h0 : k a = 0
      · rw [h0]; exact supportedOn_zero _
      · exact (k.supp a).mono (h a (Q.layout.self_mem a ha) h0)
  gate_split k a ha A _ X Y hXY hA h := by
    have h1 := fun {ν : ℝ → ℂ} (hν : RapidKernel ν) => (Q.stepRule hν).gate_split k a ha A X Y hXY hA
      fun c hc => h c (Q.data_subset ha hc)
    have h2 : Q.link hν (k.keep A) a = Q.link hν k a := by
      refine Q.link_keep hν hXY hA (fun c _ h0 => ?_) ?_
      · obtain ⟨h1, h2, h3⟩ := Q.near_ne_zero h0
        exact h c (Q.mem_data h1 h2) h3
      · by_cases h0 : k a = 0
        · rw [h0]; exact supportedOn_zero _
        · exact (k.supp a).mono ((h a (Q.layout.self_mem a ha) h0).resolve_right fun h => h.1 hA).2
    refine unitGate_congr _ _ ?_
    rw [dev, dev, h2, h1 rapid_F, Gate.inv_eq_of_op_eq (h1 rapid_A)]

/-- **The corrections of the right gates in Lemma 13**, as a gate rule. With the deviation `D = U⁻¹ link V`
the correction is `D⁻¹`. -/
def correction : GateRule σ q := (Q.devRule rapid_A).symm

/-- **The right gates of Lemma 13**, as the product of the right steps and the corrections. The gate at `a` is
`C⁻¹ = link⁻¹ U`, for the unitary step `U` at `a`. -/
def rightRule : GateRule σ q := (Q.stepRule rapid_F).mul Q.correction

/-- **The physical gates of Lemma 13**, as the product of the unitary steps and the deviations. The gate at
`a` is `P† = link V`, for the right step `V` at `a`. -/
def leftRule : GateRule σ q := (Q.stepRule rapid_A).mul (Q.devRule rapid_F)

theorem devRule_op (h : IsUnit (Q.dev hν k a)) : ((Q.devRule hν).gate k a).op = Q.dev hν k a :=
  unitGate_op _ h

theorem rightRule_op (h : IsUnit (Q.dev rapid_A k a)) :
    Q.link rapid_A k a * (Q.rightRule.gate k a).op = ((Q.stepRule rapid_A).gate k a).op := by
  have h1 := ((Q.devRule rapid_A).gate k a).op_inv
  rw [Q.devRule_op rapid_A h, dev] at h1
  change Q.link rapid_A k a * (((Q.stepRule rapid_F).gate k a).op * ((Q.devRule rapid_A).gate k a).inv) = _
  generalize ((Q.devRule rapid_A).gate k a).inv = D at *
  have h2 := ((Q.stepRule rapid_A).gate k a).op_inv
  calc _ = (((Q.stepRule rapid_A).gate k a).op * ((Q.stepRule rapid_A).gate k a).inv) *
        (Q.link rapid_A k a * (((Q.stepRule rapid_F).gate k a).op * D)) := by rw [h2, Matrix.one_mul]
    _ = ((Q.stepRule rapid_A).gate k a).op * (((Q.stepRule rapid_A).gate k a).inv * Q.link rapid_A k a *
          ((Q.stepRule rapid_F).gate k a).op * D) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, Matrix.mul_one]

theorem leftRule_op (h : IsUnit (Q.dev rapid_F k a)) :
    (Q.leftRule.gate k a).op = Q.link rapid_F k a * ((Q.stepRule rapid_F).gate k a).op := by
  change ((Q.stepRule rapid_A).gate k a).op * ((Q.devRule rapid_F).gate k a).op = _
  have h2 := ((Q.stepRule rapid_A).gate k a).op_inv
  rw [Q.devRule_op rapid_F h, dev]
  calc _ = (((Q.stepRule rapid_A).gate k a).op * ((Q.stepRule rapid_A).gate k a).inv) *
        (Q.link rapid_F k a * ((Q.stepRule rapid_F).gate k a).op) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h2, Matrix.one_mul]

/-- The regions of the right gates are the patches. -/
theorem rightRule_region {a : ι} (ha : a ∈ σ.order) : (Q.rightRule (q := q)).Ω a = Q.patch a :=
  union_eq_right.mpr (Q.region_subset _ ha)

/-- The right gate at `a` depends on `a` and on the atoms that are present and have supports in the patch. -/
theorem rightRule_data {a : ι} (ha : a ∈ σ.order) :
    (Q.rightRule (q := q)).data a = {c ∈ insert a (σ.before a) | σ.S c ⊆ Q.patch a} :=
  union_eq_right.mpr (Q.data_subset ha)

end Schedule.Patches

namespace Schedule.Patches

variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {q : ℕ} {σ : Schedule V ι}
  {Ω : ι → Finset V} (Q : σ.Patches Ω) {ν : ℝ → ℂ} (hν : RapidKernel ν) (k : σ.Ops q) {a : ι}

/-! #### The exact products -/

/-- The patchwork with the regions `Ω` and the operators `k`. -/
def work : Patchwork V q ι := ⟨σ, k, Ω, Q.subset⟩

theorem genEx_univ (a : ι) :
    (⟨σ, k, fun _ => univ, fun _ _ => subset_univ _⟩ : Patchwork V q ι).gen ν a = (Q.work k).genEx ν a := by
  have h : (⟨σ, k, fun _ => univ, fun _ _ => subset_univ _⟩ : Patchwork V q ι).Hres a =
      (Q.work k).Hex a := by
    rw [Patchwork.Hres, Patchwork.Hex]
    refine sum_congr (filter_true_of_mem fun c _ => subset_univ _) fun _ _ => rfl
  rw [Patchwork.gen, Patchwork.genEx, h]; rfl

theorem exactRule_prod : (σ.exactRule hν).prod k = propList (σ.order.map ((Q.work k).genEx ν)) := by
  have h := (⟨σ, k, fun _ => univ, fun _ _ => subset_univ _⟩ : Patchwork V q ι).propList_gen hν σ.order
  rw [List.map_congr_left fun a _ => Q.genEx_univ (ν := ν) k a] at h
  exact h.symm

theorem exactRule_prodInv :
    (σ.exactRule hν).prodInv k = propListInv (σ.order.map ((Q.work k).genEx ν)) := by
  have h := (⟨σ, k, fun _ => univ, fun _ _ => subset_univ _⟩ : Patchwork V q ι).propListInv_gen hν σ.order
  rw [List.map_congr_left fun a _ => Q.genEx_univ (ν := ν) k a] at h
  exact h.symm

/-! #### The exact identity -/

omit [Fintype V] [DecidableEq V] in
theorem before_subset {l₁ l₂ : List ι} (h : σ.order = l₁ ++ a :: l₂) {c : ι} (hc : c ∈ l₁) :
    insert c (σ.before c) ⊆ σ.before a := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hc
  have h1 : σ.order = u ++ c :: (v ++ a :: l₂) := by rw [h]; simp
  rw [before_eq h, before_eq h1]
  intro x hx
  simp only [mem_insert, mem_union, List.mem_toFinset, List.mem_append, List.mem_cons] at hx ⊢
  tauto

omit [Fintype V] [DecidableEq V] in
theorem notMem_before {l₁ l₂ : List ι} (h : σ.order = l₁ ++ a :: l₂) {c : ι} (hc : c ∈ a :: l₂) :
    c ∉ σ.before a := by
  rw [before_eq h, mem_union, not_or]
  constructor
  · exact σ.notMem_root c (by rw [h]; exact List.mem_append_right _ hc)
  · rw [List.mem_toFinset]
    exact fun h1 => List.disjoint_of_nodup_append (h ▸ σ.nodup) h1 hc

variable {k}

/-- The products on the patch only contain the gates before `a`. -/
theorem stepRule_prod_near {l₁ l₂ : List ι} (h : σ.order = l₁ ++ a :: l₂) :
    (Q.stepRule hν).prod (Q.near k a) = gprod (l₁.map ((Q.stepRule hν).gate (Q.near k a))) := by
  rw [GateRule.prod, h, List.map_append, gprod_append]
  have h1 : gprod ((a :: l₂).map ((Q.stepRule hν).gate (Q.near k a))) = 1 := by
    rw [gprod_map_congr (G' := fun _ => (Gate.idle ∅ : Gate V q)) fun c hc => ?_]
    · refine List.prod_eq_one fun M hM => ?_
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hM
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hg
      rfl
    · exact (Q.stepRule hν).gate_idle _ c (by rw [h]; exact List.mem_append_right _ hc)
        (Q.near_of_notMem (notMem_before h hc))
  rw [h1, Matrix.mul_one]

theorem stepRule_prodInv_near {l₁ l₂ : List ι} (h : σ.order = l₁ ++ a :: l₂) :
    (Q.stepRule hν).prodInv (Q.near k a) = ginv (l₁.map ((Q.stepRule hν).gate (Q.near k a))) := by
  have h1 := (Q.stepRule hν).prodInv_mul_prod (Q.near k a)
  rw [Q.stepRule_prod_near hν h] at h1
  calc (Q.stepRule hν).prodInv (Q.near k a) = (Q.stepRule hν).prodInv (Q.near k a) *
        (gprod (l₁.map ((Q.stepRule hν).gate (Q.near k a))) *
          ginv (l₁.map ((Q.stepRule hν).gate (Q.near k a)))) := by rw [gprod_mul_ginv, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- **Locality.** The coordinate change on the patch is the same as with the products of the full schedule. -/
theorem conj_near_eq (hQ : Q.Fits a) {l₁ l₂ : List ι} (h : σ.order = l₁ ++ a :: l₂) {E : Op V q}
    (hE : SupportedOn (Q.core a) E) :
    (Q.stepRule hν).prodInv (Q.near k a) * E * (Q.stepRule hν).prod (Q.near k a) =
      ginv (l₁.map ((Q.stepRule hν).gate k)) * E * gprod (l₁.map ((Q.stepRule hν).gate k)) := by
  have hl : l₁.Sublist σ.order := by rw [h]; exact List.sublist_append_left _ _
  have hS : ∀ k : σ.Ops q, ∀ c ∈ l₁, ((Q.stepRule hν).gate k c).supp ⊆ Ω c := fun k c hc =>
    (Q.stepRule hν).gate_supp k c (hl.subset hc)
  rw [Q.stepRule_prod_near hν h, Q.stepRule_prodInv_near hν h,
    conj_eq_reached (S := Ω) (D := fun _ => False) hE (hS _) (hS _) fun _ _ _ => rfl,
    conj_eq_reached (S := Ω) (D := fun _ => False) hE (hS k) (hS k) fun _ _ _ => rfl]
  have h1 : ∀ c ∈ reached Ω (fun _ => False) l₁ (Q.core a),
      ((Q.stepRule hν).gate (Q.near k a) c).op = ((Q.stepRule hν).gate k c).op := fun c hc => by
    have hc1 : c ∈ l₁ := (reached_sublist _ _ _ _).subset hc
    have hc2 : Ω c ⊆ Q.patch a := ((subset_suppUnion hc).trans subset_union_right).trans
      ((suppUnion_reached_subset hl Subset.rfl (fun _ _ => Subset.rfl) fun _ _ => id).trans
        hQ.forth)
    refine (Q.stepRule hν).gate_congr _ _ c (hl.subset hc1) fun c' hc' => ?_
    obtain ⟨h2, h3⟩ := mem_filter.mp hc'
    exact Q.near_of_mem (before_subset h hc1 h2) (h3.trans hc2)
  rw [gprod_map_congr h1, ginv_map_congr h1]

variable (k) in
/-- The amplitude `V† S(0) U` for the anchors of a list. -/
def partAmp (l : List ι) : Op V q := (gprod (l.map ((Q.stepRule rapid_F).gate k)))ᴴ * k.S₀ *
  gprod (l.map ((Q.stepRule rapid_A).gate k))

theorem partAmp_append (l₁ l₂ : List ι) : Q.partAmp k (l₁ ++ l₂) =
    (gprod (l₂.map ((Q.stepRule rapid_F).gate k)))ᴴ * Q.partAmp k l₁ *
      gprod (l₂.map ((Q.stepRule rapid_A).gate k)) := by
  rw [partAmp, partAmp, List.map_append, List.map_append, gprod_append, gprod_append, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **The local identity in the middle**, Eqs. (218) and (219). -/
theorem expect_middle_linked (hQ : Q.Fits a) :
    (expect (Q.core a)ᶜ ((σ.exactRule rapid_F).prod (Q.near k a) * Q.twist k a *
        (σ.exactRule rapid_F).prodInv (Q.near k a)))ᴴ * k.S₀ =
      k.S₀ * expect (Q.core a)ᶜ ((σ.exactRule rapid_A).prod (Q.near k a) * Q.twist k a *
        (σ.exactRule rapid_A).prodInv (Q.near k a)) := by
  set P := Q.work (Q.near k a) with hP
  have h1 := linked_of_exact (T := Q.twist k a) P.Uex_mem_unitary.1 P.Vex_mul_VexInv P.exact_relation
    P.S₀_isHermitian P.gibbsRoot_K_isHermitian (twist_linked (Q.near_K_isHermitian k a) (k.herm a))
  rw [P.Uex_conjTranspose, P.Uex_eq, P.Vex_eq, P.VexInv_eq] at h1
  have e1 := Q.exactRule_prod rapid_A (Q.near k a)
  have e2 := Q.exactRule_prodInv rapid_A (Q.near k a)
  have e3 := Q.exactRule_prod rapid_F (Q.near k a)
  have e4 := Q.exactRule_prodInv rapid_F (Q.near k a)
  rw [e1, e2, e3, e4, ← expect_conjTranspose]
  -- the root on the patch and the full root have the same part in the core
  have hroot : ∀ m : σ.Ops q, m.K₀ = ∑ c ∈ σ.root with σ.S c ⊆ Q.core a, m c +
      ∑ c ∈ σ.root with ¬ σ.S c ⊆ Q.core a, m c := fun m =>
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hout : ∀ m : σ.Ops q,
      SupportedOn (Q.core a)ᶜ (∑ c ∈ σ.root with ¬ σ.S c ⊆ Q.core a, m c) := fun m =>
    SupportedOn.sum fun c hc => by
      obtain ⟨h2, h3⟩ := mem_filter.mp hc
      exact (m.supp c).compl_of_disjoint ((hQ.root c h2).resolve_left h3)
  have hin : ∑ c ∈ σ.root with σ.S c ⊆ Q.core a, Q.near k a c =
      ∑ c ∈ σ.root with σ.S c ⊆ Q.core a, k c := sum_congr rfl fun c hc => by
    obtain ⟨h2, h3⟩ := mem_filter.mp hc
    exact Q.near_of_mem (mem_union_left _ h2) (h3.trans (subset_union_left.trans hQ.forth))
  have hS : P.S₀ = gibbsRoot (∑ c ∈ σ.root with σ.S c ⊆ Q.core a, k c +
      ∑ c ∈ σ.root with ¬ σ.S c ⊆ Q.core a, Q.near k a c) := by
    rw [← hin, ← hroot]; rfl
  have hS' : k.S₀ = gibbsRoot (∑ c ∈ σ.root with σ.S c ⊆ Q.core a, k c +
      ∑ c ∈ σ.root with ¬ σ.S c ⊆ Q.core a, k c) := by rw [← hroot]; rfl
  rw [hS] at h1
  rw [hS']
  refine expect_linked (SupportedOn.sum fun c hc => (k.supp c).mono (mem_filter.mp hc).2)
    (hout _) (hout _) h1

/-- **The local identity.** For the amplitude `A` of the anchors before `a` the linked matrices satisfy
`link_V† A = A link_U` exactly. -/
theorem link_mul_partAmp (hQ : Q.Fits a) {l₁ l₂ : List ι} (h : σ.order = l₁ ++ a :: l₂) :
    (Q.link rapid_F k a)ᴴ * Q.partAmp k l₁ = Q.partAmp k l₁ * Q.link rapid_A k a := by
  have h1 := Q.expect_middle_linked (k := k) hQ
  have hE := fun {ν : ℝ → ℂ} (hν : RapidKernel ν) => Q.conj_near_eq (k := k) hν hQ h
    (supportedOn_expect_compl (Q.core a) ((σ.exactRule hν).prod (Q.near k a) * Q.twist k a *
        (σ.exactRule hν).prodInv (Q.near k a)))
  rw [link, link, linkOf, linkOf, hE rapid_F, hE rapid_A, partAmp]
  generalize expect (Q.core a)ᶜ ((σ.exactRule rapid_F).prod (Q.near k a) * Q.twist k a *
        (σ.exactRule rapid_F).prodInv (Q.near k a)) = E at *
  generalize expect (Q.core a)ᶜ ((σ.exactRule rapid_A).prod (Q.near k a) * Q.twist k a *
        (σ.exactRule rapid_A).prodInv (Q.near k a)) = E' at *
  have hV := gprod_mul_ginv (l₁.map ((Q.stepRule rapid_F).gate k))
  have hU := gprod_mul_ginv (l₁.map ((Q.stepRule rapid_A).gate k))
  have hV' : (ginv (l₁.map ((Q.stepRule rapid_F).gate k)))ᴴ *
      (gprod (l₁.map ((Q.stepRule rapid_F).gate k)))ᴴ = 1 := by
    rw [← conjTranspose_mul, hV, conjTranspose_one]
  generalize gprod (l₁.map ((Q.stepRule rapid_F).gate k)) = W at *
  generalize ginv (l₁.map ((Q.stepRule rapid_F).gate k)) = Wi at *
  generalize gprod (l₁.map ((Q.stepRule rapid_A).gate k)) = U at *
  generalize ginv (l₁.map ((Q.stepRule rapid_A).gate k)) = Ui at *
  calc (Wi * E * W)ᴴ * (Wᴴ * k.S₀ * U) = Wᴴ * Eᴴ * (Wiᴴ * Wᴴ) * k.S₀ * U := by
        rw [conjTranspose_mul, conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = Wᴴ * (Eᴴ * k.S₀) * U := by rw [hV', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Wᴴ * k.S₀ * (U * Ui) * E' * U := by
        rw [h1, hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

variable (k) in
/-- The patch of `a` is large enough, and the deviations at `a` are invertible. -/
def Regular (a : ι) : Prop := Q.Fits a ∧ IsUnit (Q.dev rapid_A k a) ∧ IsUnit (Q.dev rapid_F k a)

/-- **The anchors after a prefix, all steps moved.** -/
theorem partAmp_eq {l₁ l₂ : List ι} (h : σ.order = l₁ ++ l₂) (hr : ∀ a ∈ l₂, Q.Regular k a) :
    Q.partAmp k σ.order = (gprod (l₂.map (Q.leftRule.gate k)))ᴴ * Q.partAmp k l₁ *
      gprod (l₂.map (Q.rightRule.gate k)) := by
  induction l₂ generalizing l₁ with
  | nil => simp [h]
  | cons a l₂ ih =>
    have h1 : σ.order = (l₁ ++ [a]) ++ l₂ := by rw [h]; simp
    obtain ⟨r0, r1, r2⟩ := hr a List.mem_cons_self
    rw [ih h1 fun b hb => hr b (List.mem_cons_of_mem a hb), partAmp_append]
    simp only [List.map_cons, gprod_cons, List.map_nil, gprod_nil, Matrix.mul_one]
    rw [← Q.rightRule_op r1, Q.leftRule_op r2, conjTranspose_mul, conjTranspose_mul]
    have h2 := Q.link_mul_partAmp (k := k) r0 h
    generalize ((Q.stepRule rapid_F).gate k a).op = W at *
    generalize (Q.rightRule.gate k a).op = R at *
    generalize (Q.link rapid_F k a) = E at *
    generalize (Q.link rapid_A k a) = E' at *
    calc _ = (gprod (l₂.map (Q.leftRule.gate k)))ᴴ * Wᴴ * (Q.partAmp k l₁ * E') * R *
          gprod (l₂.map (Q.rightRule.gate k)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← h2]; simp only [Matrix.mul_assoc]

/-- The correction of the physical gate at `a`, for the anchors in a list `l`. It is the deviation
`U⁻¹ P† = U⁻¹ link V`, conjugated by the unitary steps after `a`. -/
def leftCorr (k : σ.Ops q) (l : List ι) (a : ι) : Gate V q :=
  Gate.conj ((Restoration.after l a).map ((Q.stepRule rapid_A).gate k)) ((Q.devRule rapid_F).gate k a)

/-- The correction of the right gate at `a`, conjugated by the right steps after `a`. -/
def rightCorr (k : σ.Ops q) (l : List ι) (a : ι) : Gate V q :=
  Gate.conj ((Restoration.after l a).map ((Q.stepRule rapid_F).gate k)) (Q.correction.gate k a)

theorem ginv_mul_gprod_mul_self (g h : Gate V q) : (g.symm.mul (g.mul h)).op = h.op := by
  change g.inv * (g.op * h.op) = h.op
  rw [← Matrix.mul_assoc, g.inv_op, Matrix.one_mul]

theorem conj_op_congr {g g' : Gate V q} (h : g.op = g'.op) (m : List (Gate V q)) :
    (Gate.conj m g).op = (Gate.conj m g').op := by rw [Gate.conj_op, Gate.conj_op, h]

theorem gprod_leftRule {l : List ι} (hl : l.Nodup) : gprod (l.map (Q.leftRule.gate k)) =
    gprod (l.map ((Q.stepRule rapid_A).gate k)) * gprod (l.map (Q.leftCorr k l)) := by
  have h1 := Restoration.ginv_mul_gprod_eq ((Q.stepRule rapid_A).gate k) (Q.leftRule.gate k) l hl
  have h2 : gprod (l.map (Q.leftCorr k l)) = gprod (l.map fun a =>
      Gate.conj ((Restoration.after l a).map ((Q.stepRule rapid_A).gate k))
        (((Q.stepRule rapid_A).gate k a).symm.mul (Q.leftRule.gate k a))) :=
    gprod_map_congr fun a _ => conj_op_congr (ginv_mul_gprod_mul_self _ _).symm _
  rw [h2, ← h1, gprod_mul_ginv_mul]

theorem gprod_rightRule {l : List ι} (hl : l.Nodup) : gprod (l.map (Q.rightRule.gate k)) =
    gprod (l.map ((Q.stepRule rapid_F).gate k)) * gprod (l.map (Q.rightCorr k l)) := by
  have h1 := Restoration.ginv_mul_gprod_eq ((Q.stepRule rapid_F).gate k) (Q.rightRule.gate k) l hl
  have h2 : gprod (l.map (Q.rightCorr k l)) = gprod (l.map fun a =>
      Gate.conj ((Restoration.after l a).map ((Q.stepRule rapid_F).gate k))
        (((Q.stepRule rapid_F).gate k a).symm.mul (Q.rightRule.gate k a))) :=
    gprod_map_congr fun a _ => conj_op_congr (ginv_mul_gprod_mul_self _ _).symm _
  rw [h2, ← h1, gprod_mul_ginv_mul]

/-- **Eq. (214), exact form.** Split the order of the anchors into `l₁` and `l₂`, and let `A₁` be the
amplitude `V† S(0) U` of the anchors in `l₁`. Then the amplitude of all anchors is `F (U₂† A₁ ∏ V~)`, where
`U₂` is the product of the unitary steps in `l₂`, and `F†` is the ordered product of the corrections. For
`l₁ = []` this is Eq. (214). -/
theorem partAmp_eq_mul {l₁ l₂ : List ι} (h : σ.order = l₁ ++ l₂) (hr : ∀ a ∈ l₂, Q.Regular k a) :
    Q.partAmp k σ.order = (gprod (l₂.map (Q.leftCorr k l₂)))ᴴ *
      ((gprod (l₂.map ((Q.stepRule rapid_A).gate k)))ᴴ * Q.partAmp k l₁ *
        gprod (l₂.map (Q.rightRule.gate k))) := by
  rw [Q.partAmp_eq h hr, Q.gprod_leftRule ((h ▸ σ.nodup).of_append_right), conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-! #### The size of the linked matrices -/

/-- **The linked matrices are close to `U V⁻¹`.** Let `T₀` act on the region of `a`. The restricted products
on the patch cost at most `Λ`, and they agree with the exact ones up to the relative error `e^ε - 1`. -/
theorem norm_link_sub_le (hQ : Q.Fits a) {T₀ : Op V q} (hT₀ : SupportedOn (Ω a) T₀) {Λ ε : ℝ}
    (h1 : ‖(Q.stepRule hν).prod (Q.near k a)‖ ≤ Real.exp Λ)
    (h2 : ‖(Q.stepRule hν).prodInv (Q.near k a)‖ ≤ Real.exp Λ)
    (h3 : ‖(Q.stepRule hν).prodInv (Q.near k a) * (σ.exactRule hν).prod (Q.near k a) - 1‖ ≤ Real.exp ε - 1)
    (h4 : ‖(σ.exactRule hν).prodInv (Q.near k a) * (Q.stepRule hν).prod (Q.near k a) - 1‖ ≤
      Real.exp ε - 1) :
    ‖Q.link hν k a - T₀‖ ≤
      Real.exp (4 * Λ) * (‖Q.twist k a‖ * (Real.exp (2 * ε) - 1) + ‖Q.twist k a - T₀‖) := by
  have b1 := (Q.stepRule hν).prod_mul_prodInv (Q.near k a)
  have b2 := (Q.stepRule hν).prodInv_mul_prod (Q.near k a)
  have hcore : SupportedOn (Q.core a) ((Q.stepRule hν).prod (Q.near k a) * T₀ *
      (Q.stepRule hν).prodInv (Q.near k a)) := by
    refine (supportedOn_conj_reverse (σ.order.map ((Q.stepRule hν).gate (Q.near k a))) hT₀).mono ?_
    rw [← List.map_reverse]
    refine (cone_map_subset (S := Ω) (fun c hc => (Q.stepRule hν).gate_supp _ c
      (List.mem_reverse.mp hc)) _).trans hQ.back
  have e : Q.link hν k a - T₀ = (Q.stepRule hν).prodInv (Q.near k a) * expect (Q.core a)ᶜ
      ((Q.stepRule hν).prod (Q.near k a) * (((Q.stepRule hν).prodInv (Q.near k a) *
        (σ.exactRule hν).prod (Q.near k a)) * Q.twist k a * ((σ.exactRule hν).prodInv (Q.near k a) *
          (Q.stepRule hν).prod (Q.near k a)) - T₀) * (Q.stepRule hν).prodInv (Q.near k a)) *
      (Q.stepRule hν).prod (Q.near k a) := by
    rw [link, linkOf]
    generalize (Q.stepRule hν).prod (Q.near k a) = N at *
    generalize (Q.stepRule hν).prodInv (Q.near k a) = Ni at *
    generalize (σ.exactRule hν).prod (Q.near k a) = M at *
    generalize (σ.exactRule hν).prodInv (Q.near k a) = Mi at *
    have e1 : N * (Ni * M * Q.twist k a * (Mi * N) - T₀) * Ni = M * Q.twist k a * Mi - N * T₀ * Ni := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      calc N * (Ni * M * Q.twist k a * (Mi * N)) * Ni = (N * Ni) * M * Q.twist k a * Mi * (N * Ni) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [b1, Matrix.one_mul, Matrix.mul_one]
    rw [e1, map_sub, expect_compl_eq_self hcore, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    calc T₀ = (Ni * N) * T₀ * (Ni * N) := by rw [b2, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hd : ‖((Q.stepRule hν).prodInv (Q.near k a) * (σ.exactRule hν).prod (Q.near k a)) * Q.twist k a *
      ((σ.exactRule hν).prodInv (Q.near k a) * (Q.stepRule hν).prod (Q.near k a)) - T₀‖ ≤
      ‖Q.twist k a‖ * (Real.exp (2 * ε) - 1) + ‖Q.twist k a - T₀‖ := by
    have h5 := norm_mul_mul_sub_le h3 h4 (Q.twist k a)
    rw [← two_mul] at h5
    calc _ = ‖(((Q.stepRule hν).prodInv (Q.near k a) * (σ.exactRule hν).prod (Q.near k a)) *
          Q.twist k a * ((σ.exactRule hν).prodInv (Q.near k a) * (Q.stepRule hν).prod (Q.near k a)) -
            Q.twist k a) + (Q.twist k a - T₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  rw [e]
  have hE := Real.exp_pos Λ
  have e4 : Real.exp (4 * Λ) = Real.exp Λ * (Real.exp Λ * Real.exp Λ) * Real.exp Λ := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_)
  have h6 : ‖expect (Q.core a)ᶜ ((Q.stepRule hν).prod (Q.near k a) *
      (((Q.stepRule hν).prodInv (Q.near k a) * (σ.exactRule hν).prod (Q.near k a)) * Q.twist k a *
        ((σ.exactRule hν).prodInv (Q.near k a) * (Q.stepRule hν).prod (Q.near k a)) - T₀) *
          (Q.stepRule hν).prodInv (Q.near k a))‖ ≤ Real.exp Λ * (‖Q.twist k a‖ * (Real.exp (2 * ε) - 1) +
            ‖Q.twist k a - T₀‖) * Real.exp Λ := by
    refine (norm_expect_le _ _).trans ((norm_mul_le _ _).trans ?_)
    refine mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul h1 hd (norm_nonneg _) hE.le)) h2
      (norm_nonneg _) (mul_nonneg hE.le ((norm_nonneg _).trans hd))
  calc _ ≤ Real.exp Λ * (Real.exp Λ * (‖Q.twist k a‖ * (Real.exp (2 * ε) - 1) + ‖Q.twist k a - T₀‖) *
        Real.exp Λ) * Real.exp Λ :=
        mul_le_mul (mul_le_mul h2 h6 (norm_nonneg _) hE.le) h1 (norm_nonneg _)
          (mul_nonneg hE.le ((norm_nonneg _).trans h6))
    _ = _ := by rw [e4]; ring

end Schedule.Patches

/-! #### The corrected gates in two schedules -/

/-- A sum only depends on the set of the indices with nonzero entries. -/
theorem OrientedBase.sum_eq_of_ne_zero {ι M : Type*} [AddCommMonoid M] {s s' : Finset ι} {f : ι → M}
    (h : ∀ c, f c ≠ 0 → (c ∈ s' ↔ c ∈ s)) : ∑ c ∈ s', f c = ∑ c ∈ s, f c := by
  classical
  rw [← sum_filter_ne_zero s', ← sum_filter_ne_zero s]
  refine sum_congr ?_ fun _ _ => rfl
  ext c
  simp only [mem_filter]
  exact ⟨fun ⟨h1, h2⟩ => ⟨(h c h2).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(h c h2).mpr h1, h2⟩⟩

section TwoSchedules
variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {q : ℕ} {P P' : Patchwork V q ι}
  {W : Finset V}

/-- **Steps in two schedules.** The two patchworks agree in `W`. If the nonzero operators are the same and lie
in `W`, the products of the steps agree, for all regions that agree near `W`. -/
theorem OrientedBase.prod_eq_of_sameIn (h : P.SameIn P' W) {ν : ℝ → ℂ} (hν : RapidKernel ν)
    {R R' : ι → Finset V} (hR : ∀ a ∈ P.order, P.S a ⊆ R a) (hR' : ∀ a ∈ P'.order, P'.S a ⊆ R' a)
    (hRR : ∀ c ∈ P.order, P.layout.Near W c → R' c = R c) {n : P.toSchedule.Ops q}
    {n' : P'.toSchedule.Ops q} (hn : ∀ c, n' c = n c)
    (hS : ∀ c, n c ≠ 0 → P.S c ⊆ W ∧ P'.S c = P.S c) :
    (flowRule P'.toSchedule R' hR' hν).prod n' = (flowRule P.toSchedule R hR hν).prod n := by
  have h1 : ∀ c ∈ P.order, decide (P.layout.Near W c) = false →
      ((flowRule P.toSchedule R hR hν).gate n c).op = 1 := fun c hc hN =>
    (flowRule P.toSchedule R hR hν).gate_idle n c hc (by
      by_contra h0
      exact of_decide_eq_false hN (Or.inr (hS c h0).1))
  have h2 : ∀ c ∈ P'.order, decide (P'.layout.Near W c) = false →
      ((flowRule P'.toSchedule R' hR' hν).gate n' c).op = 1 := fun c hc hN =>
    (flowRule P'.toSchedule R' hR' hν).gate_idle n' c hc (by
      by_contra h0
      rw [hn] at h0
      obtain ⟨h3, h4⟩ := hS c h0
      exact of_decide_eq_false hN (Or.inr (by rw [h4]; exact h3)))
  rw [GateRule.prod, GateRule.prod, ← RegularAmplitude.gprod_map_filter (fun c => decide (P'.layout.Near W c))
    _ _ h2, ← RegularAmplitude.gprod_map_filter (fun c => decide (P.layout.Near W c)) _ _ h1, h.order]
  refine gprod_map_congr fun c hc => ?_
  obtain ⟨hc1, hc2⟩ := List.mem_filter.mp hc
  have hc2 : P.layout.Near W c := by simpa using hc2
  have e : (⟨P'.toSchedule, n', R', hR'⟩ : Patchwork V q ι).Hres c =
      (⟨P.toSchedule, n, R, hR⟩ : Patchwork V q ι).Hres c := by
    change ∑ c' ∈ P'.before c with P'.S c' ⊆ R' c, n' c' = ∑ c' ∈ P.before c with P.S c' ⊆ R c, n c'
    rw [sum_congr rfl fun c' _ => hn c', hRR c hc1 hc2]
    refine sum_eq_of_ne_zero fun c' h0 => ?_
    obtain ⟨h3, h4⟩ := hS c' h0
    have h5 := (h.mem_before hc1 hc2 (c := c')).1
    rw [h4] at h5
    rw [mem_filter, mem_filter, h4]
    exact ⟨fun ⟨h6, h7⟩ => ⟨(h5.mp ⟨h6, h3⟩).1, h7⟩, fun ⟨h6, h7⟩ => ⟨(h5.mpr ⟨h6, h3⟩).1, h7⟩⟩
  change prop (stepGen ν _ (n' c)) 1 = prop (stepGen ν _ (n c)) 1
  rw [e, hn]

namespace Schedule.Patches

variable (h : P.SameIn P' W) (Q : P.toSchedule.Patches P.Ω) (Q' : P'.toSchedule.Patches P'.Ω) {a : ι}
  (ha : a ∈ P.order) (hc : Q'.core a = Q.core a) (hp : Q'.patch a = Q.patch a) (hW : Q.patch a ⊆ W)
  {k : P.toSchedule.Ops q} {m : P'.toSchedule.Ops q} (hk : ∀ c ∈ Q.layout.data a, m c = k c)
include h ha hc hp hW hk

/-- **The corrected gates in two schedules.** Let two patchworks agree in `W`, for instance before and after a
replacement in a disk. If the patch of `a` lies in `W` and is the same in both schedules, together with its
core and with the operators in it, the deviations at `a` are the same. -/
theorem dev_eq_of_sameIn {ν : ℝ → ℂ} (hν : RapidKernel ν) : Q'.dev hν m a = Q.dev hν k a := by
  have hΩ : P.Ω a ⊆ W := (Q.region_subset a ha).trans hW
  have hN := Layout.near_of_subset (Λ := P.layout) ha hΩ
  have hb := fun c => h.mem_before ha hN (c := c)
  -- the operators on the patch agree
  have hS : ∀ c, Q.near k a c ≠ 0 → P.S c ⊆ W ∧ P'.S c = P.S c := fun c h0 => by
    obtain ⟨h1, h2, -⟩ := Q.near_ne_zero h0
    exact ⟨h2.trans hW, (hb c).2 h1 (h2.trans hW)⟩
  have hn : ∀ c, Q'.near m a c = Q.near k a c := fun c => by
    by_cases h1 : c ∈ P.before a ∧ P.S c ⊆ Q.patch a
    · have h2 := (hb c).2 h1.1 (h1.2.trans hW)
      have h3 := ((hb c).1.mpr ⟨h1.1, h1.2.trans hW⟩).1
      rw [Q'.near_of_mem h3 (by rw [h2, hp]; exact h1.2), Q.near_of_mem h1.1 h1.2,
        hk c (Q.mem_data h1.1 h1.2)]
    · have h2 : Q.near k a c = 0 := by_contra fun h0 => h1 ⟨(Q.near_ne_zero h0).1, (Q.near_ne_zero h0).2.1⟩
      rw [h2]
      by_contra h0
      obtain ⟨h3, h4, -⟩ := Q'.near_ne_zero h0
      rw [hp] at h4
      obtain ⟨h5, h6⟩ := (hb c).1.mp ⟨h3, h4.trans hW⟩
      exact h1 ⟨h5, by rw [← (hb c).2 h5 h6]; exact h4⟩
  have hK : (Q'.near m a).K = (Q.near k a).K := by
    rw [Ops.K, Ops.K, sum_congr rfl fun c _ => hn c]
    refine sum_eq_of_ne_zero fun c h0 => ?_
    obtain ⟨h1, -, -⟩ := Q.near_ne_zero h0
    obtain ⟨h2, -, -⟩ := Q'.near_ne_zero (show Q'.near m a c ≠ 0 by rw [hn]; exact h0)
    exact ⟨fun _ => mem_atoms_of_mem_before h1, fun _ => mem_atoms_of_mem_before h2⟩
  have hka : m a = k a := hk a (Q.layout.self_mem a ha)
  have hT : Q'.twist m a = Q.twist k a := by rw [twist, twist, hK, hka]
  have e1 : (Q'.stepRule hν).prod (Q'.near m a) = (Q.stepRule hν).prod (Q.near k a) :=
    prod_eq_of_sameIn h hν _ _ h.region hn hS
  have e2 : (P'.toSchedule.exactRule hν).prod (Q'.near m a) = (P.toSchedule.exactRule hν).prod (Q.near k a) :=
    prod_eq_of_sameIn h hν _ _ (fun _ _ _ => rfl) hn hS
  have e1' : (Q'.stepRule hν).prodInv (Q'.near m a) = (Q.stepRule hν).prodInv (Q.near k a) := ginv_congr e1
  have e2' : (P'.toSchedule.exactRule hν).prodInv (Q'.near m a) =
      (P.toSchedule.exactRule hν).prodInv (Q.near k a) := ginv_congr e2
  have hL : Q'.link hν m a = Q.link hν k a := by
    rw [link, link, linkOf, linkOf, e1, e1', e2, e2', hc, hT]
  have hg := fun {ν : ℝ → ℂ} (hν : RapidKernel ν) => h.gate hν a ha hΩ k m fun c hc =>
    hk c (Q.data_subset ha hc)
  rw [dev, dev, hL]
  exact congrArg₂ (· * ·) (congrArg (· * _) (Gate.inv_eq_of_op_eq (hg rapid_A))) (hg rapid_F)

/-- The right gates of Lemma 13 agree at `a`. With `GateRule.ratio_eq_of_sameIn` this gives the same ratio for
a cut in the two schedules. -/
theorem rightRule_eq_of_sameIn : (Q'.rightRule.gate m a).op = (Q.rightRule.gate k a).op := by
  have h1 : ((Q'.devRule rapid_A).gate m a).op = ((Q.devRule rapid_A).gate k a).op :=
    unitGate_congr _ _ (dev_eq_of_sameIn h Q Q' ha hc hp hW hk rapid_A)
  have h2 := h.gate rapid_F a ha ((Q.region_subset a ha).trans hW) k m fun c hc =>
    hk c (Q.data_subset ha hc)
  exact congrArg₂ (· * ·) h2 (Gate.inv_eq_of_op_eq h1)

end Schedule.Patches

end TwoSchedules

/-! ### Matrices close to the identity, and exponents -/

open Restoration

namespace OrientedBase

section Close
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix close to the identity is invertible. -/
theorem isUnit_of_norm_sub_one_le {A : Matrix n n ℂ} {a : ℝ} (h : ‖A - 1‖ ≤ a) (ha : a < 1) : IsUnit A := by
  have h1 : ‖1 - A‖ < 1 := by rw [norm_sub_rev]; exact h.trans_lt ha
  simpa using isUnit_one_sub_of_norm_lt_one h1

/-- The inverse of a matrix close to the identity is close to the identity. -/
theorem norm_inv_sub_one_le {A B : Matrix n n ℂ} (hAB : A * B = 1) {a : ℝ} (h : ‖A - 1‖ ≤ a)
    (ha : a ≤ 1 / 2) : ‖B - 1‖ ≤ 2 * a := by
  have e : B - 1 = (1 - A) * (B - 1) + (1 - A) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hAB, Matrix.mul_one, Matrix.one_mul]; abel
  have h2 : ‖B - 1‖ ≤ a * ‖B - 1‖ + a := by
    conv_lhs => rw [e]
    rw [norm_sub_rev] at h
    exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))) h)
  nlinarith [norm_nonneg (B - 1)]

end Close

/-- A matrix close to the identity as a gate. -/
theorem size_unitGate_le {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {Z : Finset V} {M : Op V q}
    (hM : SupportedOn Z M) {η : ℝ} (h : ‖M - 1‖ ≤ η) (hη : η ≤ 1 / 2) :
    IsUnit M ∧ (unitGate Z M hM).size ≤ 3 * η := by
  have h1 := isUnit_of_norm_sub_one_le h (by linarith)
  have h2 := unitGate_op hM h1
  have h3 := (unitGate Z M hM).op_inv
  rw [h2] at h3
  have h4 := norm_inv_sub_one_le h3 h hη
  refine ⟨h1, ?_⟩
  rw [Gate.size, h2]
  linarith

/-- **The exponents.** The factorial tail `e^{-ρ s log s}` absorbs all costs on one patch, which are
exponentials of multiples of `b s` and `b`. -/
theorem exists_threshold (κ A₀ : ℝ) {ρ : ℝ} (hκ : 0 ≤ κ) (hA : 0 ≤ A₀) (hρ : 0 < ρ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {b s : ℝ}, 0 ≤ b → 0 < s → C₀ * (1 + b) ≤ Real.log s →
      3 * (Real.exp (4 * (κ * (A₀ * (b * s))) + 2 * (κ * b)) *
        ((Real.exp (2 * (Real.exp (2 * (κ * (A₀ * (b * s)))) * (A₀ * (b * s) *
          Real.exp (-ρ * (s * Real.log s))))) - 1) +
        (Real.exp (2 * (Real.exp (4 * (κ * b)) * (b * Real.exp (-ρ * (s * Real.log s))))) - 1))) ≤
      Real.exp (-(ρ / 2) * (s * Real.log s)) ∧ 0 ≤ s * Real.log s := by
  refine ⟨1 + 8 / ρ * ((6 * κ + 1) * A₀ + (6 * κ + 1) + 4), ?_, ?_⟩
  · have : 0 ≤ 8 / ρ * ((6 * κ + 1) * A₀ + (6 * κ + 1) + 4) := by positivity
    linarith
  intro b s hb hs hlog
  set C₀ := 1 + 8 / ρ * ((6 * κ + 1) * A₀ + (6 * κ + 1) + 4) with hC₀
  have hC1 : 1 ≤ C₀ := by
    have : 0 ≤ 8 / ρ * ((6 * κ + 1) * A₀ + (6 * κ + 1) + 4) := by positivity
    linarith
  have hε : 0 ≤ ρ / 8 := by positivity
  have hK : (6 * κ + 1) * A₀ + (6 * κ + 1) + 4 ≤ ρ / 8 * C₀ := by
    rw [hC₀, mul_add]
    have e : ρ / 8 * (8 / ρ * ((6 * κ + 1) * A₀ + (6 * κ + 1) + 4)) =
        (6 * κ + 1) * A₀ + (6 * κ + 1) + 4 := by field_simp
    rw [e]; linarith
  have h1 : 0 ≤ (6 * κ + 1) * A₀ := by positivity
  have h2 : 0 ≤ 6 * κ + 1 := by positivity
  have t1 := (le_mul_log hC1 hb hs hlog hε (K := (6 * κ + 1) * A₀) (by linarith)).2.2.1
  have t2 := (le_mul_log hC1 hb hs hlog hε (K := 6 * κ + 1) (by linarith)).2.1
  have t3 := (le_mul_log hC1 hb hs hlog hε (K := 4) (by linarith)).1
  set x := s * Real.log s with hx
  set Λ := A₀ * (b * s) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have t1' : (6 * κ + 1) * Λ ≤ ρ / 8 * x := le_trans (le_of_eq (by rw [hΛ]; ring)) t1
  have hx0 : 0 ≤ x := le_of_mul_le_mul_left (by linarith) (show 0 < ρ / 8 by positivity)
  refine ⟨?_, hx0⟩
  have hκΛ : 0 ≤ κ * Λ := by positivity
  have hκb : 0 ≤ κ * b := by positivity
  -- the two small exponents
  have a1 : Real.exp (2 * (κ * Λ)) * (Λ * Real.exp (-ρ * x)) ≤
      Real.exp ((2 * κ + 1) * Λ - ρ * x) := by
    have h3 : Λ ≤ Real.exp Λ := by have := Real.add_one_le_exp Λ; linarith
    calc _ ≤ Real.exp (2 * (κ * Λ)) * (Real.exp Λ * Real.exp (-ρ * x)) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have a2 : Real.exp (4 * (κ * b)) * (b * Real.exp (-ρ * x)) ≤
      Real.exp ((4 * κ + 1) * b - ρ * x) := by
    have h3 : b ≤ Real.exp b := by have := Real.add_one_le_exp b; linarith
    calc _ ≤ Real.exp (4 * (κ * b)) * (Real.exp b * Real.exp (-ρ * x)) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have small : ∀ {y z : ℝ}, 0 ≤ y → y ≤ Real.exp z → z + 1 ≤ 0 → Real.exp (2 * y) - 1 ≤ 4 * y :=
    fun {y z} hy hyz hz => by
      have h3 : 2 * y ≤ 1 := by
        calc 2 * y ≤ Real.exp 1 * Real.exp z := by gcongr
          _ = Real.exp (1 + z) := by rw [Real.exp_add]
          _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have := GateCalculus.exp_sub_one_le_two_mul (x := 2 * y) (by positivity) h3
      linarith
  have b1 := small (by positivity) a1 (by linarith)
  have b2 := small (by positivity) a2 (by linarith)
  have c1 : Real.exp ((2 * κ + 1) * Λ - ρ * x) ≤ Real.exp ((2 * κ + 1) * Λ + (4 * κ + 1) * b - ρ * x) :=
    Real.exp_le_exp.mpr (by linarith)
  have c2 : Real.exp ((4 * κ + 1) * b - ρ * x) ≤ Real.exp ((2 * κ + 1) * Λ + (4 * κ + 1) * b - ρ * x) :=
    Real.exp_le_exp.mpr (by linarith)
  have h24 : (24 : ℝ) ≤ Real.exp 4 := by
    have h3 : Real.exp 4 = Real.exp 1 * Real.exp 1 * (Real.exp 1 * Real.exp 1) := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have h4 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    rw [h3]
    calc (24 : ℝ) ≤ 2.7 * 2.7 * (2.7 * 2.7) := by norm_num
      _ ≤ _ := by gcongr
  set Y := Real.exp ((2 * κ + 1) * Λ + (4 * κ + 1) * b - ρ * x) with hY
  calc _ ≤ 3 * (Real.exp (4 * (κ * Λ) + 2 * (κ * b)) * (4 * Y + 4 * Y)) := by
        gcongr
        · exact b1.trans (by linarith)
        · exact b2.trans (by linarith)
    _ = 24 * (Real.exp (4 * (κ * Λ) + 2 * (κ * b)) * Y) := by ring
    _ ≤ Real.exp 4 * (Real.exp (4 * (κ * Λ) + 2 * (κ * b)) * Y) := by gcongr
    _ = Real.exp (4 + ((6 * κ + 1) * Λ + (6 * κ + 1) * b) - ρ * x) := by
        rw [hY, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end OrientedBase

namespace OrientedBase

section Twist
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

theorem norm_unitary_le {U : Op V q} (hU : U ∈ unitary (Op V q)) : ‖U‖ ≤ 1 :=
  Gate.IsUnitary.norm_op_le (g := Gate.ofUnitary univ U (SupportedOn.univ U) hU) hU

theorem norm_stepU_le {K P : Op V q} (hK : K.IsHermitian) (hP : P.IsHermitian) : ‖stepU K P‖ ≤ 1 :=
  norm_unitary_le (stepU_mem_unitary hK hP)

theorem norm_twist_le {K P : Op V q} (hK : K.IsHermitian) (hP : P.IsHermitian) {β : ℝ} (hβ : ‖P‖ ≤ β) :
    ‖stepU K P * stepVi K P‖ ≤ Real.exp (flowConst * β) := by
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_stepU_le hK hP)).trans ?_)
  exact (norm_stepVi_le hK hP).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hβ flowConst_nonneg))

/-- **Two real-time Hamiltonians for one step.** If the generators differ by at most `‖P‖ δ` for both kernels,
the ratios `U V⁻¹` are close. -/
theorem norm_twist_sub_le {K K' P : Op V q} (hK : K.IsHermitian) (hK' : K'.IsHermitian)
    (hP : P.IsHermitian) {β δ : ℝ} (hβ : ‖P‖ ≤ β) (hδ : 0 ≤ δ)
    (h : ∀ {ν : ℝ → ℂ}, RapidKernel ν → ∀ w ∈ Set.Icc (0 : ℝ) 1,
      ‖stepGen ν K' P w - stepGen ν K P w‖ ≤ ‖P‖ * δ) :
    ‖stepU K' P * stepVi K' P - stepU K P * stepVi K P‖ ≤
      Real.exp (flowConst * β) * (Real.exp (2 * (Real.exp (4 * (flowConst * β)) * (β * δ))) - 1) := by
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  have key : ∀ {ν : ℝ → ℂ}, RapidKernel ν →
      ‖propInv (stepGen ν K P) 1 * prop (stepGen ν K' P) 1 - 1‖ ≤
          Real.exp (Real.exp (4 * (flowConst * β)) * (β * δ)) - 1 ∧
        ‖propInv (stepGen ν K' P) 1 * prop (stepGen ν K P) 1 - 1‖ ≤
          Real.exp (Real.exp (4 * (flowConst * β)) * (β * δ)) - 1 := fun {ν} hν =>
    ratio_sub_one_le (MatNorm.op _) (continuous_stepGen hν hK' hP) (continuous_stepGen hν hK hP)
      (fun s _ => (norm_flowGen_le_const hν (isHermitian_path hK hP s) P).trans
        (mul_le_mul_of_nonneg_left hβ flowConst_nonneg)) (mul_nonneg hβ0 hδ)
      fun w hw => (h hν w hw).trans (mul_le_mul_of_nonneg_right hβ hδ)
  have h1 := (key rapid_A).1
  have h2 := (key rapid_F).2
  have h3 := norm_mul_sub_one_le h1 h2
  rw [← two_mul] at h3
  have hU : stepU K P * propInv (stepGen Kernel.nuA K P) 1 = 1 :=
    prop_mul_propInv (continuous_stepGen rapid_A hK hP) 1
  have hV : prop (stepGen Kernel.nuF K P) 1 * stepVi K P = 1 :=
    prop_mul_propInv (continuous_stepGen rapid_F hK hP) 1
  have e : stepU K' P * stepVi K' P - stepU K P * stepVi K P = stepU K P *
      (propInv (stepGen Kernel.nuA K P) 1 * prop (stepGen Kernel.nuA K' P) 1 *
        (propInv (stepGen Kernel.nuF K' P) 1 * prop (stepGen Kernel.nuF K P) 1) - 1) * stepVi K P := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    congr 1
    calc _ = (stepU K P * propInv (stepGen Kernel.nuA K P) 1) * (stepU K' P * stepVi K' P) *
          (prop (stepGen Kernel.nuF K P) 1 * stepVi K P) := by
          rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [stepU, stepVi, Matrix.mul_assoc]
  rw [e]
  have h4 := norm_stepU_le hK hP
  have h5 : ‖stepVi K P‖ ≤ Real.exp (flowConst * β) := (norm_stepVi_le hK hP).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hβ flowConst_nonneg))
  have h6 := (norm_nonneg _).trans h3
  calc _ ≤ 1 * (Real.exp (2 * (Real.exp (4 * (flowConst * β)) * (β * δ))) - 1) *
        Real.exp (flowConst * β) := (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul h4 h3 (norm_nonneg _) zero_le_one)) h5 (norm_nonneg _) (by linarith))
    _ = _ := by ring

end Twist

end OrientedBase

/-- The factorial tail absorbs the number of steps in a block and the cost of the later steps. -/
theorem OrientedBase.exists_threshold_block (K A : ℝ) {c : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {b s : ℝ}, 0 ≤ b → 0 < s → C₀ * (1 + b) ≤ Real.log s →
      2 * (K * s ^ 2 * (Real.exp (-c * (s * Real.log s)) * Real.exp (2 * (A * (b * s))))) ≤
        Real.exp (-(c / 2) * (s * Real.log s)) ∧ 0 ≤ s * Real.log s := by
  refine ⟨1 + 8 / c * (2 * K + 2 * A + 2), ?_, ?_⟩
  · have : 0 ≤ 8 / c * (2 * K + 2 * A + 2) := by positivity
    linarith
  intro b s hb hs hlog
  set C₀ := 1 + 8 / c * (2 * K + 2 * A + 2) with hC₀
  have hC1 : 1 ≤ C₀ := by
    have : 0 ≤ 8 / c * (2 * K + 2 * A + 2) := by positivity
    linarith
  have hε : 0 ≤ c / 8 := by positivity
  have hK' : 2 * K + 2 * A + 2 ≤ c / 8 * C₀ := by
    rw [hC₀, mul_add]
    have e : c / 8 * (8 / c * (2 * K + 2 * A + 2)) = 2 * K + 2 * A + 2 := by field_simp
    rw [e]; linarith
  have t1 := (le_mul_log hC1 hb hs hlog hε (K := 2 * K) (by linarith)).1
  have t2 := (le_mul_log hC1 hb hs hlog hε (K := 2 * A) (by linarith)).2.2.1
  have t3 := (le_mul_log hC1 hb hs hlog hε (K := 2) (by linarith)).2.2.2.1
  set x := s * Real.log s with hx
  have hx0 : 0 ≤ x := le_of_mul_le_mul_left (by linarith) (show 0 < c / 8 by positivity)
  refine ⟨?_, hx0⟩
  have h1 : 2 * K ≤ Real.exp (c / 8 * x) := by have := Real.add_one_le_exp (c / 8 * x); linarith
  have h2 : s ^ 2 ≤ Real.exp (c / 8 * x) := by
    have e : s ^ 2 = Real.exp (2 * Real.log s) := by rw [two_mul, Real.exp_add, Real.exp_log hs, sq]
    rw [e]; exact Real.exp_le_exp.mpr t3
  have h3 : Real.exp (2 * (A * (b * s))) ≤ Real.exp (c / 8 * x) := Real.exp_le_exp.mpr (by linarith)
  calc _ = 2 * K * s ^ 2 * Real.exp (2 * (A * (b * s))) * Real.exp (-c * x) := by ring
    _ ≤ Real.exp (c / 8 * x) * Real.exp (c / 8 * x) * Real.exp (c / 8 * x) * Real.exp (-c * x) := by
        gcongr
    _ = Real.exp (-(5 * c / 8) * x) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

/-! ### Lists of layers with levels, and costs -/

namespace OrientedBase

section Layers
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The gates of a list of layers with levels, in their order. -/
def gatesOf (ls : List (ℕ × List (Gate V q))) : List (Gate V q) := (ls.map Prod.snd).flatten

open Classical in
/-- The gates of a list that differ from the identity. -/
def proper (m : List (Gate V q)) : List (Gate V q) := m.filter fun g => decide (g.op ≠ 1)

theorem gprod_proper (m : List (Gate V q)) : gprod (proper m) = gprod m :=
  gprod_filter_of_op_eq_one _ fun g _ h => by simpa using h

theorem proper_sublist (m : List (Gate V q)) : (proper m).Sublist m := List.filter_sublist

/-- Layers of gates with the level `j`. Gates that are equal to the identity are dropped. -/
def atLevel (j : ℕ) (ls : List (List (Gate V q))) : List (ℕ × List (Gate V q)) :=
  ls.map fun m => (j, proper m)

theorem gatesOf_append (ls₁ ls₂ : List (ℕ × List (Gate V q))) :
    gatesOf (ls₁ ++ ls₂) = gatesOf ls₁ ++ gatesOf ls₂ := by
  rw [gatesOf, List.map_append, List.flatten_append]; rfl

theorem gprod_atLevel (j : ℕ) (ls : List (List (Gate V q))) :
    gprod (gatesOf (atLevel j ls)) = gprod ls.flatten := by
  induction ls with
  | nil => rfl
  | cons m ls ih =>
    have e : gatesOf (atLevel j (m :: ls)) = proper m ++ gatesOf (atLevel j ls) := rfl
    rw [e, gprod_append, gprod_proper, ih, List.flatten_cons, gprod_append]

/-- Apply a map to all gates, and reverse the layers and the gates inside them. -/
def reverseMap (f : Gate V q → Gate V q) (ls : List (ℕ × List (Gate V q))) :
    List (ℕ × List (Gate V q)) := (ls.map fun m => (m.1, (m.2.map f).reverse)).reverse

theorem gatesOf_reverseMap (f : Gate V q → Gate V q) (ls : List (ℕ × List (Gate V q))) :
    gatesOf (reverseMap f ls) = (gatesOf ls).reverse.map f := by
  rw [gatesOf, gatesOf, reverseMap, List.map_reverse, List.map_map, List.reverse_flatten, List.map_flatten,
    List.map_reverse, List.map_map, List.map_map]
  simp only [Function.comp_def, List.map_reverse]

theorem gprod_reverseMap_symm (ls : List (ℕ × List (Gate V q))) :
    gprod (gatesOf (reverseMap Gate.symm ls)) = ginv (gatesOf ls) := by
  rw [gatesOf_reverseMap, ← ginv_eq_gprod]

theorem gprod_reverseMap_adj (ls : List (ℕ × List (Gate V q))) :
    gprod (gatesOf (reverseMap Gate.adj ls)) = (gprod (gatesOf ls))ᴴ := by
  rw [gatesOf_reverseMap, ← conjTranspose_gprod]

end Layers

end OrientedBase

/-- The least logarithmic cost of a gate. -/
def OrientedBase.logCost {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (g : Gate V q) : ℝ :=
  Real.log (max (max ‖g.op‖ ‖g.inv‖) 1)

theorem OrientedBase.costLE_logCost {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (g : Gate V q) :
    g.CostLE (logCost g) := by
  have h : 0 < max (max ‖g.op‖ ‖g.inv‖) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  rw [Gate.CostLE, logCost, Real.exp_log h]
  exact ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _)⟩

theorem OrientedBase.logCost_le {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {g : Gate V q} {c : ℝ}
    (h : g.CostLE c) (hc : 0 ≤ c) : logCost g ≤ c := by
  rw [logCost, Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_right _ _))]
  exact max_le (max_le h.1 h.2) (Real.one_le_exp hc)

theorem OrientedBase.logCost_nonneg {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (g : Gate V q) :
    0 ≤ logCost g := Real.log_nonneg (le_max_right _ _)

namespace OrientedBase

theorem logCost_symm {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (g : Gate V q) :
    logCost g.symm = logCost g := by
  simp only [logCost, Gate.symm, max_comm ‖g.inv‖ ‖g.op‖]

/-- A sum over a list, sorted by the cells of the positions. -/
theorem sum_eq_sum_cells {ι κ : Type*} [DecidableEq κ] (cell : ι → κ) (f : ι → ℝ) {l : List ι}
    {T : Finset κ} (h : ∀ i ∈ l, cell i ∈ T) :
    (l.map f).sum = ∑ k ∈ T, ((l.filter fun i => decide (cell i = k)).map f).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have e : ∀ k, (((i :: l).filter fun i => decide (cell i = k)).map f).sum =
        (if cell i = k then f i else 0) + ((l.filter fun i => decide (cell i = k)).map f).sum := fun k => by
      by_cases hk : cell i = k
      · rw [List.filter_cons_of_pos (by simpa using hk), if_pos hk, List.map_cons, List.sum_cons]
      · rw [List.filter_cons_of_neg (by simpa using hk), if_neg hk, zero_add]
    rw [List.map_cons, List.sum_cons, ih fun j hj => h j (List.mem_cons_of_mem i hj),
      sum_congr rfl fun k _ => e k, sum_add_distrib, sum_ite_eq, if_pos (h i List.mem_cons_self)]

/-- A sum over a list of levels in which every level occurs at most `k` times. -/
theorem sum_level_le {ls : List ℕ} {p k : ℕ} (h : ∀ i ∈ ls, i < p) (hk : ∀ j, ls.count j ≤ k) {f : ℕ → ℝ}
    (hf : ∀ j, 0 ≤ f j) : (ls.map f).sum ≤ k * ∑ j ∈ range p, f j := by
  rw [Finset.sum_list_map_count, mul_sum]
  refine (sum_le_sum fun j _ => ?_).trans (sum_le_sum_of_subset_of_nonneg (fun j hj =>
    mem_range.mpr (h j (List.mem_toFinset.mp hj))) fun j _ _ => mul_nonneg (Nat.cast_nonneg k) (hf j))
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk j)) (hf j)

end OrientedBase

end GibbsDepth
