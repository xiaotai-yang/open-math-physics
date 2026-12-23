import GibbsDepth.FastBlanks
import GibbsDepth.KnownWord

/-!
# Physical frames: the algebra of defects (part H1 of the change of scale with circuits)

The ideal unitaries of a step are realized by physical gates `U` that borrow work sites `A`. A physical gate acts
like the ideal gates `W` only on the range of the projection `Π = Φ P Φ⁻¹`, where `Φ` is the physical circuit of the
earlier steps and `P` tests the letters of the input word `w` on `A`. The defect `D = 1 + (U - W) Π W†` is a gate
close to the identity on the region `Λ` of the block, and `D W χ = U χ` for every `χ` in the range of `Π`.

* `defGate`: an invertible matrix on `Z` as a gate; `defGate_size`: the size of `1 + E`.
* `Blk`, `StepOK`: the blocks of one step and their conditions.
* `step_range`: one step. Blocks whose work sites lie in `J` act as `D W`; the others are moved to the input.

The geometry of the blocks and `PhysicalFramesStatement` itself are not done yet.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace PhysicalFrames

/-! ### Gates close to the identity -/

section Defect
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The inverse of a matrix close to the identity is close to the identity. -/
theorem norm_inv_sub_one_le {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ} (hAB : A * B = 1)
    {a : ℝ} (h : ‖A - 1‖ ≤ a) (ha : a ≤ 1 / 2) : ‖B - 1‖ ≤ 2 * a := by
  have e : B - 1 = (1 - A) * (B - 1) + (1 - A) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hAB, Matrix.mul_one, Matrix.one_mul]; abel
  have h2 : ‖B - 1‖ ≤ a * ‖B - 1‖ + a := by
    conv_lhs => rw [e]
    rw [norm_sub_rev] at h
    exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))) h)
  nlinarith [norm_nonneg (B - 1)]

open Classical in
/-- `M` as a gate on `Z` if it is supported on `Z` and invertible, and the identity on `Z` otherwise. -/
def defGate (Z : Finset V) (M : Op V q) : Gate V q :=
  if h : SupportedOn Z M ∧ IsUnit M then
    Gate.ofMulEqOne Z M M⁻¹ h.1 (Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp h.2))
  else Gate.idle Z

@[simp] theorem defGate_supp (Z : Finset V) (M : Op V q) : (defGate Z M).supp = Z := by
  unfold defGate; split_ifs <;> rfl

theorem defGate_op {Z : Finset V} {M : Op V q} (hM : SupportedOn Z M) (hu : IsUnit M) :
    (defGate Z M).op = M := by
  rw [defGate, dif_pos ⟨hM, hu⟩]; rfl

/-- **The gate `1 + E`** for a small `E` on `Z`. -/
theorem defGate_size {Z : Finset V} {E : Op V q} (hE : SupportedOn Z E) {a : ℝ} (h : ‖E‖ ≤ a)
    (ha : a ≤ 1 / 2) : (defGate Z (1 + E)).op = 1 + E ∧ (defGate Z (1 + E)).size ≤ 3 * a := by
  have hu : IsUnit (1 + E) := by
    have h1 : ‖-E‖ < 1 := by rw [norm_neg]; linarith
    simpa using isUnit_one_sub_of_norm_lt_one h1
  have hop := defGate_op ((SupportedOn.one Z).add hE) hu
  refine ⟨hop, ?_⟩
  have h1 : ‖(defGate Z (1 + E)).op - 1‖ ≤ a := by rw [hop, add_sub_cancel_left]; exact h
  have h2 := norm_inv_sub_one_le (defGate Z (1 + E)).op_inv h1 ha
  rw [Gate.size]
  linarith

end Defect

/-! ### Blocks and steps -/

/-- A block of a step: the physical gate `U`, the ideal gates `W`, the work sites `A` and the region `Λ`. -/
structure Blk (V : Type*) [Fintype V] [DecidableEq V] (q : ℕ) where
  U : Gate V q
  W : List (Gate V q)
  A : Finset V
  Λ : Finset V

section Step
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The ideal gates of a block as one gate. -/
def Blk.Wg (b : Blk V q) : Gate V q := Gate.ofList b.W

@[simp] theorem Blk.Wg_op (b : Blk V q) : b.Wg.op = gprod b.W := rfl

/-- The projection onto the vectors whose letters on `A` are those of `w` before the circuit `Φ`. -/
def proj (w : Word V q) (Φ : List (Gate V q)) (A : Finset V) : Op V q :=
  gprod Φ * letterProj A w * ginv Φ

/-- The error of a block on the range of its projection, moved behind the ideal gates. -/
def err (w : Word V q) (Φ : List (Gate V q)) (b : Blk V q) : Op V q :=
  (b.U.op - gprod b.W) * proj w Φ b.A * (gprod b.W)ᴴ

/-- **The defect of a block**, `1 + (U - W) Π W†` on its region. -/
def dGate (w : Word V q) (Φ : List (Gate V q)) (b : Blk V q) : Gate V q := defGate b.Λ (1 + err w Φ b)

/-- The conditions on the blocks of one step, after the physical circuit `Φ` of the earlier steps. -/
structure StepOK (w : Word V q) (δ : ℝ) (Φ : List (Gate V q)) (bs : List (Blk V q)) : Prop where
  phys : ∀ g ∈ Φ, g.IsUnitary
  unitary : ∀ b ∈ bs, b.U.IsUnitary
  ideal : ∀ b ∈ bs, ∀ g ∈ b.W, g.IsUnitary
  suppU : ∀ b ∈ bs, b.U.supp ⊆ b.Λ
  suppW : ∀ b ∈ bs, ∀ g ∈ b.W, g.supp ⊆ b.Λ
  cone : ∀ b ∈ bs, cone Φ.reverse b.A ⊆ b.Λ
  disj : bs.Pairwise fun b b' => Disjoint b.Λ b'.Λ
  approx : ∀ b ∈ bs, ‖(b.U.op - gprod b.W) * proj w Φ b.A‖ ≤ δ

theorem supportedOn_letterProj (S : Finset V) (w : Word V q) : SupportedOn S (letterProj S w) :=
  FreeCircuits.supportedOn_letterProj S w

theorem supportedOn_proj (w : Word V q) (Φ : List (Gate V q)) (A : Finset V) :
    SupportedOn (cone Φ.reverse A) (proj w Φ A) :=
  supportedOn_conj_reverse Φ (supportedOn_letterProj A w)

/-- A vector with the letters of `w'` on `J ⊇ A` is fixed by the test of the letters of `w = w'` on `A`. -/
theorem letterProj_mulVec_of_rightOn {w w' : Word V q} {J A : Finset V} {v : Word V q → ℂ}
    (hv : RightOn w' J v) (hA : A ⊆ J) (hw : ∀ y ∈ A, w' y = w y) : letterProj A w *ᵥ v = v := by
  funext u
  rw [letterProj, mulVec_diagonal]
  by_cases hu : v u = 0
  · rw [hu, mul_zero]
  · rw [if_pos (show AgreeOn A u w from fun y hy => (hv u hu y (hA hy)).trans (hw y hy)), one_mul]

theorem norm_conjTranspose_gprod_le {l : List (Gate V q)} (h : ∀ g ∈ l, g.IsUnitary) : ‖(gprod l)ᴴ‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_conjTranspose]
  rcases isEmpty_or_nonempty (Word V q) with he | hne
  · have : gprod l = 0 := by ext i; exact he.elim i
    rw [this, norm_zero]; exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary (gprod_mem_unitary h)).le

variable {w : Word V q} {δ : ℝ} {Φ : List (Gate V q)} {bs : List (Blk V q)}

namespace StepOK

theorem supp_Wg (h : StepOK w δ Φ bs) {b : Blk V q} (hb : b ∈ bs) : b.Wg.supp ⊆ b.Λ :=
  suppUnion_subset_iff.mpr (h.suppW b hb)

theorem supportedOn_W (h : StepOK w δ Φ bs) {b : Blk V q} (hb : b ∈ bs) : SupportedOn b.Λ (gprod b.W) :=
  supportedOn_gprod (h.suppW b hb)

theorem supportedOn_U (h : StepOK w δ Φ bs) {b : Blk V q} (hb : b ∈ bs) : SupportedOn b.Λ b.U.op :=
  b.U.supp_op.mono (h.suppU b hb)

theorem supportedOn_proj (h : StepOK w δ Φ bs) {b : Blk V q} (hb : b ∈ bs) :
    SupportedOn b.Λ (proj w Φ b.A) :=
  (PhysicalFrames.supportedOn_proj w Φ b.A).mono (h.cone b hb)

theorem supportedOn_err (h : StepOK w δ Φ bs) {b : Blk V q} (hb : b ∈ bs) : SupportedOn b.Λ (err w Φ b) :=
  (((h.supportedOn_U hb).sub (h.supportedOn_W hb)).mul (h.supportedOn_proj hb)).mul
    (h.supportedOn_W hb).conjTranspose

theorem norm_err_le (h : StepOK w δ Φ bs) {b : Blk V q} (hb : b ∈ bs) : ‖err w Φ b‖ ≤ δ :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (norm_conjTranspose_gprod_le (h.ideal b hb))).trans (h.approx b hb))

/-- The defect of a block: its matrix, size and support. -/
theorem dGate_op (h : StepOK w δ Φ bs) (hδ : δ ≤ 1 / 2) {b : Blk V q} (hb : b ∈ bs) :
    (dGate w Φ b).op = 1 + err w Φ b :=
  (defGate_size (h.supportedOn_err hb) (h.norm_err_le hb) hδ).1

theorem dGate_size (h : StepOK w δ Φ bs) (hδ : δ ≤ 1 / 2) {b : Blk V q} (hb : b ∈ bs) :
    (dGate w Φ b).size ≤ 3 * δ :=
  (defGate_size (h.supportedOn_err hb) (h.norm_err_le hb) hδ).2

/-- **The defect on the range of the projection**: `D W χ = U χ` if `Π χ = χ`. -/
theorem dGate_mulVec (h : StepOK w δ Φ bs) (hδ : δ ≤ 1 / 2) {b : Blk V q} (hb : b ∈ bs)
    {χ : Word V q → ℂ} (hχ : proj w Φ b.A *ᵥ χ = χ) :
    (dGate w Φ b).op *ᵥ (gprod b.W *ᵥ χ) = b.U.op *ᵥ χ := by
  have hWW : (gprod b.W)ᴴ * gprod b.W = 1 := by
    rw [← ginv_eq_conjTranspose (h.ideal b hb), ginv_mul_gprod]
  rw [h.dGate_op hδ hb, mulVec_mulVec, err, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, hWW, Matrix.mul_one, add_mulVec, ← mulVec_mulVec, hχ, sub_mulVec]
  abel

theorem cons {b : Blk V q} (h : StepOK w δ Φ (b :: bs)) : StepOK w δ Φ bs where
  phys := h.phys
  unitary b' hb' := h.unitary b' (List.mem_cons_of_mem b hb')
  ideal b' hb' := h.ideal b' (List.mem_cons_of_mem b hb')
  suppU b' hb' := h.suppU b' (List.mem_cons_of_mem b hb')
  suppW b' hb' := h.suppW b' (List.mem_cons_of_mem b hb')
  cone b' hb' := h.cone b' (List.mem_cons_of_mem b hb')
  disj := (List.pairwise_cons.mp h.disj).2
  approx b' hb' := h.approx b' (List.mem_cons_of_mem b hb')

end StepOK

open Classical in
/-- **One step.** The blocks whose work sites lie in `J` act as `D W` on `Φ v`, if `v` has the letters of `w'` on
`J` and `w'` agrees with `w` on these work sites. The other blocks give an operator `Z` on their regions, which is
moved to the input. If all blocks are good, `Z = 1`. -/
theorem step_range (h : StepOK w δ Φ bs) (hδ : δ ≤ 1 / 2) {w' : Word V q} {J : Finset V}
    {v : Word V q → ℂ} (hv : RightOn w' J v) (hw : ∀ b ∈ bs, b.A ⊆ J → ∀ y ∈ b.A, w' y = w y) :
    ∃ Z : Op V q, SupportedOn (suppUnion Blk.Λ (bs.filter fun b => ¬ b.A ⊆ J)) Z ∧
      ((∀ b ∈ bs, b.A ⊆ J) → Z = 1) ∧
      gprod (bs.map Blk.U) *ᵥ (gprod Φ *ᵥ v) =
        gprod (bs.map (dGate w Φ)) *ᵥ (gprod (bs.map Blk.Wg) *ᵥ (Z *ᵥ (gprod Φ *ᵥ v))) := by
  induction bs with
  | nil => exact ⟨1, SupportedOn.one _, fun _ => rfl, by simp⟩
  | cons b bs ih =>
    have hb : b ∈ b :: bs := List.mem_cons_self
    obtain ⟨Z', hZ', hZ'1, e⟩ := ih h.cons fun b' hb' => hw b' (List.mem_cons_of_mem b hb')
    -- supports and disjointness
    set Λ' := suppUnion Blk.Λ bs with hΛ'
    have hd : Disjoint b.Λ Λ' :=
      disjoint_suppUnion_right.mpr fun b' hb' => (List.pairwise_cons.mp h.disj).1 b' hb'
    have hD' : SupportedOn Λ' (gprod (bs.map (dGate w Φ))) := supportedOn_gprod fun g hg => by
      obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hg
      rw [dGate, defGate_supp]; exact subset_suppUnion hb'
    have hW' : SupportedOn Λ' (gprod (bs.map Blk.Wg)) := supportedOn_gprod fun g hg => by
      obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hg
      exact (h.supp_Wg (List.mem_cons_of_mem b hb')).trans (subset_suppUnion hb')
    have hZ'' : SupportedOn Λ' Z' := hZ'.mono (suppUnion_mono fun b' hb' => (List.mem_filter.mp hb').1)
    have hDb : SupportedOn b.Λ (dGate w Φ b).op := by
      have := (dGate w Φ b).supp_op; rwa [dGate, defGate_supp] at this
    have hDib : SupportedOn b.Λ (dGate w Φ b).inv := by
      have := (dGate w Φ b).supp_inv; rwa [dGate, defGate_supp] at this
    have hWb := h.supportedOn_W hb
    have hUb := h.supportedOn_U hb
    -- the commutations
    have c1 : (dGate w Φ b).op * gprod (bs.map (dGate w Φ)) = gprod (bs.map (dGate w Φ)) * (dGate w Φ b).op :=
      hDb.mul_comm hD' hd
    have c2 : gprod b.W * gprod (bs.map Blk.Wg) = gprod (bs.map Blk.Wg) * gprod b.W := hWb.mul_comm hW' hd
    have c3 : (dGate w Φ b).op * gprod (bs.map Blk.Wg) = gprod (bs.map Blk.Wg) * (dGate w Φ b).op :=
      hDb.mul_comm hW' hd
    have c4 : b.U.op * gprod (bs.map (dGate w Φ)) = gprod (bs.map (dGate w Φ)) * b.U.op := hUb.mul_comm hD' hd
    have c5 : b.U.op * gprod (bs.map Blk.Wg) = gprod (bs.map Blk.Wg) * b.U.op := hUb.mul_comm hW' hd
    -- the common rearrangement: `D' W' D_b W_b = D_b D' W_b W'`
    have key : ∀ χ : Word V q → ℂ, gprod (bs.map (dGate w Φ)) *ᵥ (gprod (bs.map Blk.Wg) *ᵥ
        ((dGate w Φ b).op *ᵥ (gprod b.W *ᵥ χ))) = ((dGate w Φ b).op * gprod (bs.map (dGate w Φ))) *ᵥ
        ((gprod b.W * gprod (bs.map Blk.Wg)) *ᵥ χ) := fun χ => by
      rw [c1, c2]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (gprod (bs.map Blk.Wg)), ← c3]
      simp only [Matrix.mul_assoc]
    have hpull : ∀ χ : Word V q → ℂ, b.U.op *ᵥ (gprod (bs.map (dGate w Φ)) *ᵥ (gprod (bs.map Blk.Wg) *ᵥ χ)) =
        gprod (bs.map (dGate w Φ)) *ᵥ (gprod (bs.map Blk.Wg) *ᵥ (b.U.op *ᵥ χ)) := fun χ => by
      simp only [mulVec_mulVec]
      rw [← Matrix.mul_assoc, c4, Matrix.mul_assoc, c5]
    simp only [List.map_cons, gprod_cons, List.filter_cons]
    by_cases hJ : b.A ⊆ J
    · -- a good block
      refine ⟨Z', ?_, fun hall => hZ'1 fun b' hb' => hall b' (List.mem_cons_of_mem b hb'), ?_⟩
      · simpa [hJ] using hZ'
      have hP : proj w Φ b.A *ᵥ (Z' *ᵥ (gprod Φ *ᵥ v)) = Z' *ᵥ (gprod Φ *ᵥ v) := by
        rw [mulVec_mulVec, ((h.supportedOn_proj hb).mul_comm hZ'' hd), ← mulVec_mulVec]
        congr 1
        rw [proj, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, ginv_mul_gprod, Matrix.mul_one,
          ← mulVec_mulVec, letterProj_mulVec_of_rightOn hv hJ (hw b hb hJ)]
      rw [← mulVec_mulVec, e, hpull, ← h.dGate_mulVec hδ hb hP, key, Blk.Wg_op]
    · -- a bad block
      have hZb : SupportedOn b.Λ (ginv b.W * (dGate w Φ b).inv * b.U.op) :=
        ((supportedOn_ginv (h.suppW b hb)).mul hDib).mul hUb
      refine ⟨ginv b.W * (dGate w Φ b).inv * b.U.op * Z', ?_, fun hall => absurd (hall b hb) hJ, ?_⟩
      · simp only [hJ, not_false_eq_true, decide_true, if_true, suppUnion_cons]
        exact (hZb.mono subset_union_left).mul (hZ'.mono subset_union_right)
      have hU : b.U.op = (dGate w Φ b).op * gprod b.W * (ginv b.W * (dGate w Φ b).inv * b.U.op) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (gprod b.W), ← Matrix.mul_assoc (gprod b.W),
          gprod_mul_ginv, Matrix.one_mul, ← Matrix.mul_assoc, (dGate w Φ b).op_inv, Matrix.one_mul]
      rw [← mulVec_mulVec, e, hpull]
      conv_lhs => rw [hU]
      rw [← mulVec_mulVec, ← mulVec_mulVec, key]
      simp only [mulVec_mulVec, Matrix.mul_assoc, Blk.Wg_op]

/-! ### All steps -/

/-- The physical gates of a list of steps. The head of the list acts last. -/
def physList (ss : List (List (Blk V q))) : List (Gate V q) := (ss.map (List.map Blk.U)).flatten

/-- The ideal gates of a list of steps. -/
def idealList (ss : List (List (Blk V q))) : List (Gate V q) := (ss.map fun bs => bs.flatMap Blk.W).flatten

@[simp] theorem physList_nil : physList ([] : List (List (Blk V q))) = [] := rfl

@[simp] theorem idealList_nil : idealList ([] : List (List (Blk V q))) = [] := rfl

theorem physList_cons (bs : List (Blk V q)) (ss : List (List (Blk V q))) :
    physList (bs :: ss) = bs.map Blk.U ++ physList ss := rfl

theorem idealList_cons (bs : List (Blk V q)) (ss : List (List (Blk V q))) :
    idealList (bs :: ss) = bs.flatMap Blk.W ++ idealList ss := rfl

theorem idealList_append (ss ss' : List (List (Blk V q))) :
    idealList (ss ++ ss') = idealList ss ++ idealList ss' := by
  simp [idealList]

/-- The layers of defects. The defects of a step are moved to the left through the ideal gates of the later
steps. -/
def defLayers (w : Word V q) : List (List (Blk V q)) → List (List (Gate V q))
  | [] => []
  | bs :: rest =>
    bs.map (dGate w (physList rest)) :: (defLayers w rest).map (List.map (Gate.push (bs.flatMap Blk.W)))

/-- All steps satisfy their conditions, each one after the physical circuit of the earlier steps. -/
def AllOK (w : Word V q) (δ : ℝ) : List (List (Blk V q)) → Prop
  | [] => True
  | bs :: rest => StepOK w δ (physList rest) bs ∧ AllOK w δ rest

@[simp] theorem length_defLayers (w : Word V q) (ss : List (List (Blk V q))) :
    (defLayers w ss).length = ss.length := by
  induction ss with
  | nil => rfl
  | cons bs ss ih => simp [defLayers, ih]

/-- Every layer of defects comes from one step, moved through the ideal gates of the later steps. -/
theorem mem_defLayers (w : Word V q) : ∀ {ss : List (List (Blk V q))} {l : List (Gate V q)},
    l ∈ defLayers w ss → ∃ pre bs rest, ss = pre ++ bs :: rest ∧
      l = (bs.map (dGate w (physList rest))).map (Gate.push (idealList pre))
  | [], l, h => by simp [defLayers] at h
  | bs :: rest, l, h => by
    rw [defLayers, List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨[], bs, rest, rfl, ?_⟩
      have : (Gate.push ([] : List (Gate V q))) = id := funext Gate.push_nil
      rw [idealList_nil, this, List.map_id]
    · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp h
      obtain ⟨pre, bs', rest', rfl, rfl⟩ := mem_defLayers w hl₀
      refine ⟨bs :: pre, bs', rest', rfl, ?_⟩
      rw [List.map_map, idealList_cons]
      congr 1
      funext g
      rw [Function.comp_apply, Gate.push_append]

theorem gprod_map_Wg (bs : List (Blk V q)) : gprod (bs.map Blk.Wg) = gprod (bs.flatMap Blk.W) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.map_cons, gprod_cons, Blk.Wg_op, ih, List.flatMap_cons, gprod_append]

theorem rightOn_anti {w : Word V q} {J J' : Finset V} {v : Word V q → ℂ} (h : RightOn w J v) (hJ : J' ⊆ J) :
    RightOn w J' v := fun u hu y hy => h u hu y (hJ hy)

end Step

section Torus
variable {L q : ℕ} [NeZero L]

/-- The radius of the defects of a step: sites near a bad block are near a work site outside of `J`. -/
theorem nbhd_subset_sdiff {Φ : List (Gate (Site L) q)} {bs : List (Blk (Site L) q)} {J : Finset (Site L)}
    {G Dm n : ℕ} (hcone : ∀ Z, cone Φ Z ⊆ nbhd Z G) (hΛ : ∀ b ∈ bs, b.A ⊆ b.Λ ∧ DiamLE b.Λ Dm)
    {y : Site L} (hy : nbhd {y} ((n + 1) * (G + Dm)) ⊆ J) :
    nbhd {y} (n * (G + Dm)) ⊆ J \ cone Φ (suppUnion Blk.Λ (bs.filter fun b => ¬ b.A ⊆ J)) := by
  intro z hz
  have hz' := mem_nbhd_singleton.mp hz
  refine mem_sdiff.mpr ⟨hy (nbhd_mono Subset.rfl (by nlinarith) hz), fun hc => ?_⟩
  obtain ⟨x, hx, hxz⟩ := mem_nbhd.mp (hcone _ hc)
  obtain ⟨b, hb, hxb⟩ := mem_suppUnion.mp hx
  obtain ⟨hb, hbad⟩ := List.mem_filter.mp hb
  have hbad : ¬ b.A ⊆ J := by simpa using hbad
  obtain ⟨a, ha, haJ⟩ := not_subset.mp hbad
  have hxa := (hΛ b hb).2 x hxb a ((hΛ b hb).1 ha)
  refine haJ (hy (mem_nbhd_singleton.mpr ?_))
  have h1 := Site.dist_triangle y z a
  have h2 := Site.dist_triangle z x a
  rw [Site.dist_comm z x] at h2
  nlinarith

/-- **All steps.** If `v` has the letters of `w'` on `J`, then the physical circuit maps `v` to the defects times
the ideal gates applied to a vector `v'` with the letters of `w'` at all sites whose ball of radius
`T (G + Dm)` lies in `J`. Here `T` is the number of steps, `G` bounds the cones of the physical circuit and
`Dm` the diameters of the regions. If `J` is everything, `v' = v`. -/
theorem all_range {w : Word (Site L) q} {δ : ℝ} (hδ : δ ≤ 1 / 2) {G Dm : ℕ} :
    ∀ (ss : List (List (Blk (Site L) q))), AllOK w δ ss → (∀ Z, cone (physList ss) Z ⊆ nbhd Z G) →
      (∀ bs ∈ ss, ∀ b ∈ bs, b.A ⊆ b.Λ ∧ DiamLE b.Λ Dm) →
      ∀ (w' : Word (Site L) q), (∀ bs ∈ ss, ∀ b ∈ bs, ∀ y ∈ b.A, w' y = w y) →
      ∀ (J : Finset (Site L)) (v : Word (Site L) q → ℂ), RightOn w' J v →
      ∃ v', RightOn w' (univ.filter fun y => nbhd {y} (ss.length * (G + Dm)) ⊆ J) v' ∧
        gprod (physList ss) *ᵥ v = gprod (defLayers w ss).flatten *ᵥ (gprod (idealList ss) *ᵥ v') ∧
        (J = univ → v' = v)
  | [], _, _, _, w', _, J, v, hv => by
    refine ⟨v, rightOn_anti hv fun y hy => ?_, by simp [defLayers], fun _ => rfl⟩
    have := (mem_filter.mp hy).2
    simp only [List.length_nil, zero_mul, nbhd_zero, singleton_subset_iff] at this
    exact this
  | bs :: rest, hok, hcone, hΛ, w', hw', J, v, hv => by
    obtain ⟨hstep, hrest⟩ := hok
    set Φ := physList rest with hΦ
    have hconeΦ : ∀ Z, cone Φ Z ⊆ nbhd Z G := fun Z =>
      (cone_sublist (List.sublist_append_right _ _)).trans (hcone Z)
    obtain ⟨Z, hZ, hZ1, e⟩ := step_range hstep hδ hv fun b hb _ y hy =>
      hw' bs List.mem_cons_self b hb y hy
    set J₁ := J \ cone Φ (suppUnion Blk.Λ (bs.filter fun b => ¬ b.A ⊆ J)) with hJ₁
    set u := (ginv Φ * Z * gprod Φ) *ᵥ v with hu
    have hu1 : RightOn w' J₁ u :=
      (rightOn_anti hv sdiff_subset).mulVec (supportedOn_conj Φ hZ) disjoint_sdiff
    obtain ⟨v', hv', e', huniv⟩ := all_range hδ rest hrest hconeΦ
      (fun bs' hbs' => hΛ bs' (List.mem_cons_of_mem bs hbs')) w'
      (fun bs' hbs' => hw' bs' (List.mem_cons_of_mem bs hbs')) J₁ u hu1
    refine ⟨v', rightOn_anti hv' fun y hy => ?_, ?_, fun hJ => ?_⟩
    · refine mem_filter.mpr ⟨mem_univ y, ?_⟩
      have hy' := (mem_filter.mp hy).2
      rw [List.length_cons] at hy'
      exact nbhd_subset_sdiff hconeΦ (hΛ bs List.mem_cons_self) hy'
    · have hZΦ : Z *ᵥ (gprod Φ *ᵥ v) = gprod Φ *ᵥ u := by
        rw [hu, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gprod_mul_ginv,
          Matrix.one_mul]
      rw [physList_cons, gprod_append, ← mulVec_mulVec, e, hZΦ, e', gprod_map_Wg]
      set W := bs.flatMap Blk.W
      set dl := defLayers w rest
      have hpush : gprod W * gprod dl.flatten = gprod (dl.map (List.map (Gate.push W))).flatten * gprod W := by
        rw [← List.map_flatten, gprod_map_push, Matrix.mul_assoc, ginv_mul_gprod, Matrix.mul_one]
      rw [defLayers, List.flatten_cons, gprod_append, idealList_cons, gprod_append]
      simp only [mulVec_mulVec, ← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (gprod (bs.map (dGate w Φ))), hpush]
      simp only [Matrix.mul_assoc]
      rfl
    · have hall : ∀ b ∈ bs, b.A ⊆ J := fun b _ => hJ ▸ subset_univ _
      have hZ1' := hZ1 hall
      have hfil : bs.filter (fun b => ¬ b.A ⊆ J) = [] := List.filter_eq_nil_iff.mpr fun b hb => by simp [hall b hb]
      have hJ₁u : J₁ = univ := by rw [hJ₁, hfil, suppUnion_nil, cone_empty, sdiff_empty, hJ]
      rw [huniv hJ₁u, hu, hZ1', Matrix.mul_one, ginv_mul_gprod, one_mulVec]

/-! ### The output lists -/

theorem allOK_stepOK {V : Type*} [Fintype V] [DecidableEq V] {w : Word V q} {δ : ℝ} :
    ∀ {pre : List (List (Blk V q))} {bs : List (Blk V q)}
    {rest : List (List (Blk V q))}, AllOK w δ (pre ++ bs :: rest) → StepOK w δ (physList rest) bs
  | [], _, _, h => h.1
  | _ :: _, _, _, h => allOK_stepOK h.2

theorem allOK_mem {V : Type*} [Fintype V] [DecidableEq V] {w : Word V q} {δ : ℝ}
    {ss : List (List (Blk V q))} (h : AllOK w δ ss)
    {bs : List (Blk V q)} (hbs : bs ∈ ss) : ∃ Φ, StepOK w δ Φ bs := by
  obtain ⟨pre, rest, rfl⟩ := List.append_of_mem hbs
  exact ⟨_, allOK_stepOK h⟩

/-- **The physical layers** are layered. -/
theorem layered_phys {w : Word (Site L) q} {δ : ℝ} {ss : List (List (Blk (Site L) q))} {δΛ : ℕ}
    (h : AllOK w δ ss) (hΛ : ∀ bs ∈ ss, ∀ b ∈ bs, DiamLE b.Λ δΛ) :
    Layered ss.length δΛ (ss.map (List.map Blk.U)) := by
  refine ⟨by simp, fun l hl => ?_⟩
  obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp hl
  obtain ⟨Φ, hst⟩ := allOK_mem h hbs
  refine ⟨List.pairwise_map.mpr (hst.disj.imp_of_mem fun hb hb' hd =>
    disjoint_of_subset_left (hst.suppU _ hb) (disjoint_of_subset_right (hst.suppU _ hb') hd)), fun g hg => ?_⟩
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
  exact (hΛ bs hbs b hb).subset (hst.suppU b hb)

/-- **The layers of defects** are layered, and their gates are small. -/
theorem layered_defects {w : Word (Site L) q} {δ : ℝ} (hδ : δ ≤ 1 / 2) {ss : List (List (Blk (Site L) q))}
    {δΛ R : ℕ} (h : AllOK w δ ss) (hW : ∀ bs ∈ ss, LayerDiam Gate.supp (bs.flatMap Blk.W) R)
    (hsep : ∀ bs ∈ ss, bs.Pairwise fun b b' => ∀ x ∈ b.Λ, ∀ y ∈ b'.Λ, 2 * (ss.length * R) < Site.dist y x)
    (hΛ : ∀ bs ∈ ss, ∀ b ∈ bs, DiamLE b.Λ δΛ) :
    Layered ss.length (δΛ + 2 * (ss.length * R)) (defLayers w ss) ∧
      ∀ g ∈ (defLayers w ss).flatten, g.size ≤ 3 * δ := by
  -- the form of one layer
  have key : ∀ l ∈ defLayers w ss, DisjointLayer l ∧ (∀ g ∈ l, DiamLE g.supp (δΛ + 2 * (ss.length * R))) ∧
      ∀ g ∈ l, g.size ≤ 3 * δ := by
    intro l hl
    obtain ⟨pre, bs, rest, hss, rfl⟩ := mem_defLayers w hl
    have hbs : bs ∈ ss := by rw [hss]; simp
    have hpre : ∀ bs' ∈ pre, bs' ∈ ss := fun bs' hbs' => by rw [hss]; simp [hbs']
    have hst := allOK_stepOK (hss ▸ h)
    have hlen : pre.length ≤ ss.length := by rw [hss, List.length_append]; omega
    have htot : TotalDiamLE Gate.supp (pre.map fun bs' => bs'.flatMap Blk.W) (pre.length * R) :=
      TotalDiamLE.of_le (by simp) fun l' hl' => by
        obtain ⟨bs', hbs', rfl⟩ := List.mem_map.mp hl'
        exact hW bs' (hpre bs' hbs')
    have hcone : ∀ Z, cone (idealList pre).reverse Z ⊆ nbhd Z (ss.length * R) := fun Z =>
      (htot.cone_reverse_subset Z).trans (nbhd_mono Subset.rfl (Nat.mul_le_mul_right R hlen))
    have hunit : ∀ g ∈ idealList pre, g.IsUnitary := fun g hg => by
      obtain ⟨l', hl', hgl⟩ := List.mem_flatten.mp hg
      obtain ⟨bs', hbs', rfl⟩ := List.mem_map.mp hl'
      obtain ⟨b, hb, hgb⟩ := List.mem_flatMap.mp hgl
      obtain ⟨Φ', hst'⟩ := allOK_mem h (hpre bs' hbs')
      exact hst'.ideal b hb g hgb
    have hsupp : ∀ b ∈ bs, (Gate.push (idealList pre) (dGate w (physList rest) b)).supp ⊆
        nbhd b.Λ (ss.length * R) := fun b _ => by
      rw [Gate.push_supp, dGate, defGate_supp]; exact hcone _
    refine ⟨?_, fun g hg => ?_, fun g hg => ?_⟩
    · rw [DisjointLayer, List.map_map, List.pairwise_map]
      refine (hsep bs hbs).imp_of_mem fun hb hb' hd => ?_
      refine disjoint_of_subset_left (hsupp _ hb) (disjoint_of_subset_right (hsupp _ hb') ?_)
      rw [disjoint_nbhd_nbhd, disjoint_nbhd_iff_dist, ← two_mul]
      exact hd
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (by rwa [List.map_map] at hg)
      exact ((hΛ bs hbs b hb).nbhd _).subset (hsupp b hb)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (by rwa [List.map_map] at hg)
      rw [Function.comp_apply, Gate.size_push_of_isUnitary hunit]
      exact hst.dGate_size hδ hb
  refine ⟨⟨by simp, fun l hl => ⟨(key l hl).1, (key l hl).2.1⟩⟩, fun g hg => ?_⟩
  obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp hg
  exact (key l hl).2.2 g hgl

end Torus

/-! ### One physical block -/

section Swap
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- The permutation of the words that exchanges the letters `0` and `w y` at the sites `y` of `A`. -/
def swapPerm (A : Finset V) (w : Word V q) : Equiv.Perm (Word V q) where
  toFun u y := if y ∈ A then Equiv.swap 0 (w y) (u y) else u y
  invFun u y := if y ∈ A then Equiv.swap 0 (w y) (u y) else u y
  left_inv u := by funext y; by_cases hy : y ∈ A <;> simp [hy]
  right_inv u := by funext y; by_cases hy : y ∈ A <;> simp [hy]

theorem swapPerm_apply (A : Finset V) (w u : Word V q) (y : V) :
    swapPerm A w u y = if y ∈ A then Equiv.swap 0 (w y) (u y) else u y := rfl

theorem swapPerm_inv (A : Finset V) (w : Word V q) : (swapPerm A w)⁻¹ = swapPerm A w := rfl

theorem swapPerm_empty (w : Word V q) : swapPerm (∅ : Finset V) w = 1 := by
  ext u y; simp [swapPerm_apply]

theorem swapPerm_insert {y : V} {A : Finset V} (hy : y ∉ A) (w : Word V q) :
    swapPerm (insert y A) w = swapPerm {y} w * swapPerm A w := by
  ext u x
  rw [Equiv.Perm.mul_apply, swapPerm_apply, swapPerm_apply, swapPerm_apply]
  by_cases hx : x = y
  · subst hx; simp [hy]
  · simp [hx]

theorem supportedOn_swap (A : Finset V) (w : Word V q) : SupportedOn A (wordOp (swapPerm A w) : Op V q) :=
  wordOp_supportedOn (fun u x hx => by rw [swapPerm_apply, if_neg hx])
    fun u u' h x hx => by rw [swapPerm_apply, swapPerm_apply, if_pos hx, if_pos hx, h x hx]

/-- The swap moves the test of the letter zero on `A` to the test of the letters of `w`. -/
theorem swap_conj (A : Finset V) (w : Word V q) :
    wordOp (swapPerm A w) * letterProj A 0 * (wordOp (swapPerm A w))ᴴ = letterProj A w := by
  rw [letterProj, wordOp_conj_diagonal, letterProj, swapPerm_inv]
  congr 1
  funext i
  refine if_congr ⟨fun h y hy => ?_, fun h y hy => ?_⟩ rfl rfl
  · have := h y hy
    rw [swapPerm_apply, if_pos hy, Pi.zero_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at this
    exact this
  · rw [swapPerm_apply, if_pos hy, Pi.zero_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    exact h y hy

end Swap

section Block
variable {L q : ℕ} [NeZero L] [NeZero q]

/-- The swap is a product of one-site gates. -/
theorem depthOn_swap (A : Finset (Site L)) (w : Word (Site L) q) :
    DepthOn A #A (wordOp (swapPerm A w) : Op (Site L) q) := by
  induction A using Finset.induction_on with
  | empty => rw [swapPerm_empty, wordOp_one]; exact DepthOn.one _ _
  | insert y A hy ih =>
    rw [swapPerm_insert hy, wordOp_mul, card_insert_of_notMem hy, add_comm]
    exact (DepthOn.gate (Or.inl ⟨y, rfl⟩) (singleton_subset_iff.mpr (mem_insert_self y A))
      (supportedOn_swap {y} w) (wordOp_unitary _)).mul (ih.mono_region (subset_insert y A))

theorem norm_le_one_of_unitary {V : Type*} [Fintype V] [DecidableEq V] {U : Op V q}
    (hU : U ∈ unitary (Op V q)) : ‖U‖ ≤ 1 :=
  norm_isometry_le (by rw [← star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem hU)

/-- The approximate free circuit of a block of gates. -/
theorem approxOn_block {V : Type*} [Fintype V] [DecidableEq V] {Wl : List (Gate V q)} {P : Finset V}
    {D S : ℕ} {ε : ℝ} (hWu : ∀ g ∈ Wl, g.IsUnitary) (hWa : ∀ g ∈ Wl, ApproxOn D S ε (restrict g.supp g.op))
    (hWP : ∀ g ∈ Wl, g.supp ⊆ P) :
    ApproxOn (Wl.length * D) S (Wl.length * ε) (restrict P (gprod Wl)) := by
  have h1 : ∀ g ∈ Wl, ApproxOn D S ε (restrict P g.op) := fun g hg => by
    rw [GateBlocks.restrict_of_subset (hWP g hg) g.supp_op]
    exact (hWa g hg).extend _
  have h2 : restrict P (gprod Wl) = (Wl.map fun g => restrict P g.op).prod := by
    clear h1 hWa hWu
    induction Wl with
    | nil => simp
    | cons g Wl ih =>
      rw [gprod_cons, GateBlocks.restrict_mul_left (g.supp_op.mono (hWP g List.mem_cons_self)),
        ih fun g' hg' => hWP g' (List.mem_cons_of_mem g hg'), List.map_cons, List.prod_cons]
  have h3 := ApproxOn.list_prod (l := Wl) (U := fun g => restrict P g.op) (D := fun _ => D) (η := fun _ => ε)
    h1 fun g hg => (norm_restrict_le P g.op).trans (norm_le_one_of_unitary (hWu g hg))
  rw [h2]
  simpa [List.map_const', List.sum_replicate] using h3

theorem cancel_left {V : Type*} [Fintype V] [DecidableEq V] {A B : Op V q} (h : A * B = 1) (M : Op V q) :
    A * (B * M) = M := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]

/-- The algebra of one block: undo `F`, swap with `X`, run `G`, redo. -/
theorem block_algebra {V : Type*} [Fintype V] [DecidableEq V] {Fo X G W P0 Pw : Op V q}
    (hFF : Foᴴ * Fo = 1) (hXX : Xᴴ * X = 1) (hWF : W * Fo = Fo * W) (hWX : W * X = X * W)
    (hPw : Pw = X * (P0 * Xᴴ)) :
    (Fo * X * G * Xᴴ * Foᴴ - W) * (Fo * Pw * Foᴴ) = Fo * X * ((G - W) * P0) * (Xᴴ * Foᴴ) := by
  have k1 : Fo * X * G * Xᴴ * Foᴴ * (Fo * Pw * Foᴴ) = Fo * X * (G * P0) * (Xᴴ * Foᴴ) := by
    simp only [Matrix.mul_assoc]
    rw [cancel_left hFF, hPw]
    simp only [Matrix.mul_assoc]
    rw [cancel_left hXX]
  have k2 : W * (Fo * Pw * Foᴴ) = Fo * X * (W * P0) * (Xᴴ * Foᴴ) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWF, hPw]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W X, hWX]
    simp only [Matrix.mul_assoc]
  rw [Matrix.sub_mul, k1, k2, Matrix.sub_mul G, Matrix.mul_sub, Matrix.sub_mul]

theorem norm_sandwich_le {V : Type*} [Fintype V] [DecidableEq V] {A M B : Op V q} (hA : ‖A‖ ≤ 1)
    (hB : ‖B‖ ≤ 1) : ‖A * M * B‖ ≤ ‖M‖ :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hB).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hA)))

/-- The routed free circuit of a block, with the work on `A`. -/
theorem exists_routed {Wl : List (Gate (Site L) q)} {P A : Finset (Site L)} {a b : ZMod L}
    {n₁ n₂ S D : ℕ} {ε : ℝ} (hWu : ∀ g ∈ Wl, g.IsUnitary) (hWa : ∀ g ∈ Wl, ApproxOn D S ε (restrict g.supp g.op))
    (hWP : ∀ g ∈ Wl, g.supp ⊆ P) (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L) (h₁' : 0 < n₁) (h₂' : 0 < n₂)
    (hPB : P ⊆ box a b n₁ n₂) (hAB : A ⊆ box a b n₁ n₂) (hAS : #A = S) (hAP : Disjoint A P) :
    ∃ G : Op (Site L) q, DepthOn (box a b n₁ n₂) (Wl.length * D * (4 * (n₁ + n₂) + 2)) G ∧
      ‖(G - gprod Wl) * letterProj A 0‖ ≤ Wl.length * ε := by
  have happ := approxOn_block hWu hWa hWP
  let f : Fin S → Site L := fun k => (A.equivFin.symm (Fin.cast hAS.symm k)).1
  have hfA : ∀ k, f k ∈ A := fun k => (A.equivFin.symm (Fin.cast hAS.symm k)).2
  have hf : Function.Injective f := fun k k' hk =>
    Fin.cast_injective _ (A.equivFin.symm.injective (Subtype.ext hk))
  let e : {x // x ∈ P} ⊕ Fin S ↪ Site L := ⟨Sum.elim Subtype.val f,
    Function.Injective.sumElim Subtype.val_injective hf fun y k h =>
      Finset.disjoint_left.mp hAP (hfA k) (h ▸ y.2)⟩
  have he : ∀ x, e x ∈ box a b n₁ n₂ := by
    rintro (y | k)
    · exact hPB y.2
    · exact hAB (hfA k)
  obtain ⟨G, hG, hGe⟩ := happ.on_box h₁ h₂ h₁' h₂' e he
  have e1 : extendOp (Function.Embedding.inl.trans e) (restrict P (gprod Wl)) = gprod Wl := by
    rw [show Function.Embedding.inl.trans e = Function.Embedding.subtype (· ∈ P) from rfl,
      GateBlocks.extendOp_subtype, embed_restrict (supportedOn_gprod hWP)]
  have e2 : univ.map (Function.Embedding.inr.trans e) = A := by
    ext y
    simp only [mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact hfA k
    · intro hy
      refine ⟨Fin.cast hAS (A.equivFin ⟨y, hy⟩), ?_⟩
      change (A.equivFin.symm (Fin.cast hAS.symm (Fin.cast hAS (A.equivFin ⟨y, hy⟩)))).1 = y
      simp
  rw [e1, e2] at hGe
  exact ⟨G, hG, by rw [Matrix.sub_mul]; exact hGe⟩

/-- **One physical block.** The ideal gates `Wl` act on `P` and have approximate free circuits with `S` work spins.
The work sites `A` lie in a box with `P`, outside of `P`, and the forward cone of `A` in the earlier physical
circuit `Φ` misses `P`. Then the circuit that undoes this cone, swaps the letters of `w` on `A` to zero, runs
the routed free circuit, and redoes everything, is a unitary on `Λ` that acts like the ideal gates on the range
of the projection `Π = Φ P_w(A) Φ⁻¹`, up to `n ε` for `n` gates. -/
theorem exists_blockGate {Φ Wl : List (Gate (Site L) q)} {P A Λ : Finset (Site L)} {a b : ZMod L}
    {n₁ n₂ S D dΦ : ℕ} {ε : ℝ} (w : Word (Site L) q)
    (hΦu : ∀ g ∈ Φ, g.IsUnitary) (hΦd : ∀ g ∈ Φ, DepthOn g.supp dΦ g.op)
    (hWu : ∀ g ∈ Wl, g.IsUnitary) (hWa : ∀ g ∈ Wl, ApproxOn D S ε (restrict g.supp g.op))
    (hWP : ∀ g ∈ Wl, g.supp ⊆ P) (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L) (h₁' : 0 < n₁) (h₂' : 0 < n₂)
    (hPB : P ⊆ box a b n₁ n₂) (hAB : A ⊆ box a b n₁ n₂) (hAS : #A = S) (hAP : Disjoint A P)
    (hBΛ : box a b n₁ n₂ ⊆ Λ) (hconeΛ : cone Φ.reverse A ⊆ Λ) (hconeP : Disjoint (cone Φ.reverse A) P) :
    ∃ U : Gate (Site L) q, U.supp = Λ ∧ U.IsUnitary ∧
      DepthOn Λ (2 * ((hit Φ.reverse A).length * dΦ) + 2 * S + Wl.length * D * (4 * (n₁ + n₂) + 2)) U.op ∧
      ‖(U.op - gprod Wl) * proj w Φ A‖ ≤ Wl.length * ε := by
  obtain ⟨G, hG, hGe⟩ := exists_routed hWu hWa hWP h₁ h₂ h₁' h₂' hPB hAB hAS hAP
  -- the swap
  have hXu : (wordOp (swapPerm A w) : Op (Site L) q) ∈ unitary (Op (Site L) q) := wordOp_unitary _
  have hXd : DepthOn Λ S (wordOp (swapPerm A w) : Op (Site L) q) :=
    (depthOn_swap A w).mono (hAB.trans hBΛ) (le_of_eq hAS)
  have hXX : (wordOp (swapPerm A w) : Op (Site L) q)ᴴ * wordOp (swapPerm A w) = 1 := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem hXu
  have hPw : letterProj A w = wordOp (swapPerm A w) * (letterProj A 0 * (wordOp (swapPerm A w))ᴴ) := by
    rw [← Matrix.mul_assoc]; exact (swap_conj A w).symm
  have hWX : gprod Wl * wordOp (swapPerm A w) = wordOp (swapPerm A w) * gprod Wl :=
    (supportedOn_gprod hWP).mul_comm (supportedOn_swap A w) hAP.symm
  generalize (wordOp (swapPerm A w) : Op (Site L) q) = X at hXu hXd hXX hPw hWX
  -- the forward cone of `A`
  have hFlΦ : ∀ g ∈ (hit Φ.reverse A).reverse, g ∈ Φ := fun g hg =>
    List.mem_reverse.mp (mem_of_mem_hit (List.mem_reverse.mp hg))
  have hFlc : ∀ g ∈ (hit Φ.reverse A).reverse, g.supp ⊆ cone Φ.reverse A := fun g hg =>
    supp_subset_cone (List.mem_reverse.mp hg)
  have hFu : ∀ g ∈ (hit Φ.reverse A).reverse, g.IsUnitary := fun g hg => hΦu g (hFlΦ g hg)
  have hFd : DepthOn Λ ((hit Φ.reverse A).length * dΦ) (gprod (hit Φ.reverse A).reverse) := by
    have := DepthOn.list_prod (Λ := Λ) (d := dΦ) (l := (hit Φ.reverse A).reverse.map Gate.op) fun U hU => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hU
      exact (hΦd g (hFlΦ g hg)).mono_region ((hFlc g hg).trans hconeΛ)
    rwa [List.length_map, List.length_reverse] at this
  have hFF : (gprod (hit Φ.reverse A).reverse)ᴴ * gprod (hit Φ.reverse A).reverse = 1 := by
    rw [← ginv_eq_conjTranspose hFu, ginv_mul_gprod]
  have hFn : ‖gprod (hit Φ.reverse A).reverse‖ ≤ 1 := norm_le_one_of_unitary (gprod_mem_unitary hFu)
  have hproj : proj w Φ A = gprod (hit Φ.reverse A).reverse * letterProj A w *
      (gprod (hit Φ.reverse A).reverse)ᴴ := by
    rw [proj, conj_eq_hit_reverse Φ (supportedOn_letterProj A w), ginv_eq_conjTranspose hFu]
  have hWF : gprod Wl * gprod (hit Φ.reverse A).reverse = gprod (hit Φ.reverse A).reverse * gprod Wl :=
    (commute_gprod_of_disjoint (supportedOn_gprod hWP) fun g hg =>
      disjoint_of_subset_left (hFlc g hg) hconeP).eq
  generalize gprod (hit Φ.reverse A).reverse = Fo at hFd hFF hFn hproj hWF
  -- the physical operator
  have hUd : DepthOn Λ (2 * ((hit Φ.reverse A).length * dΦ) + 2 * S + Wl.length * D * (4 * (n₁ + n₂) + 2))
      (Fo * X * G * Xᴴ * Foᴴ) :=
    ((((hFd.mul hXd).mul (hG.mono_region hBΛ)).mul hXd.conjTranspose).mul hFd.conjTranspose).mono_depth
      (le_of_eq (by ring))
  refine ⟨Gate.ofUnitary Λ _ hUd.supportedOn hUd.unitary, rfl, Gate.isUnitary_ofUnitary _ _ _ _, hUd, ?_⟩
  rw [Gate.ofUnitary_op, hproj, block_algebra hFF hXX hWF hWX hPw]
  have hn1 : ‖Fo * X‖ ≤ 1 := (norm_mul_le _ _).trans (by
    nlinarith [norm_nonneg Fo, norm_nonneg X, norm_le_one_of_unitary hXu])
  have hn2 : ‖Xᴴ * Foᴴ‖ ≤ 1 := by rw [← conjTranspose_mul, Matrix.l2_opNorm_conjTranspose]; exact hn1
  exact (norm_sandwich_le hn1 hn2).trans hGe

end Block

end PhysicalFrames
end GibbsDepth
