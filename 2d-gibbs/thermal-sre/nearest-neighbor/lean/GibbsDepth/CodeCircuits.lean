import GibbsDepth.ExactCodes
import GibbsDepth.BlockRegistersAux
import GibbsDepth.LocalReplacementAux

/-!
# Exact encoders for the hiding codes

The vectors of a code of `ExactCodes.lean` are superpositions over the seeds of product vectors, whose
one-site vectors depend on the letters of a linear code over `ℤ/q` and on a label of Lemma 28. This file gives
exact free circuits for them. The registers are the message (`Y`), the tile (`V`) and the work spins.

* `freeDepthOn_linear`: affine maps over `ℤ/q` are circuits of depth `rows * (columns + 1)`.
* `mulVec_putWord`, `extendOp_mulVec_prodVec`: operators on some of the spins act on product vectors.
* `siteCircuit`: the computation of the letters and of the label of one site. `siteStep`: compute, apply a
  gate at the site that is controlled by `J + 4` work spins, and undo the computation.
* `seedCircuit`: the superposition over the seeds, with the phases of the member of the ensemble.
* `eraseCircuit`: the seed and the message are linear functions of the letters at the storage sites
  (`exists_left_inverse`), which are still in the computational basis. So both registers are erased.

**Results.**
* `exists_encoder_factors`: the encoder is a product of circuits and of operators `P x` on few spins, for all
  choices of the one-site vectors. This is multilinear in the one-site vectors, and it is used for power
  series of vectors. `prepOp F` is such an operator, and it is linear in `F` (`prepOp_add`, `prepOp_smul`,
  `hasSum_prepOp`, `norm_prepOp_le`).
* `exists_encoder`: for unit vectors, a unitary circuit maps the message on its register to the vector of the
  message on the tile. The message register and the work spins are blank at the end.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace CodeCircuits
open QuantumCode WordPhase ExactCodes


/-! ### Operators on product vectors -/

section States
variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} {Z : Finset W} {A : Op W q}

/-- The one-site vectors of the word `b` on `Z`, and those of `φ` elsewhere. -/
def putWord (Z : Finset W) (b : Word W q) (φ : W → Fin q → ℂ) (i : W) : Fin q → ℂ :=
  if i ∈ Z then Pi.single (b i) 1 else φ i

omit [Fintype W] in
theorem putWord_self {b : Word W q} {φ : W → Fin q → ℂ} (h : ∀ i ∈ Z, φ i = Pi.single (b i) 1) :
    putWord Z b φ = φ := funext fun i => by
  rw [putWord]
  split_ifs with hi
  exacts [(h i hi).symm, rfl]

/-- An operator on `Z` that maps the word `b` to the word `b'` does so next to arbitrary one-site vectors
off `Z`. -/
theorem mulVec_putWord (hA : SupportedOn Z A) {b b' : Word W q}
    (h : A *ᵥ Pi.single b 1 = Pi.single b' 1) (hb : AgreeOff Z b' b) (φ : W → Fin q → ℂ) :
    A *ᵥ prodVec (putWord Z b φ) = prodVec (putWord Z b' φ) := by
  ext i
  set j₀ : Word W q := fun x => if x ∈ Z then b x else i x with hj₀
  set i₀ : Word W q := fun x => if x ∈ Z then i x else b x with hi₀
  have h1 : A i j₀ = if i₀ = b' then 1 else 0 := by
    have h2 : A i j₀ = A i₀ b := hA.same _ _ _ _ (fun x hx => by simp [hj₀, hx])
      (fun x hx => by simp [hi₀, hx])
      (fun x hx => by simp [hi₀, hx]) fun x hx => by simp [hj₀, hx]
    have h3 := congrFun h i₀
    rw [mulVec_single_one, col_apply, Pi.single_apply] at h3
    rw [h2, h3]
  have h4 : ∀ j, j ≠ j₀ → A i j * prodVec (putWord Z b φ) j = 0 := fun j hj => by
    by_cases h5 : AgreeOff Z i j
    · obtain ⟨x, hx⟩ := Function.ne_iff.mp hj
      have hxZ : x ∈ Z := by
        by_contra hxZ
        exact hx (by simp [hj₀, hxZ, h5 x hxZ])
      have : prodVec (putWord Z b φ) j = 0 := by
        refine prod_eq_zero (mem_univ x) ?_
        rw [putWord, if_pos hxZ, Pi.single_apply, if_neg]
        simpa [hj₀, hxZ] using hx
      rw [this, mul_zero]
    · rw [hA.zero _ _ h5, zero_mul]
  rw [mulVec, dotProduct, sum_eq_single j₀ (fun j _ => h4 j) (by simp), h1]
  simp only [prodVec]
  by_cases h6 : i₀ = b'
  · rw [if_pos h6, one_mul]
    refine prod_congr rfl fun x _ => ?_
    by_cases hx : x ∈ Z
    · have h7 : i x = b' x := by rw [← h6]; simp [hi₀, hx]
      have h8 : j₀ x = b x := if_pos hx
      rw [putWord, putWord, if_pos hx, if_pos hx, h7, h8, Pi.single_eq_same, Pi.single_eq_same]
    · simp [putWord, hx, hj₀]
  · rw [if_neg h6, zero_mul]
    obtain ⟨x, hx⟩ := Function.ne_iff.mp h6
    have hxZ : x ∈ Z := by
      by_contra hxZ
      exact hx (by simp [hi₀, hxZ, hb x hxZ])
    refine (prod_eq_zero (mem_univ x) ?_).symm
    rw [putWord, if_pos hxZ, Pi.single_apply, if_neg]
    simpa [hi₀, hxZ] using hx

/-- An operator along an injection acts on the one-site vectors at these spins. -/
theorem extendOp_mulVec_prodVec {V : Type*} [Fintype V] [DecidableEq V] (e : V ↪ W) (A : Op V q)
    {φ : W → Fin q → ℂ} {ψ : V → Fin q → ℂ} (h : A *ᵥ prodVec (fun v => φ (e v)) = prodVec ψ) :
    extendOp e A *ᵥ prodVec φ = prodVec (Function.extend e ψ φ) := by
  have hs : ∀ χ : W → ℂ, ∏ w, χ w = (∏ v, χ (e v)) * ∏ w ∈ (univ.map e)ᶜ, χ w := fun χ => by
    rw [← prod_mul_prod_compl (univ.map e), prod_map]
  ext i
  have hi := congrFun h fun v => i (e v)
  rw [mulVec, dotProduct] at hi ⊢
  rw [← Fintype.sum_of_injective (fillWord e i) (fillWord_injective e i)
    (fun j => A (fun v => i (e v)) j * (prodVec (fun v => φ (e v)) j * ∏ w ∈ (univ.map e)ᶜ, φ w (i w)))
    (fun j => extendOp e A i j * prodVec φ j) (fun j hj => ?_) fun j => ?_]
  · simp only [← mul_assoc]
    rw [← sum_mul, hi, prodVec_apply, prodVec_apply, hs]
    congr 1
    · exact prod_congr rfl fun v _ => by rw [e.injective.extend_apply]
    · refine prod_congr rfl fun w hw => ?_
      rw [Function.extend_apply' _ _ _ fun ⟨v, hv⟩ => mem_compl.mp hw (hv ▸ mem_map_of_mem e (mem_univ v))]
  · dsimp only
    rw [extendOp_apply, if_neg, zero_mul]
    exact fun h1 => hj ⟨fun v => j (e v), ((fillWord_eq_iff e i _ j).mpr ⟨fun y hy =>
      (h1 y hy).symm, rfl⟩).symm⟩
  · dsimp only
    rw [extendOp_apply, if_pos]
    · rw [prodVec_apply (b := φ), hs]
      simp only [fillWord_apply]
      congr 2
      refine prod_congr rfl fun w hw => ?_
      rw [fillWord_off e i j (y := w) fun v hv => mem_compl.mp hw (hv ▸ mem_map_of_mem e (mem_univ v))]
    · exact fun y hy => (fillWord_off e i j (y := y) fun v hv => hy (hv ▸ mem_map_of_mem e (mem_univ v))).symm

end States

/-! ### Linear maps -/

section Linear
variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]

/-- The letters on `T` receive an affine function of the letters on `S`. -/
def IsLinear (T S : Finset W) (a : W → W → ZMod q) (β : W → ZMod q) (f : Word W q → W → Fin q) : Prop :=
  ∀ w, ∀ x ∈ T, ZMod.finEquiv q (f w x) = ∑ j ∈ S, a x j * ZMod.finEquiv q (w j) + β x

theorem freeDepthOn_shear_single {S : Finset W} {x : W} (hx : x ∉ S) (a : W → ZMod q) (β : ZMod q)
    {f : Word W q → W → Fin q}
    (hf : ∀ w, ZMod.finEquiv q (f w x) = ∑ j ∈ S, a j * ZMod.finEquiv q (w j) + β) :
    FreeDepthOn (insert x S) (#S + 1) (wordOp (shear {x} f) : Op W q) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    refine (FreeDepthOn.gate (Z := {x}) (by simp) (wordOp_supportedOn (fun w y hy => shear_of_notMem hy)
      fun w w' hw y hy => ?_) (wordOp_unitary _)).mono (by simp) (by simp)
    obtain rfl := mem_singleton.mp hy
    have h1 : ∀ w w', f w y = f w' y := fun w w' => (ZMod.finEquiv q).injective (by rw [hf, hf]; simp)
    rw [shear_of_mem hy, shear_of_mem hy, hw y hy, h1]
  | insert i S hi ih =>
    rw [mem_insert, not_or] at hx
    let g : Word W q → W → Fin q := fun w _ => (ZMod.finEquiv q).symm (∑ j ∈ S,
      a j * ZMod.finEquiv q (w j) + β)
    let h : Word W q → W → Fin q := fun w _ => (ZMod.finEquiv q).symm (a i * ZMod.finEquiv q (w i))
    have e : shear {x} f = shear {x} g * shear {x} h := by
      ext1 w
      funext y
      rw [Equiv.Perm.mul_apply, shear_apply, shear_apply, shear_apply]
      by_cases hy : y ∈ ({x} : Finset W)
      · obtain rfl := mem_singleton.mp hy
        rw [if_pos hy, if_pos hy, if_pos hy]
        have h1 : zeroOn {y} (shear {y} h w) = zeroOn {y} w := zeroOn_congr fun s hs => shear_of_notMem hs
        rw [h1]
        refine (ZMod.finEquiv q).injective ?_
        simp only [map_add, hf, g, h, RingEquiv.apply_symm_apply, sum_insert hi]
        ring
      · rw [if_neg hy, if_neg hy, if_neg hy]
    have h1 := ih hx.2 (f := g) fun w => by simp [g]
    have h2 : FreeDepthOn {x, i} 1 (wordOp (shear {x} h) : Op W q) := by
      refine .gate card_le_two (wordOp_supportedOn (fun w y hy => shear_of_notMem fun h' => hy (by
        simp [mem_singleton.mp h'])) fun w w' hw y hy => ?_) (wordOp_unitary _)
      rw [shear_apply, shear_apply, hw y hy]
      have h3 : zeroOn {x} w i = zeroOn {x} w' i := by
        rw [zeroOn_of_notMem (by simpa using Ne.symm hx.1), zeroOn_of_notMem (by simpa using Ne.symm hx.1),
          hw i (by simp)]
      simp only [h, h3]
    rw [e, wordOp_mul, card_insert_of_notMem hi]
    exact (h1.mono_region (insert_subset_insert x (subset_insert i S))).mul
      (h2.mono_region (insert_subset_insert x (singleton_subset_iff.mpr (mem_insert_self i S))))

/-- **Affine maps over `ℤ/q`** are circuits of depth `rows * (columns + 1)`. -/
theorem freeDepthOn_linear {T S : Finset W} (hd : Disjoint T S) {a : W → W → ZMod q} {β : W → ZMod q}
    {f : Word W q → W → Fin q} (hf : IsLinear T S a β f) :
    FreeDepthOn (T ∪ S) (#T * (#S + 1)) (wordOp (shear T f) : Op W q) := by
  -- a function that depends on `S` only
  let g : Word W q → W → Fin q := fun w x =>
    (ZMod.finEquiv q).symm (∑ j ∈ S, a x j * ZMod.finEquiv q (w j) + β x)
  have hg : ∀ w, ∀ x ∈ T, f w x = g w x := fun w x hx => (ZMod.finEquiv q).injective (by
    rw [hf w x hx]; simp [g])
  have e : shear T f = shear T g := by
    ext1 w
    funext x
    rw [shear_apply, shear_apply]
    split_ifs with hx
    · rw [hg _ _ hx]
    · rfl
  rw [e]
  clear hf hg e f
  induction T using Finset.induction_on with
  | empty =>
    have : shear (∅ : Finset W) g = 1 := by
      ext1 w
      funext s
      exact shear_of_notMem (notMem_empty s)
    rw [this, wordOp_one]
    exact .one _ _
  | insert x T hx ih =>
    have hxS : x ∉ S := disjoint_left.mp hd (mem_insert_self x T)
    have hTS : Disjoint T S := disjoint_of_subset_left (subset_insert x T) hd
    rw [insert_eq, shear_union (disjoint_singleton_left.mpr hx) fun w w' h => ?_, wordOp_mul, ← insert_eq,
      card_insert_of_notMem hx, add_mul, one_mul, add_comm]
    · refine (FreeDepthOn.mono_region (freeDepthOn_shear_single hxS (a x) (β x) (f := g) fun w => by simp [g])
        ?_).mul ((ih hTS).mono_region ?_)
      · exact insert_subset (mem_union_left _ (mem_insert_self x T)) subset_union_right
      · exact union_subset_union_left (subset_insert x T)
    · funext y
      simp only [g]
      congr 2
      refine sum_congr rfl fun j hj => ?_
      rw [h j fun hj' => disjoint_right.mp hd hj (by rwa [insert_eq])]

omit [Fintype W] in
/-- The action on a basis word. -/
theorem shear_linear_apply {T S : Finset W} (hd : Disjoint T S) {a : W → W → ZMod q} {β : W → ZMod q}
    {f : Word W q → W → Fin q} (hf : IsLinear T S a β f) (w : Word W q) {x : W} (hx : x ∈ T) :
    ZMod.finEquiv q (shear T f w x) =
      ZMod.finEquiv q (w x) + (∑ j ∈ S, a x j * ZMod.finEquiv q (w j) + β x) := by
  rw [shear_of_mem hx, map_add, hf _ _ hx]
  congr 2
  refine sum_congr rfl fun j hj => ?_
  rw [zeroOn_of_notMem (disjoint_right.mp hd hj)]

/-- An affine function of the letters on `S`. -/
def linFun (S : Finset W) (a : W → W → ZMod q) (β : W → ZMod q) (w : Word W q) (x : W) : Fin q :=
  (ZMod.finEquiv q).symm (∑ j ∈ S, a x j * ZMod.finEquiv q (w j) + β x)

omit [Fintype W] [DecidableEq W] in
theorem isLinear_linFun (T S : Finset W) (a : W → W → ZMod q) (β : W → ZMod q) :
    IsLinear T S a β (linFun S a β) := fun w x _ => by rw [linFun, RingEquiv.apply_symm_apply]

end Linear

/-! ### The registers -/

section Registers

/-- The work spins of the encoder: the seed, the letters of one site, the digits of one label, a flag. -/
abbrev Work (D : Type*) (J m : ℕ) := D ⊕ (Fin (J + 1) ⊕ (Fin (m + 2) ⊕ Unit))

/-- The message, the tile and the work spins. -/
abbrev Reg (Y V D : Type*) (J m : ℕ) := (Y ⊕ V) ⊕ Work D J m

variable {Y V D : Type*} {J m q : ℕ}

/-- The one-site vectors of a word. -/
def bas {X : Type*} (w : Word X q) (i : X) : Fin q → ℂ := Pi.single (w i) 1

/-- The one-site vectors of the registers: words on all registers but the tile. -/
def state (y : Word Y q) (φ : V → Fin q → ℂ) (s : Word D q) (u : Word (Fin (J + 1)) q)
    (l : Word (Fin (m + 2)) q) (z : Fin q) : Reg Y V D J m → Fin q → ℂ :=
  Sum.elim (Sum.elim (bas y) φ) (Sum.elim (bas s) (Sum.elim (bas u) (Sum.elim (bas l) fun _ =>
      Pi.single z 1)))

variable [NeZero q]

/-- The word on the registers, with zeros on the tile. -/
def regWord (y : Word Y q) (s : Word D q) (u : Word (Fin (J + 1)) q)
    (l : Word (Fin (m + 2)) q) (z : Fin q) : Word (Reg Y V D J m) q :=
  Sum.elim (Sum.elim y 0) (Sum.elim s (Sum.elim u (Sum.elim l fun _ => z)))

/-- The tile. -/
def tileEmb : V ↪ Reg Y V D J m := Function.Embedding.inr.trans Function.Embedding.inl

/-- The message register. -/
def msgEmb : Y ↪ Reg Y V D J m := Function.Embedding.inl.trans Function.Embedding.inl

/-- The seed and the message. -/
def inputEmb : D ⊕ Y ↪ Reg Y V D J m :=
  ⟨Sum.elim (fun d => .inr (.inl d)) fun i => .inl (.inl i), by
    rintro (a | a) (b | b) h <;> simp_all⟩

/-- The registers that are computed for one site: letters and label digits. -/
def siteEmb : Fin (J + 1) ⊕ Fin (m + 2) ↪ Reg Y V D J m :=
  ⟨Sum.elim (fun j => .inr (.inr (.inl j))) fun l => .inr (.inr (.inr (.inl l))), by
    rintro (a | a) (b | b) h <;> simp_all⟩

variable [Fintype Y] [Fintype V] [Fintype D] [DecidableEq Y] [DecidableEq V] [DecidableEq D]

/-- All registers but the tile. -/
def offTile : Finset (Reg Y V D J m) := (univ.map tileEmb)ᶜ

theorem state_eq (y : Word Y q) (φ : V → Fin q → ℂ) (s : Word D q) (u : Word (Fin (J + 1)) q)
    (l : Word (Fin (m + 2)) q) (z : Fin q) :
    state y φ s u l z = putWord offTile (regWord y s u l z) (Sum.elim (Sum.elim 0 φ) 0) := by
  funext ρ
  rcases ρ with (i | x) | d | j | l' | _ <;> simp [state, regWord, putWord, offTile, tileEmb, bas]

/-- An operator off the tile that maps one word to another acts on the states of the registers. -/
theorem mulVec_state {A : Op (Reg Y V D J m) q} (hA : SupportedOn offTile A) {y y' : Word Y q}
    {s s' : Word D q} {u u' : Word (Fin (J + 1)) q} {l l' : Word (Fin (m + 2)) q} {z z' : Fin q}
    (h : A *ᵥ Pi.single (regWord y s u l z) 1 = Pi.single (regWord y' s' u' l' z') 1)
    (φ : V → Fin q → ℂ) :
    A *ᵥ prodVec (state y φ s u l z) = prodVec (state y' φ s' u' l' z') := by
  rw [state_eq, state_eq]
  refine mulVec_putWord hA h (fun ρ hρ => ?_) _
  obtain ⟨x, -, rfl⟩ := mem_map.mp (not_not.mp fun h' => hρ (mem_compl.mpr h'))
  rfl

theorem inputEmb_subset : (univ : Finset (D ⊕ Y)).map inputEmb ⊆ (offTile : Finset (Reg Y V D J m)) :=
  fun ρ hρ => by
    obtain ⟨σ, -, rfl⟩ := mem_map.mp hρ
    rcases σ with d | i <;> simp [offTile, tileEmb, inputEmb]

theorem siteEmb_subset :
    (univ : Finset (Fin (J + 1) ⊕ Fin (m + 2))).map siteEmb ⊆ (offTile : Finset (Reg Y V D J m)) :=
  fun ρ hρ => by
    obtain ⟨σ, -, rfl⟩ := mem_map.mp hρ
    rcases σ with d | i <;> simp [offTile, tileEmb, siteEmb]

theorem disjoint_site_input : Disjoint ((univ : Finset (Fin (J + 1) ⊕ Fin (m + 2))).map siteEmb)
    ((univ : Finset (D ⊕ Y)).map (inputEmb : D ⊕ Y ↪ Reg Y V D J m)) := by
  rw [disjoint_left]
  intro ρ h h'
  obtain ⟨σ, -, rfl⟩ := mem_map.mp h
  obtain ⟨τ, -, h2⟩ := mem_map.mp h'
  rcases σ with j | l <;> rcases τ with d | i <;> simp [siteEmb, inputEmb] at h2

/-- The flag. -/
def flagReg : Reg Y V D J m := .inr (.inr (.inr (.inr ())))

/-- The first `m` digits of the label. -/
def leadEmb : Fin m ↪ Reg Y V D J m :=
  ⟨fun j => .inr (.inr (.inr (.inl (Fin.castAdd 2 j)))), fun i j h => by simpa using h⟩

/-! ### The computation of the letters and of the label of one site -/

variable {U : Finset V} {good : Finset V → Prop} (c : Code q V D Y J U good) (r : V × Fin (J + 1) → ZMod q)
  (M : V → Matrix (Fin (m + 2)) Y (ZMod q)) (t : V → Fin (m + 2) → ZMod q) (x : V)

/-- The linear part of the computation for the site `x`. -/
def siteCoef : Reg Y V D J m → Reg Y V D J m → ZMod q
  | .inr (.inr (.inl j)), .inr (.inl d) => c.G (x, j) (.inl d)
  | .inr (.inr (.inl j)), .inl (.inl i) => c.G (x, j) (.inr i)
  | .inr (.inr (.inr (.inl l))), .inl (.inl i) => M x l i
  | _, _ => 0

/-- The shifts for the site `x`. -/
def siteShifts : Reg Y V D J m → ZMod q
  | .inr (.inr (.inl j)) => r (x, j)
  | .inr (.inr (.inr (.inl l))) => t x l
  | _ => 0

/-- The digits of the label of the site `x`. -/
def labelDigits (y : Word Y q) : Word (Fin (m + 2)) q := digits.symm (M x *ᵥ digits y + t x)

/-- The flag is one if the first `m` digits vanish. -/
def flagLetter (l : Word (Fin (m + 2)) q) : Fin q := if ∀ j : Fin m, l (Fin.castAdd 2 j) = 0 then 1 else 0

/-- The computation of the letters, the label digits and the flag for the site `x`. -/
def siteCircuit : Op (Reg Y V D J m) q :=
  flag flagReg (univ.map leadEmb) 0 * wordOp (shear (univ.map siteEmb)
    (linFun (univ.map inputEmb) (siteCoef c M x) (siteShifts r t x)))

theorem flagReg_notMem : (flagReg : Reg Y V D J m) ∉ (univ : Finset (Fin m)).map leadEmb := by
  simp [flagReg, leadEmb]

theorem freeDepthOn_siteCircuit (hq : 2 ≤ q) : FreeDepthOn offTile
    ((2 * m ^ 2 + 1) + (J + 1 + (m + 2)) * (Fintype.card D + Fintype.card Y + 1))
    (siteCircuit c r M t x) := by
  refine FreeDepthOn.mul ?_ ?_
  · have h := freeDepthOn_flag hq (flagReg_notMem (Y := Y) (V := V) (D := D) (J := J) (m := m)) (0 : Word _ q)
    rw [card_map, card_univ, Fintype.card_fin] at h
    refine h.mono_region (insert_subset (by simp [offTile, tileEmb, flagReg]) fun ρ hρ => ?_)
    obtain ⟨j, -, rfl⟩ := mem_map.mp hρ
    simp [offTile, tileEmb, leadEmb]
  · have h := freeDepthOn_linear (disjoint_site_input (Y := Y) (V := V) (D := D) (J := J) (m := m))
      (isLinear_linFun _ (univ.map inputEmb) (siteCoef c M x) (siteShifts r t x))
    rw [card_map, card_map, card_univ, card_univ, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin] at h
    exact h.mono_region (union_subset siteEmb_subset inputEmb_subset)

theorem shear_site (y : Word Y q) (s : Word D q) :
    shear (univ.map siteEmb) (linFun (univ.map inputEmb) (siteCoef c M x) (siteShifts r t x))
      (regWord y s 0 0 0 : Word (Reg Y V D J m) q) =
        regWord y s (c.letters r s y x) (labelDigits M t x y) 0 := by
  have hsum : ∀ ρ : Reg Y V D J m, ∑ j ∈ univ.map inputEmb, siteCoef c M x ρ j *
      ZMod.finEquiv q (regWord y s 0 0 0 j) = (∑ d, siteCoef c M x ρ (.inr (.inl d)) * ZMod.finEquiv q (s d))
        +
        ∑ i, siteCoef c M x ρ (.inl (.inl i)) * ZMod.finEquiv q (y i) := fun ρ => by
    rw [sum_map, Fintype.sum_sum_type]
    rfl
  have h1 := fun (ρ : Reg Y V D J m) (hρ : ρ ∈ univ.map siteEmb) =>
    shear_linear_apply (q := q) (disjoint_site_input (Y := Y) (V := V) (D := D) (J := J) (m := m))
      (isLinear_linFun _ (univ.map inputEmb) (siteCoef c M x) (siteShifts r t x)) (regWord y s 0 0 0) hρ
  have hoff : ∀ ρ : Reg Y V D J m, ρ ∉ univ.map siteEmb →
      shear (univ.map siteEmb) (linFun (univ.map inputEmb) (siteCoef c M x) (siteShifts r t x))
        (regWord y s 0 0 0 : Word (Reg Y V D J m) q) ρ = (regWord y s 0 0 0 : Word (Reg Y V D J m) q) ρ :=
    fun ρ hρ => shear_of_notMem hρ
  funext ρ
  rcases ρ with (i | x') | d | j | l | _
  · rw [hoff _ (by simp [siteEmb])]; rfl
  · rw [hoff _ (by simp [siteEmb])]; rfl
  · rw [hoff _ (by simp [siteEmb])]; rfl
  · refine (ZMod.finEquiv q).injective ?_
    rw [h1 (.inr (.inr (.inl j))) (mem_map.mpr ⟨.inl j, mem_univ _, rfl⟩), hsum]
    change ZMod.finEquiv q 0 + _ = digits (c.letters r s y x) j
    rw [Code.letters, Equiv.apply_symm_apply, map_zero, zero_add, Pi.add_apply, mulVec, dotProduct,
      Fintype.sum_sum_type]
    rfl
  · refine (ZMod.finEquiv q).injective ?_
    rw [h1 (.inr (.inr (.inr (.inl l)))) (mem_map.mpr ⟨.inr l, mem_univ _, rfl⟩), hsum]
    change ZMod.finEquiv q 0 + _ = digits (labelDigits M t x y) l
    rw [labelDigits, Equiv.apply_symm_apply, map_zero, zero_add, Pi.add_apply, mulVec, dotProduct,
      sum_eq_zero fun d _ => zero_mul _, zero_add]
    rfl
  · rw [hoff _ (by simp [siteEmb])]; rfl

theorem siteCircuit_mulVec (hq : 2 ≤ q) (y : Word Y q) (s : Word D q) (φ : V → Fin q → ℂ) :
    siteCircuit c r M t x *ᵥ prodVec (state y φ s 0 0 0) =
      prodVec (state y φ s (c.letters r s y x) (labelDigits M t x y) (flagLetter (labelDigits M t x y))) := by
  refine mulVec_state (freeDepthOn_siteCircuit c r M t x hq).supportedOn ?_ φ
  rw [siteCircuit, ← mulVec_mulVec, wordOp_mulVec_single, shear_site,
    flag_mulVec_single hq flagReg_notMem _ _ rfl]
  congr 1
  have h1 : (∀ ρ ∈ (univ : Finset (Fin m)).map (leadEmb : Fin m ↪ Reg Y V D J m),
      (regWord y s (c.letters r s y x) (labelDigits M t x y) 0 : Word (Reg Y V D J m) q) ρ =
        (0 : Word (Reg Y V D J m) q) ρ) ↔ ∀ j : Fin m, labelDigits M t x y (Fin.castAdd 2 j) = 0 := by
    simp only [mem_map, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    rfl
  by_cases h : ∀ j : Fin m, labelDigits M t x y (Fin.castAdd 2 j) = 0
  · rw [flagLetter, if_pos h]
    refine (if_pos (h1.mpr h)).trans (funext fun ρ => ?_)
    rcases ρ with (i | x') | d | j | l | _ <;> simp [regWord, flagReg]
  · rw [flagLetter, if_neg h]
    exact if_neg (mt h1.mp h)

/-! ### The gate at one site -/

/-- The controls of the gate at one site: the letters, the flag and the last two digits of the label. -/
abbrev Ctl (J : ℕ) := Fin (J + 1) ⊕ Fin 3

/-- The controls among the work spins. -/
def ctlWork : Ctl J ↪ Work D J m :=
  ⟨Sum.elim (fun j => .inr (.inl j)) ![.inr (.inr (.inr ())), .inr (.inr (.inl (Fin.natAdd m 0))),
    .inr (.inr (.inl (Fin.natAdd m 1)))], by
    rintro (a | a) (b | b) h
    · simpa using h
    · fin_cases b <;> simp at h
    · fin_cases a <;> simp at h
    · fin_cases a <;> fin_cases b <;> simp at h ⊢⟩

/-- The site `x` and the controls, for controls among the work spins `B`. -/
def gateEmb {B : Type*} (e : Ctl J ↪ B) (x : V) : Unit ⊕ Ctl J ↪ (Y ⊕ V) ⊕ B :=
  ⟨Sum.elim (fun _ => .inl (.inr x)) fun i => .inr (e i), by
    rintro (a | a) (b | b) h
    · rfl
    · simp at h
    · simp at h
    · simpa using h⟩

/-- `P` maps the blank spin next to the controls `κ` to the vector `F κ`. -/
def Prepares {C : Type*} [Fintype C] [DecidableEq C] (F : Word C q → Fin q → ℂ) (P : Op (Unit ⊕ C) q) :
    Prop :=
  ∀ κ : Word C q, P *ᵥ Pi.single (Sum.elim (fun _ => 0) κ) 1 = prodVec (Sum.elim (fun _ => F κ) (bas κ))

/-- The controls of one site. -/
def ctlWord (u : Word (Fin (J + 1)) q) (l : Word (Fin (m + 2)) q) (z : Fin q) : Word (Ctl J) q :=
  Sum.elim u ![z, l (Fin.natAdd m 0), l (Fin.natAdd m 1)]

theorem gate_mulVec {F : Word (Ctl J) q → Fin q → ℂ} {P : Op (Unit ⊕ Ctl J) q} (hP : Prepares F P)
    (y : Word Y q) {φ : V → Fin q → ℂ} (hφ : φ x = Pi.single 0 1) (s : Word D q)
    (u : Word (Fin (J + 1)) q) (l : Word (Fin (m + 2)) q) (z : Fin q) :
    extendOp (gateEmb ctlWork x : Unit ⊕ Ctl J ↪ Reg Y V D J m) P *ᵥ prodVec (state y φ s u l z) =
      prodVec (state y (Function.update φ x (F (ctlWord u l z))) s u l z) := by
  have h0 : (fun v => (state y φ s u l z : Reg Y V D J m → Fin q → ℂ) (gateEmb ctlWork x v)) =
      bas (Sum.elim (fun _ => 0) (ctlWord u l z)) := by
    funext v
    rcases v with v | v | v
    · exact hφ
    · rfl
    · fin_cases v <;> rfl
  rw [extendOp_mulVec_prodVec (gateEmb ctlWork x) P (ψ := Sum.elim (fun _ => F (ctlWord u l z))
      (bas (ctlWord u l z)))
    (by rw [h0, ← hP]; exact congrArg _ (prodVec_single _))]
  congr 1
  funext ρ
  by_cases h : ∃ v, (gateEmb ctlWork x : Unit ⊕ Ctl J ↪ Reg Y V D J m) v = ρ
  · obtain ⟨v, rfl⟩ := h
    rw [(gateEmb ctlWork x).injective.extend_apply]
    rcases v with v | v | v
    · exact (Function.update_self x _ φ).symm
    · rfl
    · fin_cases v <;> rfl
  · rw [Function.extend_apply' _ _ _ h]
    rcases ρ with (i | x') | ρ
    · rfl
    · have hx : x' ≠ x := fun hx => h ⟨.inl (), by rw [hx]; rfl⟩
      exact (Function.update_of_ne hx _ φ).symm
    · rfl

/-- The label that is read off from a flag and two digits. -/
def ctlLabel (a : Fin q × Fin q) (κ : Word (Fin 3) q) : Fin q × Fin q := if κ 0 = 1 then (κ 1, κ 2) else a

theorem ctlLabel_eq (hq : 2 ≤ q) (a : V → Fin q × Fin q) (y : Word Y q) :
    ctlLabel (a x) ![flagLetter (labelDigits M t x y), labelDigits M t x y (Fin.natAdd m 0),
      labelDigits M t x y (Fin.natAdd m 1)] = shortLabel M a (digits y) t x := by
  have h1 : ∀ j, labelDigits M t x y j = 0 ↔ (M x *ᵥ digits y + t x) j = 0 := fun j => by
    rw [labelDigits]
    change (ZMod.finEquiv q).symm _ = 0 ↔ _
    rw [map_eq_zero_iff _ (ZMod.finEquiv q).symm.injective]
  rw [ctlLabel, shortLabel, pickLabel, flagLetter]
  simp only [h1, cons_val_zero, cons_val_one, cons_val_two]
  by_cases h : ∀ j : Fin m, (M x *ᵥ digits y + t x) (Fin.castAdd 2 j) = 0
  · rw [if_pos h, if_pos h, if_pos rfl]
    rfl
  · rw [if_neg h, if_neg h, if_neg (one_ne_zero_letter hq).symm]

/-! ### All sites -/

/-- Compute the controls, apply the gate at the site `x`, and undo the computation. -/
def siteStep (P : Op (Unit ⊕ Ctl J) q) : Op (Reg Y V D J m) q :=
  (siteCircuit c r M t x)ᴴ * extendOp (gateEmb ctlWork x) P * siteCircuit c r M t x

/-- The one-site vector at `x` for the seed `s` and the message `y`. -/
def siteVec (F : V → Word (Ctl J) q → Fin q → ℂ) (y : Word Y q) (s : Word D q) (x : V) : Fin q → ℂ :=
  F x (ctlWord (c.letters r s y x) (labelDigits M t x y) (flagLetter (labelDigits M t x y)))

theorem siteStep_mulVec (hq : 2 ≤ q) {F : V → Word (Ctl J) q → Fin q → ℂ} {P : Op (Unit ⊕ Ctl J) q}
    (hP : Prepares (F x) P) (y : Word Y q) {φ : V → Fin q → ℂ} (hφ : φ x = Pi.single 0 1) (s : Word D q) :
    (siteStep c r M t x P : Op (Reg Y V D J m) q) *ᵥ prodVec (state y φ s 0 0 0) =
      prodVec (state y (Function.update φ x (siteVec c r M t F y s x)) s 0 0 0) := by
  have hu := (Unitary.mem_iff.mp (freeDepthOn_siteCircuit c r M t x hq).unitary).1
  rw [star_eq_conjTranspose] at hu
  rw [siteStep, ← mulVec_mulVec, ← mulVec_mulVec, siteCircuit_mulVec c r M t x hq, gate_mulVec x hP y hφ,
    ← siteCircuit_mulVec c r M t x hq, mulVec_mulVec, hu, one_mulVec]
  rfl

theorem prod_siteStep_mulVec (hq : 2 ≤ q) {F : V → Word (Ctl J) q → Fin q → ℂ}
    {P : V → Op (Unit ⊕ Ctl J) q} (hP : ∀ x, Prepares (F x) (P x)) (y : Word Y q) (s : Word D q) {l : List V}
    (hl : l.Nodup) {φ : V → Fin q → ℂ} (hφ : ∀ x ∈ l, φ x = Pi.single 0 1) :
    ((l.map fun x => siteStep c r M t x (P x)).prod : Op (Reg Y V D J m) q) *ᵥ prodVec (state y φ s 0 0 0) =
      prodVec (state y (fun x => if x ∈ l then siteVec c r M t F y s x else φ x) s 0 0 0) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, ih hl' fun x' h => hφ x' (List.mem_cons_of_mem _ h),
      siteStep_mulVec c r M t x hq (hP x) y (by rw [if_neg hx]; exact hφ x List.mem_cons_self)]
    congr 2
    funext x'
    by_cases h : x' = x
    · subst h
      rw [Function.update_self, if_pos List.mem_cons_self]
    · rw [Function.update_of_ne h]
      by_cases h' : x' ∈ l
      · rw [if_pos h', if_pos (List.mem_cons_of_mem _ h')]
      · rw [if_neg h', if_neg fun h'' => (List.mem_cons.mp h'').elim h h']

/-! ### The superposition over the seeds -/

/-- One layer of one-site unitaries prepares the superposition over the seeds with the phases of the member
`p` of the ensemble. -/
def seedCircuit (p : Word D q) : Op (Reg Y V D J m) q :=
  productOp (Sum.elim (fun _ => 1) (Sum.elim (fun d => siteClock (p d) * fourier q) fun _ => 1))

theorem freeDepth_seedCircuit (p : Word D q) : FreeDepth 1 (seedCircuit p : Op (Reg Y V D J m) q) := by
  refine .layer (freeLayerOn_productOp fun ρ => ?_)
  have hF : fourier q ∈ unitary (Matrix (Fin q) (Fin q) ℂ) := by
    rw [Unitary.mem_iff, star_eq_conjTranspose]
    exact ⟨mul_eq_one_comm.mp fourier_mul_star, fourier_mul_star⟩
  rcases ρ with ρ | d | ρ
  exacts [one_mem _, mul_mem (siteClock_mem_unitary _) hF, one_mem _]

theorem seedCircuit_mulVec (p : Word D q) (y : Word Y q) (φ : V → Fin q → ℂ) :
    (seedCircuit p : Op (Reg Y V D J m) q) *ᵥ prodVec (state y φ 0 0 0 0) =
      ((√((q ^ Fintype.card D : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ • ∑ s, seedPhase p s • prodVec (state y φ s 0 0 0) := by
  rw [seedCircuit, productOp_mulVec_prodVec]
  funext w
  -- the factors off the seed register
  have hs : ∀ χ : Reg Y V D J m → Fin q → ℂ, prodVec χ w =
      (∏ d, χ (.inr (.inl d)) (w (.inr (.inl d)))) *
        ((∏ ρ, χ (.inl ρ) (w (.inl ρ))) * ∏ ρ, χ (.inr (.inr ρ)) (w (.inr (.inr ρ)))) := fun χ => by
    rw [prodVec_apply, Fintype.prod_sum_type, Fintype.prod_sum_type (fun ρ : Work D J m =>
      χ (.inr ρ) (w (.inr ρ)))]
    ring
  rw [Pi.smul_apply, Finset.sum_apply, hs]
  simp only [Pi.smul_apply, smul_eq_mul, hs]
  have h1 : ∀ d, ((siteClock (p d) * fourier q) *ᵥ (state y φ 0 0 0 0 : Reg Y V D J m → Fin q → ℂ)
      (.inr (.inl d)))
      (w (.inr (.inl d))) = ((√(q : ℝ) : ℝ) : ℂ)⁻¹ * clockRoot q ^ (p d * w (.inr (.inl d)) : ℕ) :=
        fun d => by
    change ((siteClock (p d) * fourier q) *ᵥ Pi.single 0 1) _ = _
    rw [mulVec_single_one, col_apply, siteClock, diagonal_mul, fourier, of_apply]
    simp [mul_comm]
  have h2 : ∀ s : Word D q, ∏ d, (state y φ s 0 0 0 : Reg Y V D J m → Fin q → ℂ) (.inr (.inl d))
      (w (.inr (.inl d))) =
      if s = fun d => w (.inr (.inl d)) then 1 else 0 := fun s => by
    have h3 : ∀ d, (state y φ s 0 0 0 : Reg Y V D J m → Fin q → ℂ) (.inr (.inl d)) (w (.inr (.inl d))) =
        if s d = w (.inr (.inl d)) then 1 else 0 := fun d => by
      change (Pi.single (s d) 1 : Fin q → ℂ) _ = _
      rw [Pi.single_apply]
      exact if_congr eq_comm rfl rfl
    rw [prod_congr rfl fun d _ => h3 d, Fintype.prod_ite_zero, prod_const_one]
    exact if_congr funext_iff.symm rfl rfl
  have h4 : ((√((q ^ Fintype.card D : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ = ∏ _d : D, ((√(q : ℝ) : ℝ) : ℂ)⁻¹ := by
    rw [prod_const, card_univ, inv_pow, ← Complex.ofReal_pow]
    congr 2
    rw [Nat.cast_pow, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt (Nat.cast_nonneg q)]
  simp only [h2, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [sum_eq_single (fun d => w (.inr (.inl d))) (fun s _ hs' => if_neg hs') (by simp), if_pos rfl, h4,
    seedPhase]
  conv_rhs => rw [← mul_assoc, ← prod_mul_distrib]
  congr 1
  · exact prod_congr rfl fun d _ => h1 d
  · congr 1
    · exact prod_congr rfl fun ρ _ => by
        change (1 *ᵥ _) _ = _
        rw [one_mulVec]; rfl
    · exact prod_congr rfl fun ρ _ => by
        change (1 *ᵥ _) _ = _
        rw [one_mulVec]; rfl

/-! ### Erasing the seed and the message -/

omit c in
/-- The seed and the message are linear functions of the letters at the storage sites. -/
theorem exists_left_inverse (c : Code q V D Y J U good) : ∃ L : Matrix (D ⊕ Y) V (ZMod q),
    ∀ v : D ⊕ Y → ZMod q, ∀ i, ∑ x ∈ U, L i x * (c.G *ᵥ v) (x, 0) = v i := by
  let G₀ : Matrix V (D ⊕ Y) (ZMod q) := of fun x i => if x ∈ U then c.G (x, 0) i else 0
  have hG₀ : ∀ v x, (G₀ *ᵥ v) x = if x ∈ U then (c.G *ᵥ v) (x, 0) else 0 := fun v x => by
    simp only [G₀, mulVec, dotProduct, of_apply]
    split_ifs <;> simp
  have h : ∀ v : D ⊕ Y → ZMod q, (∀ i ∉ univ, v i = 0) → v ᵥ* G₀ᵀ = 0 → v = 0 := fun v _ h0 => by
    rw [vecMul_transpose] at h0
    by_contra hv
    obtain ⟨x, hx, -, h1⟩ := c.far ∅ c.good_empty v hv
    have h2 := congrFun h0 x
    rw [hG₀, if_pos hx] at h2
    exact h1 h2
  choose L hL using fun j => ClassicalLabels.exists_mulVec_eq G₀ᵀ univ h (Pi.single j 1)
  refine ⟨of L, fun v i => ?_⟩
  have h1 : L i ⬝ᵥ (G₀ *ᵥ v) = v i := by
    rw [dotProduct_mulVec]
    have h2 : L i ᵥ* G₀ = Pi.single i 1 := funext fun j => by
      have := hL i j (mem_univ j)
      rwa [mulVec_transpose] at this
    rw [h2, single_dotProduct, one_mul]
  rw [← h1, dotProduct]
  simp only [hG₀, mul_ite, mul_zero, of_apply]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

/-- The linear part of the erasing step. -/
def eraseCoef (L : Matrix (D ⊕ Y) V (ZMod q)) : Reg Y V D J m → Reg Y V D J m → ZMod q
  | .inr (.inl d), .inl (.inr x) => -L (.inl d) x
  | .inl (.inl i), .inl (.inr x) => -L (.inr i) x
  | _, _ => 0

/-- The shifts of the erasing step. -/
def eraseShifts (U : Finset V) (L : Matrix (D ⊕ Y) V (ZMod q)) : Reg Y V D J m → ZMod q
  | .inr (.inl d) => ∑ x ∈ U, L (.inl d) x * r (x, 0)
  | .inl (.inl i) => ∑ x ∈ U, L (.inr i) x * r (x, 0)
  | _ => 0

/-- The seed and the message are computed from the letters at the storage sites and subtracted. -/
def eraseCircuit (U : Finset V) (L : Matrix (D ⊕ Y) V (ZMod q)) : Op (Reg Y V D J m) q :=
  wordOp (shear (univ.map inputEmb) (linFun (U.map tileEmb) (eraseCoef L) (eraseShifts r U L)))

theorem disjoint_input_tile : Disjoint ((univ : Finset (D ⊕ Y)).map (inputEmb : D ⊕ Y ↪ Reg Y V D J m))
    (U.map tileEmb) := by
  rw [disjoint_left]
  intro ρ h h'
  obtain ⟨σ, -, rfl⟩ := mem_map.mp h
  obtain ⟨τ, -, h2⟩ := mem_map.mp h'
  rcases σ with j | l <;> simp [tileEmb, inputEmb] at h2

theorem freeDepthOn_eraseCircuit (L : Matrix (D ⊕ Y) V (ZMod q)) :
    FreeDepthOn (univ.map inputEmb ∪ U.map tileEmb) ((Fintype.card D + Fintype.card Y) * (#U + 1))
      (eraseCircuit r U L : Op (Reg Y V D J m) q) := by
  have h := freeDepthOn_linear (disjoint_input_tile (Y := Y) (V := V) (D := D) (J := J) (m := m) (U := U))
    (isLinear_linFun _ (U.map tileEmb) (eraseCoef L) (eraseShifts r U L))
  rwa [card_map, card_map, card_univ, Fintype.card_sum] at h

theorem eraseCircuit_mulVec {L : Matrix (D ⊕ Y) V (ZMod q)}
    (hL : ∀ v : D ⊕ Y → ZMod q, ∀ i, ∑ x ∈ U, L i x * (c.G *ᵥ v) (x, 0) = v i) (y : Word Y q) (s : Word D q)
    {φ : V → Fin q → ℂ} (hφ : ∀ x ∈ U, φ x = store (c.letters r s y x)) :
    (eraseCircuit r U L : Op (Reg Y V D J m) q) *ᵥ prodVec (state y φ s 0 0 0) =
      prodVec (state 0 φ 0 0 0 0) := by
  -- the words on the registers and on the storage sites
  let b : Word (Reg Y V D J m) q := Sum.elim (Sum.elim y fun x => c.letters r s y x 0) (Sum.elim s 0)
  let b' : Word (Reg Y V D J m) q := Sum.elim (Sum.elim 0 fun x => c.letters r s y x 0) (Sum.elim 0 0)
  have hA := (freeDepthOn_eraseCircuit (Y := Y) (V := V) (D := D) (J := J) (m := m) (U := U) r L).supportedOn
  have hw : shear (univ.map inputEmb) (linFun (U.map tileEmb) (eraseCoef L) (eraseShifts r U L)) b = b' := by
    have h1 := fun (ρ : Reg Y V D J m) (hρ : ρ ∈ univ.map inputEmb) =>
      shear_linear_apply (q := q) (disjoint_input_tile (Y := Y) (V := V) (D := D) (J := J) (m := m) (U := U))
        (isLinear_linFun _ (U.map tileEmb) (eraseCoef L) (eraseShifts r U L)) b hρ
    have hoff : ∀ ρ : Reg Y V D J m, ρ ∉ univ.map inputEmb →
        shear (univ.map inputEmb) (linFun (U.map tileEmb) (eraseCoef L) (eraseShifts r U L)) b ρ = b ρ :=
      fun ρ hρ => shear_of_notMem hρ
    have hlet : ∀ x, ZMod.finEquiv q (c.letters r s y x 0) =
        (c.G *ᵥ Sum.elim (digits s) (digits y)) (x, 0) + r (x, 0) := fun x => by
      change digits (c.letters r s y x) 0 = _
      rw [Code.letters, Equiv.apply_symm_apply]
      rfl
    have hsum : ∀ (i : D ⊕ Y), ∑ x ∈ U, -L i x * ZMod.finEquiv q (c.letters r s y x 0) +
        ∑ x ∈ U, L i x * r (x, 0) = -Sum.elim (digits s) (digits y) i := fun i => by
      rw [← hL (Sum.elim (digits s) (digits y)) i, ← sum_add_distrib, ← sum_neg_distrib]
      exact sum_congr rfl fun x _ => by rw [hlet]; ring
    funext ρ
    rcases ρ with (i | x') | d | ρ
    · refine (ZMod.finEquiv q).injective ?_
      rw [h1 (.inl (.inl i)) (mem_map.mpr ⟨.inr i, mem_univ _, rfl⟩), sum_map]
      change digits y i + (∑ x ∈ U, -L (.inr i) x * ZMod.finEquiv q (c.letters r s y x 0) +
        ∑ x ∈ U, L (.inr i) x * r (x, 0)) = ZMod.finEquiv q 0
      rw [hsum, map_zero]
      exact add_neg_cancel _
    · rw [hoff _ (by simp [inputEmb])]; rfl
    · refine (ZMod.finEquiv q).injective ?_
      rw [h1 (.inr (.inl d)) (mem_map.mpr ⟨.inl d, mem_univ _, rfl⟩), sum_map]
      change digits s d + (∑ x ∈ U, -L (.inl d) x * ZMod.finEquiv q (c.letters r s y x 0) +
        ∑ x ∈ U, L (.inl d) x * r (x, 0)) = ZMod.finEquiv q 0
      rw [hsum, map_zero]
      exact add_neg_cancel _
    · rw [hoff _ (by simp [inputEmb])]; rfl
  have h := mulVec_putWord hA (b := b) (b' := b') (by rw [eraseCircuit, wordOp_mulVec_single, hw])
      (fun ρ hρ => ?_)
    (state y φ s 0 0 0)
  · have h2 : putWord (univ.map inputEmb ∪ U.map tileEmb) b (state y φ s 0 0 0) = state y φ s 0 0 0 := by
      refine putWord_self fun ρ hρ => ?_
      rcases mem_union.mp hρ with h' | h'
      · obtain ⟨σ, -, rfl⟩ := mem_map.mp h'
        rcases σ with d | i <;> rfl
      · obtain ⟨x, hx, rfl⟩ := mem_map.mp h'
        exact hφ x hx
    rw [h2] at h
    rw [h]
    congr 1
    funext ρ
    rw [putWord]
    split_ifs with hρ
    · rcases mem_union.mp hρ with h' | h'
      · obtain ⟨σ, -, rfl⟩ := mem_map.mp h'
        rcases σ with d | i <;> rfl
      · obtain ⟨x, hx, rfl⟩ := mem_map.mp h'
        exact (hφ x hx).symm
    · rcases ρ with (i | x') | d | ρ
      · exact absurd (mem_union_left _ (mem_map_of_mem inputEmb (mem_univ (Sum.inr i)))) hρ
      · rfl
      · exact absurd (mem_union_left _ (mem_map_of_mem inputEmb (mem_univ (Sum.inl d)))) hρ
      · rfl
  · rcases ρ with (i | x') | d | ρ
    · exact absurd (mem_union_left _ (mem_map_of_mem inputEmb (mem_univ (Sum.inr i)))) hρ
    · rfl
    · exact absurd (mem_union_left _ (mem_map_of_mem inputEmb (mem_univ (Sum.inl d)))) hρ
    · rfl

/-! ### The factorization of the encoder -/

/-- The isometry that adds spins with the letters of `c'` maps product vectors to product vectors. -/
theorem addWord_mulVec_prodVec {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
    (e : X ↪ W) (c' : Word W q) (φ : X → Fin q → ℂ) :
    addWord e c' *ᵥ prodVec φ = prodVec (Function.extend e φ (bas c')) := by
  funext i
  have h1 : (addWord e c' *ᵥ prodVec φ) i = if AgreeOff (univ.map e) i c' then prodVec φ fun v =>
      i (e v) else 0 := by
    rw [mulVec, dotProduct]
    have h2 : ∀ j, addWord e c' i j * prodVec φ j = if j = fun v => i (e v) then
        (if AgreeOff (univ.map e) i c' then prodVec φ j else 0) else 0 := fun j => by
      rw [addWord, submatrix_apply, id, one_apply, if_congr (fillWord_eq_iff e c' j i) rfl rfl, ite_and]
      by_cases h3 : AgreeOff (univ.map e) i c' <;> by_cases h4 : (fun v => i (e v)) = j
      · simp [h3, h4]
      · simp [h3, h4, Ne.symm h4]
      · simp [h3]
      · simp [h3]
    rw [sum_congr rfl fun j _ => h2 j, sum_ite_eq' univ, if_pos (mem_univ _)]
  have h3 : prodVec (Function.extend e φ (bas c')) i =
      (∏ v, φ v (i (e v))) * ∏ w ∈ (univ.map e)ᶜ, if i w = c' w then 1 else 0 := by
    rw [prodVec_apply, ← prod_mul_prod_compl (univ.map e), prod_map]
    congr 1
    · exact prod_congr rfl fun v _ => by rw [e.injective.extend_apply]
    · refine prod_congr rfl fun w hw => ?_
      rw [Function.extend_apply' _ _ _ fun ⟨v, hv⟩ => mem_compl.mp hw (hv ▸ mem_map_of_mem e (mem_univ v)),
        bas,
        Pi.single_apply]
  rw [h1, h3, prod_ite_zero, prod_const_one]
  by_cases h : AgreeOff (univ.map e) i c'
  · rw [if_pos h, if_pos fun w hw => h w (mem_compl.mp hw), mul_one, prodVec_apply]
  · rw [if_neg h, if_neg fun h' => h fun w hw => h' w (mem_compl.mpr hw), mul_zero]

/-- **The factorization of the encoder.** The gates `P x` may prepare any vectors `F x z u` at the sites,
where `z` is the label of the site and `u` are its letters. At the storage sites they write the first letter.
-/
theorem factors_mul (hq : 2 ≤ q) {L : Matrix (D ⊕ Y) V (ZMod q)}
    (hL : ∀ v : D ⊕ Y → ZMod q, ∀ i, ∑ x ∈ U, L i x * (c.G *ᵥ v) (x, 0) = v i) (p : Word D q)
    (a : V → Fin q × Fin q) {F : V → Fin q × Fin q → Word (Fin (J + 1)) q → Fin q → ℂ}
    {P : V → Op (Unit ⊕ Ctl J) q} (hU : ∀ x ∈ U, ∀ z, F x z = store)
    (hP : ∀ x, Prepares (fun κ => F x (ctlLabel (a x) fun i => κ (.inr i)) fun j => κ (.inl j)) (P x)) :
    eraseCircuit r U L * ((univ : Finset V).toList.map fun x => siteStep c r M t x (P x)).prod *
      seedCircuit p *
        addWord (msgEmb : Y ↪ Reg Y V D J m) 0 = addWord tileEmb 0 * c.cols p r M a t F := by
  refine Matrix.ext_of_mulVec_single fun y => ?_
  let F' : V → Word (Ctl J) q → Fin q → ℂ := fun x κ => F x (ctlLabel (a x) fun i => κ (.inr i)) fun j =>
      κ (.inl j)
  have hF : ∀ s x, siteVec c r M t F' y s x = F x (shortLabel M a (digits y) t x) (c.letters r s y x) :=
      fun s x => by
    rw [← ctlLabel_eq M t x hq a y]
    rfl
  have h1 : addWord (msgEmb : Y ↪ Reg Y V D J m) 0 *ᵥ Pi.single y 1 =
      prodVec (state y (fun _ => Pi.single 0 1) 0 0 0 0) := by
    rw [← prodVec_single, addWord_mulVec_prodVec]
    congr 1
    funext ρ
    by_cases h : ∃ i, (msgEmb : Y ↪ Reg Y V D J m) i = ρ
    · obtain ⟨i, rfl⟩ := h
      rw [msgEmb.injective.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ h]
      rcases ρ with (i | x') | d | j | l | _
      · exact absurd ⟨i, rfl⟩ h
      all_goals rfl
  have h2 : ∀ φ : V → Fin q → ℂ, addWord (tileEmb : V ↪ Reg Y V D J m) 0 *ᵥ prodVec φ =
      prodVec (state 0 φ 0 0 0 0) := fun φ => by
    rw [addWord_mulVec_prodVec]
    congr 1
    funext ρ
    by_cases h : ∃ i, (tileEmb : V ↪ Reg Y V D J m) i = ρ
    · obtain ⟨i, rfl⟩ := h
      rw [tileEmb.injective.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ h]
      rcases ρ with (i | x') | d | j | l | _
      · rfl
      · exact absurd ⟨x', rfl⟩ h
      all_goals rfl
  have h3 : c.cols p r M a t F *ᵥ Pi.single y 1 =
      c.vec p r (fun y x => F x (shortLabel M a (digits y) t x)) y := by
    funext w
    rw [mulVec_single_one]
    rfl
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h1, seedCircuit_mulVec,
      ← mulVec_mulVec, h3, Code.vec]
  simp only [mulVec_smul, mulVec_sum, h2]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  congr 1
  rw [prod_siteStep_mulVec c r M t hq (F := F') hP y s (nodup_toList _) fun _ _ => rfl]
  simp only [mem_toList, mem_univ, if_true]
  rw [eraseCircuit_mulVec c r hL y s fun x hx => by rw [hF, hU x hx]]
  simp only [hF]

end Registers

/-! ### Gates that prepare one-site vectors -/

section Prep
variable {C : Type*} [Fintype C] [DecidableEq C] {q : ℕ} [NeZero q]

/-- The operator `|v⟩⟨0|` on one spin. -/
def colOp (v : Fin q → ℂ) : Op Unit q := of fun i j => if j () = 0 then v (i ()) else 0

/-- The operator `∑ κ, |F κ⟩⟨0| ⊗ |κ⟩⟨κ|` on one spin and its controls. It is linear in `F`. -/
def prepOp (F : Word C q → Fin q → ℂ) : Op (Unit ⊕ C) q := choice fun κ => colOp (F κ)

/-- A choice of one-site operators prepares the images of the blank letter. -/
theorem prepares_choice {A : Word C q → Op Unit q} {F : Word C q → Fin q → ℂ}
    (h : ∀ κ i, A κ i 0 = F κ (i ())) : Prepares F (choice A) := fun κ => by
  funext w
  rw [mulVec_single_one, col_apply, choice, of_apply, prodVec_apply, Fintype.prod_sum_type,
      Fintype.prod_unique]
  have h1 : ∏ c, (bas κ : C → Fin q → ℂ) c (w (.inr c)) = if (fun c => w (.inr c)) = κ then 1 else 0 := by
    simp only [bas, Pi.single_apply, Fintype.prod_ite_zero, prod_const_one]
    exact if_congr funext_iff.symm rfl rfl
  change (if (fun c => w (.inr c)) = κ then _ else _) = F κ (w (.inl default)) *
    ∏ c, (bas κ : C → Fin q → ℂ) c (w (.inr c))
  rw [h1]
  by_cases h2 : (fun c => w (.inr c)) = κ
  · rw [if_pos h2, if_pos h2, mul_one, h2]
    exact h κ _
  · rw [if_neg h2, if_neg h2, mul_zero]

theorem prepares_prepOp (F : Word C q → Fin q → ℂ) : Prepares F (prepOp F) :=
  prepares_choice fun κ i => by rw [colOp, of_apply, Pi.zero_apply, if_pos rfl]

theorem colOp_mulVec (v : Fin q → ℂ) (x : Word Unit q → ℂ) :
    colOp v *ᵥ x = fun i => x 0 * v (i ()) := by
  funext i
  have h1 : ∀ j : Word Unit q, colOp v i j * x j = if j = 0 then x 0 * v (i ()) else 0 := fun j => by
    have h2 : j () = 0 ↔ j = 0 := ⟨fun h => funext fun _ => h, fun h => by rw [h]; rfl⟩
    rw [colOp, of_apply, if_congr h2 rfl rfl]
    split_ifs with h3
    · rw [h3, mul_comm]
    · rw [zero_mul]
  rw [mulVec, dotProduct, sum_congr rfl fun j _ => h1 j, sum_ite_eq' univ, if_pos (mem_univ _)]

theorem norm_colOp_le (v : Fin q → ℂ) : ‖colOp v‖ ≤ vnorm v := by
  refine LocalReplacement.norm_le_of_vnorm (vnorm_nonneg v) fun x => ?_
  have h1 : vnorm (colOp v *ᵥ x) = ‖x 0‖ * vnorm v := by
    have h2 : vnorm (fun i : Word Unit q => v (i ())) = vnorm v := by
      refine (pow_left_inj₀ (vnorm_nonneg _) (vnorm_nonneg _) two_ne_zero).mp ?_
      rw [vnorm_sq, vnorm_sq]
      exact (Equiv.funUnique Unit (Fin q)).sum_comp fun i => ‖v i‖ ^ 2
    rw [colOp_mulVec, ← h2, ← vnorm_smul]
    rfl
  have h3 : ‖x 0‖ ≤ vnorm x := by
    refine le_of_sq_le_sq ?_ (vnorm_nonneg _)
    rw [vnorm_sq]
    exact single_le_sum (f := fun k => ‖x k‖ ^ 2) (fun k _ => sq_nonneg _) (mem_univ 0)
  rw [h1, mul_comm]
  exact mul_le_mul_of_nonneg_left h3 (vnorm_nonneg v)

/-- The norm of a preparation is the largest norm of its vectors. -/
theorem norm_prepOp_le {F : Word C q → Fin q → ℂ} {B : ℝ} (hB : 0 ≤ B) (hF : ∀ κ, vnorm (F κ) ≤ B) :
    ‖prepOp F‖ ≤ B := norm_choice_le hB fun κ => (norm_colOp_le _).trans (hF κ)

theorem prepOp_add (F F' : Word C q → Fin q → ℂ) : prepOp (F + F') = prepOp F + prepOp F' := by
  rw [prepOp, prepOp, prepOp, choice_add]
  congr 1
  funext κ
  ext i j
  simp only [colOp, of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp

theorem prepOp_smul (z : ℂ) (F : Word C q → Fin q → ℂ) : prepOp (z • F) = z • prepOp F := by
  rw [prepOp, prepOp, choice_smul]
  congr 1
  funext κ
  ext i j
  simp only [colOp, of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The preparation as a linear map. -/
def prepLin (C : Type*) [Fintype C] [DecidableEq C] (q : ℕ) [NeZero q] :
    (Word C q → Fin q → ℂ) →ₗ[ℂ] Op (Unit ⊕ C) q where
  toFun := prepOp
  map_add' := prepOp_add
  map_smul' := prepOp_smul

/-- The preparation of a series of vectors is the series of the preparations. -/
theorem hasSum_prepOp {ι : Type*} {F : ι → Word C q → Fin q → ℂ} {F' : Word C q → Fin q → ℂ}
    (h : ∀ κ, HasSum (fun n => F n κ) (F' κ)) : HasSum (fun n => prepOp (F n)) (prepOp F') := by
  have h1 : HasSum F F' := Pi.hasSum.mpr h
  exact h1.mapL (LinearMap.toContinuousLinearMap (prepLin C q))

/-- Unit vectors are prepared by a unitary. -/
theorem exists_prep_unitary {F : Word C q → Fin q → ℂ} (hF : ∀ κ, vnorm (F κ) = 1) :
    ∃ P ∈ unitary (Op (Unit ⊕ C) q), Prepares F P := by
  choose M hM hMF using fun κ => Blocks.exists_unitary_col (0 : Fin q) (v := F κ)
    (by rw [← vnorm_sq, hF κ, one_pow])
  let e : Word Unit q ≃ Fin q := Equiv.funUnique Unit (Fin q)
  refine ⟨choice fun κ => (M κ).submatrix e e, ?_, prepares_choice fun κ i => hMF κ _⟩
  rw [Unitary.mem_iff, star_eq_conjTranspose, choice_conjTranspose, choice_mul, choice_mul]
  have h1 := fun κ => Unitary.mem_iff.mp (hM κ)
  simp only [star_eq_conjTranspose] at h1
  constructor <;>
  · rw [← choice_one]
    congr 1
    funext κ
    rw [conjTranspose_submatrix, submatrix_mul_equiv]
    simp [h1 κ]

end Prep

/-! ### The results -/

theorem extendOp_list_prod {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] {q : ℕ}
    (e : X ↪ W) (l : List (Op X q)) : extendOp e l.prod = (l.map (extendOp e)).prod := map_list_prod _ _

section Results
variable {Y V D : Type*} [Fintype Y] [Fintype V] [Fintype D] [DecidableEq Y] [DecidableEq V] [DecidableEq D]
  {J m q : ℕ} [NeZero q] {U : Finset V} {good : Finset V → Prop}

/-- The depth of the computation of the letters and of the label of one site. Here `a` is the number of
digits of the seed and of the message. -/
def siteDepth (J m a : ℕ) : ℕ := 2 * m ^ 2 + 1 + (J + 1 + (m + 2)) * (a + 1)

/-- The number of work spins of the encoder, for `d` seed digits. -/
def encWork (J m d : ℕ) : ℕ := d + (J + 1 + (m + 2 + 1))

/-- The depth of the encoder for `v` sites. -/
def encDepth (q J m v a : ℕ) : ℕ := a * (v + 1) + v * (2 * siteDepth J m a + synthDepth q (J + 5)) + 1

/-- **The factorization of the encoder.** The circuits `A`, `B` and `K x` do not depend on the one-site
vectors `F`, and the operators `P x` act on the site `x` and on `J + 4` controls among the work spins. -/
theorem exists_encoder_factors (hq : 2 ≤ q) (c : Code q V D Y J U good) (p : Word D q)
    (r : V × Fin (J + 1) → ZMod q) (M : V → Matrix (Fin (m + 2)) Y (ZMod q)) (a : V → Fin q × Fin q)
    (t : V → Fin (m + 2) → ZMod q) {n : ℕ} (hn : encWork J m (Fintype.card D) ≤ n) :
    ∃ (e : Ctl J ↪ Fin n) (A B : Op ((Y ⊕ V) ⊕ Fin n) q) (K : V → Op ((Y ⊕ V) ⊕ Fin n) q),
      FreeDepth 1 A ∧ FreeDepth ((Fintype.card D + Fintype.card Y) * (#U + 1)) B ∧
      (∀ x, FreeDepth (siteDepth J m (Fintype.card D + Fintype.card Y)) (K x)) ∧
      ∀ (F : V → Fin q × Fin q → Word (Fin (J + 1)) q → Fin q → ℂ) (P : V → Op (Unit ⊕ Ctl J) q),
        (∀ x ∈ U, ∀ z, F x z = store) →
        (∀ x, Prepares (fun κ => F x (ctlLabel (a x) fun i => κ (.inr i)) fun j => κ (.inl j)) (P x)) →
        B * ((univ : Finset V).toList.map fun x => (K x)ᴴ * extendOp (gateEmb e x) (P x) * K x).prod * A *
            addWord (Function.Embedding.inl.trans Function.Embedding.inl : Y ↪ (Y ⊕ V) ⊕ Fin n) 0 =
          addWord (Function.Embedding.inr.trans Function.Embedding.inl : V ↪ (Y ⊕ V) ⊕ Fin n) 0 *
            c.cols p r M a t F := by
  obtain ⟨f⟩ : Nonempty (Work D J m ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by
    simpa [encWork, Work] using hn)
  let g : Reg Y V D J m ↪ (Y ⊕ V) ⊕ Fin n := (Function.Embedding.refl (Y ⊕ V)).sumMap f
  obtain ⟨L, hL⟩ := exists_left_inverse c
  refine ⟨ctlWork.trans f, extendOp g (seedCircuit p), extendOp g (eraseCircuit r U L),
    fun x => extendOp g (siteCircuit c r M t x), (freeDepth_seedCircuit p).along g,
    (freeDepthOn_eraseCircuit r L).along g, fun x => (freeDepthOn_siteCircuit c r M t x hq).along g,
    fun F P hU hP => ?_⟩
  have h := factors_mul c r M t hq hL p a hU hP
  have h1 : ∀ x, (extendOp g (siteCircuit c r M t x))ᴴ * extendOp (gateEmb (ctlWork.trans f) x) (P x) *
      extendOp g (siteCircuit c r M t x) = extendOp g (siteStep c r M t x (P x)) := fun x => by
    have h2 : (gateEmb (ctlWork.trans f) x : Unit ⊕ Ctl J ↪ (Y ⊕ V) ⊕ Fin n) =
      (gateEmb ctlWork x).trans g := by
      ext v
      rcases v with v | v <;> rfl
    rw [h2, extendOp_trans, siteStep, map_mul, map_mul, extendOp_star]
  have h3 : ((univ : Finset V).toList.map fun x => (extendOp g (siteCircuit c r M t x))ᴴ *
      extendOp (gateEmb (ctlWork.trans f) x) (P x) * extendOp g (siteCircuit c r M t x)).prod =
      extendOp g ((univ : Finset V).toList.map fun x => siteStep c r M t x (P x)).prod := by
    rw [extendOp_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun x _ => h1 x)
  have h4 : (Function.Embedding.inl.trans Function.Embedding.inl : Y ↪ (Y ⊕ V) ⊕ Fin n) = msgEmb.trans g := by
    ext v; rfl
  have h5 : (Function.Embedding.inr.trans Function.Embedding.inl : V ↪ (Y ⊕ V) ⊕ Fin n) =
      tileEmb.trans g := by
    ext v; rfl
  rw [h3, ← map_mul, ← map_mul, h4, h5, Blocks.addWord_zero_trans, Blocks.addWord_zero_trans,
      ← Matrix.mul_assoc,
    extendOp_mul_addWord, Matrix.mul_assoc, h, Matrix.mul_assoc]

/-- **Exact encoders.** A circuit maps the message `y` on its register to the vector of `y` on the tile. The
message register is blank at the end, and the work spins are returned blank. -/
theorem exists_encoder (hq : 2 ≤ q) (c : Code q V D Y J U good) (p : Word D q)
    (r : V × Fin (J + 1) → ZMod q) (M : V → Matrix (Fin (m + 2)) Y (ZMod q)) (a : V → Fin q × Fin q)
    (t : V → Fin (m + 2) → ZMod q) {n : ℕ} (hn : encWork J m (Fintype.card D) ≤ n)
    {F : V → Fin q × Fin q → Word (Fin (J + 1)) q → Fin q → ℂ} (hU : ∀ x ∈ U, ∀ z, F x z = store)
    (hF : ∀ x z u, vnorm (F x z u) = 1) :
    ∃ E : Op ((Y ⊕ V) ⊕ Fin n) q,
      FreeDepth (encDepth q J m (Fintype.card V) (Fintype.card D + Fintype.card Y)) E ∧
      E * addWord (Function.Embedding.inl.trans Function.Embedding.inl : Y ↪ (Y ⊕ V) ⊕ Fin n) 0 =
        addWord (Function.Embedding.inr.trans Function.Embedding.inl : V ↪ (Y ⊕ V) ⊕ Fin n) 0 *
          c.cols p r M a t F := by
  obtain ⟨e, A, B, K, hA, hB, hK, h⟩ := exists_encoder_factors hq c p r M a t hn
  choose P hPu hP using fun x => exists_prep_unitary (C := Ctl J)
    (F := fun κ => F x (ctlLabel (a x) fun i => κ (.inr i)) fun j => κ (.inl j)) fun κ => hF x _ _
  refine ⟨_, ?_, h F P hU hP⟩
  have hPd : ∀ x, FreeDepth (synthDepth q (J + 5)) (extendOp (gateEmb e x : Unit ⊕ Ctl J ↪ (Y ⊕ V) ⊕ Fin n)
      (P x)) :=
    fun x => by
    have h1 := (freeDepthOn_of_unitary (hPu x) (SupportedOn.univ _)).along
      (gateEmb e x : Unit ⊕ Ctl J ↪ (Y ⊕ V) ⊕ Fin n)
    refine h1.mono_depth (synthDepth_mono (le_of_eq ?_))
    simp only [card_univ, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    ring
  have hS : FreeDepth (Fintype.card V * (2 * siteDepth J m (Fintype.card D + Fintype.card Y) +
      synthDepth q (J + 5)))
      ((univ : Finset V).toList.map fun x => (K x)ᴴ * extendOp (gateEmb e x) (P x) * K x).prod := by
    have h1 := FreeDepthOn.list_prod (Λ := univ) (d := 2 * siteDepth J m (Fintype.card D + Fintype.card Y) +
      synthDepth q (J + 5))
      (l := (univ : Finset V).toList.map fun x => (K x)ᴴ * extendOp (gateEmb e x) (P x) * K x) fun W hW => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp hW
        exact (((hK x).conjTranspose.mul (hPd x)).mul (hK x)).mono_depth (by omega)
    rwa [List.length_map, length_toList, card_univ] at h1
  refine ((hB.mul hS).mul hA).mono_depth ?_
  rw [encDepth]
  have := Nat.mul_le_mul_left (Fintype.card D + Fintype.card Y) (Nat.add_le_add_right (card_le_univ U) 1)
  omega

/-- The depth is a polynomial in the sizes, for fixed `q` and `J`. -/
theorem encDepth_le (q J m v a : ℕ) :
    encDepth q J m v a ≤ (2 * (J + 6) + synthDepth q (J + 5) + 2) * ((v + 1) * (a + 1) * (m + 1) ^ 2) := by
  set P := (v + 1) * (a + 1) * (m + 1) ^ 2 with hP
  have hm : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have h1 : a * (v + 1) ≤ P := by
    calc a * (v + 1) ≤ (v + 1) * (a + 1) * 1 := by nlinarith
      _ ≤ P := Nat.mul_le_mul_left _ hm
  have h2 : siteDepth J m a ≤ (J + 6) * ((a + 1) * (m + 1) ^ 2) := by
    rw [siteDepth]
    have h3 : (J + 1 + (m + 2)) * (a + 1) ≤ (J + 3) * ((a + 1) * (m + 1) ^ 2) := by
      have h4 : J + 1 + (m + 2) ≤ (J + 3) * (m + 1) ^ 2 := by nlinarith
      calc (J + 1 + (m + 2)) * (a + 1) ≤ (J + 3) * (m + 1) ^ 2 * (a + 1) := Nat.mul_le_mul_right _ h4
        _ = (J + 3) * ((a + 1) * (m + 1) ^ 2) := by ring
    have h5 : 2 * m ^ 2 + 1 ≤ 3 * ((a + 1) * (m + 1) ^ 2) := by
      calc 2 * m ^ 2 + 1 ≤ 3 * (1 * (m + 1) ^ 2) := by nlinarith
        _ ≤ 3 * ((a + 1) * (m + 1) ^ 2) := by gcongr; omega
    calc _ ≤ 3 * ((a + 1) * (m + 1) ^ 2) + (J + 3) * ((a + 1) * (m + 1) ^ 2) := Nat.add_le_add h5 h3
      _ = (J + 6) * ((a + 1) * (m + 1) ^ 2) := by ring
  have h6 : v * (2 * siteDepth J m a) ≤ 2 * (J + 6) * P := by
    calc v * (2 * siteDepth J m a) ≤ (v + 1) * (2 * ((J + 6) * ((a + 1) * (m + 1) ^ 2))) := by gcongr; omega
      _ = 2 * (J + 6) * P := by rw [hP]; ring
  have h7 : v * synthDepth q (J + 5) ≤ synthDepth q (J + 5) * P := by
    rw [mul_comm]
    refine Nat.mul_le_mul_left _ ?_
    calc v ≤ (v + 1) * 1 * 1 := by omega
      _ ≤ P := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hm
  have h8 : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr (by rw [hP]; positivity)
  calc encDepth q J m v a = a * (v + 1) + (v * (2 * siteDepth J m a) + v * synthDepth q (J + 5)) + 1 := by
        rw [encDepth]; ring
    _ ≤ P + (2 * (J + 6) * P + synthDepth q (J + 5) * P) + P := by gcongr
    _ = _ := by ring

end Results

end CodeCircuits
end GibbsDepth
