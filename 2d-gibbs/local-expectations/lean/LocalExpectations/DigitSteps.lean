import LocalExpectations.LabelLaw

/-!
# Steps that write digits

The registers of a measurement are the spins `A` of the system and `k` digits for every step `p : S`. A record
`y : S → Fin k → Fin q` contains the digits of all steps. This file contains the algebra of steps that write
their own digits and can read the digits of other steps.

* `writeOp p T`: a step at `p` is given by a family of operators `T y` on `A`. If the record is `y` after the
  step, the step has acted as `T y`. The digits of `p` have to be zero before the step.
* `familyStep`: such a family is a step in the sense of `FlagStep`, if the sum of `T† T` over the new digits
  is the identity on the blank words, and if every term is at least `κ`.
* `prod_writeOp_apply`: the branches of a product of steps. The matrix of the product that belongs to the
  record `y` is the product of the operators `T p y`. So the operator algebra on the digits disappears, and
  only products of operators on `A` for one fixed record are left.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

namespace LocalMeasurement

/-! ### Words with digits -/

section Digits
variable {A S : Type*} {q k : ℕ}

/-- The record of a word: one word of `k` digits for every step. -/
def record (i : Word (A ⊕ (S × Fin k)) q) : S → Fin k → Fin q := fun p a => i (Sum.inr (p, a))

/-- The word with given letters on the registers and a given record. -/
def join (u : Word A q) (y : S → Fin k → Fin q) : Word (A ⊕ (S × Fin k)) q := Sum.elim u fun f => y f.1 f.2

@[simp] theorem record_join (u : Word A q) (y : S → Fin k → Fin q) : record (join u y) = y := rfl

@[simp] theorem join_comp_inl (u : Word A q) (y : S → Fin k → Fin q) : join u y ∘ Sum.inl = u := rfl

theorem join_eta (i : Word (A ⊕ (S × Fin k)) q) : join (i ∘ Sum.inl) (record i) = i := by
  funext x
  rcases x with x | ⟨p, a⟩ <;> rfl

theorem join_injective {u u' : Word A q} {y y' : S → Fin k → Fin q} :
    join u y = join u' y' ↔ u = u' ∧ y = y' := by
  constructor
  · intro h
    exact ⟨by rw [← join_comp_inl u y, h, join_comp_inl], by rw [← record_join u y, h, record_join]⟩
  · rintro ⟨rfl, rfl⟩
    rfl

variable [Fintype A] [Fintype S] [DecidableEq A] [DecidableEq S]

/-- A sum over all words is a sum over the letters on the registers and over the records. -/
theorem sum_join {M : Type*} [AddCommMonoid M] (f : Word (A ⊕ (S × Fin k)) q → M) :
    ∑ i, f i = ∑ u, ∑ y, f (join u y) := by
  let e : Word A q × (S → Fin k → Fin q) ≃ Word (A ⊕ (S × Fin k)) q :=
    ⟨fun x => join x.1 x.2, fun i => (i ∘ Sum.inl, record i), fun _ => rfl, join_eta⟩
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

omit [Fintype A] [Fintype S] [DecidableEq A] [DecidableEq S] in
theorem ext_join {X X' : Op (A ⊕ (S × Fin k)) q}
    (h : ∀ u y u' y', X (join u y) (join u' y') = X' (join u y) (join u' y')) : X = X' := by
  ext i j
  rw [← join_eta i, ← join_eta j]
  exact h _ _ _ _

/-- **A step that writes the digits of `p`.** If the record is `y` after the step, the operator on the
registers is `T y`. The digits of `p` have to be zero before the step. -/
def writeOp [NeZero q] (p : S) (T : (S → Fin k → Fin q) → Op A q) : Op (A ⊕ (S × Fin k)) q := of fun i j =>
  if record j = Function.update (record i) p 0 then T (record i) (i ∘ Sum.inl) (j ∘ Sum.inl) else 0

variable [NeZero q] {p : S} {T T' : (S → Fin k → Fin q) → Op A q}

omit [Fintype A] [DecidableEq A] in
theorem writeOp_join (u u' : Word A q) (y y' : S → Fin k → Fin q) : writeOp p T (join u y) (join u' y') =
    if y' = Function.update y p 0 then T y u u' else 0 := rfl

/-- The product with a step. -/
theorem writeOp_mul_apply {m : Type*} (X : Matrix (Word (A ⊕ (S × Fin k)) q) m ℂ) (u : Word A q)
    (y : S → Fin k → Fin q) (j : m) :
    (writeOp p T * X) (join u y) j = ∑ v, T y u v * X (join v (Function.update y p 0)) j := by
  rw [mul_apply, sum_join]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_eq_single (Function.update y p 0)]
  · rw [writeOp_join, if_pos rfl]
  · intro z _ hz
    rw [writeOp_join, if_neg hz, zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- The Gram matrix of two steps that write the same digits. It is diagonal in the record, and it is a sum
over the new digits. -/
theorem writeOp_gram (u u' : Word A q) (y y' : S → Fin k → Fin q) :
    ((writeOp p T)ᴴ * writeOp p T') (join u y) (join u' y') =
      if y = y' ∧ y p = 0 then
        ∑ a, ((T (Function.update y p a))ᴴ * T' (Function.update y p a)) u u' else 0 := by
  have h₁ : ((writeOp p T)ᴴ * writeOp p T') (join u y) (join u' y') =
      ∑ z, if y = Function.update z p 0 ∧ y' = Function.update z p 0 then ((T z)ᴴ * T' z) u u' else 0 := by
    rw [mul_apply, sum_join, sum_comm]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : y = Function.update z p 0 ∧ y' = Function.update z p 0
    · rw [if_pos h, mul_apply]
      refine sum_congr rfl fun v _ => ?_
      rw [conjTranspose_apply, conjTranspose_apply, writeOp_join, writeOp_join, if_pos h.1, if_pos h.2]
    · rw [if_neg h]
      refine sum_eq_zero fun v _ => ?_
      rw [conjTranspose_apply, writeOp_join, writeOp_join]
      by_cases h₂ : y = Function.update z p 0
      · rw [if_neg fun h₃ => h ⟨h₂, h₃⟩, mul_zero]
      · rw [if_neg h₂, star_zero, zero_mul]
  rw [h₁]
  split_ifs with h
  · obtain ⟨rfl, hy⟩ := h
    refine (Fintype.sum_of_injective (fun a => Function.update y p a) (Function.update_injective y p) _ _
      (fun z hz => if_neg fun h => hz ⟨z p, ?_⟩) fun a => ?_).symm
    · dsimp only
      rw [h.1, Function.update_idem, Function.update_eq_self]
    · dsimp only
      rw [if_pos]
      rw [Function.update_idem, ← hy, Function.update_eq_self]
      exact ⟨rfl, rfl⟩
  · refine sum_eq_zero fun z _ => if_neg fun h₂ => h ⟨h₂.1.trans h₂.2.symm, ?_⟩
    rw [h₂.1, Function.update_self]

/-- The registers and the digits on which a step acts. -/
def stepSupport (k : ℕ) (Q : Finset A) (R : Finset S) : Finset (A ⊕ (S × Fin k)) :=
  Q.map Function.Embedding.inl ∪ (R ×ˢ univ).map Function.Embedding.inr

omit [Fintype A] [Fintype S] in
@[simp] theorem inl_mem_stepSupport {Q : Finset A} {R : Finset S} {a : A} :
    Sum.inl a ∈ stepSupport k Q R ↔ a ∈ Q := by simp [stepSupport]

omit [Fintype A] [Fintype S] in
@[simp] theorem inr_mem_stepSupport {Q : Finset A} {R : Finset S} {f : S × Fin k} :
    Sum.inr f ∈ stepSupport k Q R ↔ f.1 ∈ R := by
  obtain ⟨p, a⟩ := f
  simp [stepSupport]

omit [Fintype A] in
/-- A step acts on the registers of its operators, on its own digits and on the digits that it reads. -/
theorem supportedOn_writeOp {Q : Finset A} {R : Finset S} (hp : p ∈ R) (hT : ∀ y, SupportedOn Q (T y))
    (hR : ∀ y y', (∀ s ∈ R, y s = y' s) → T y = T y') : SupportedOn (stepSupport k Q R) (writeOp p T) where
  zero i j h := by
    by_contra h₀
    rw [writeOp, of_apply] at h₀
    split_ifs at h₀ with h₁
    · refine h fun x hx => ?_
      rcases x with a | ⟨s, a⟩
      · by_contra h₂
        exact h₀ ((hT _).zero _ _ fun h₃ => h₂ (h₃ a fun ha => hx (inl_mem_stepSupport.mpr ha)))
      · have hs : s ≠ p := fun e => hx (inr_mem_stepSupport.mpr (by rw [e]; exact hp))
        have h₂ := congrFun (congrFun h₁ s) a
        rw [Function.update_of_ne hs] at h₂
        exact h₂.symm
    · exact h₀ rfl
  same i j i' j' h h' hi hj := by
    have hrec : ∀ {i j i' j' : Word (A ⊕ (S × Fin k)) q}, AgreeOff (stepSupport k Q R) i' j' →
        AgreeOn (stepSupport k Q R) i i' → AgreeOn (stepSupport k Q R) j j' →
        record j = Function.update (record i) p 0 → record j' = Function.update (record i') p 0 := by
      intro i j i' j' h' hi hj h₁
      funext s a
      have h₂ := congrFun (congrFun h₁ s) a
      by_cases hs : s ∈ R
      · have e₁ : i (Sum.inr (s, a)) = i' (Sum.inr (s, a)) := hi _ (inr_mem_stepSupport.mpr hs)
        have e₂ : j (Sum.inr (s, a)) = j' (Sum.inr (s, a)) := hj _ (inr_mem_stepSupport.mpr hs)
        change j' (Sum.inr (s, a)) = _
        rw [← e₂]
        refine h₂.trans ?_
        by_cases hsp : s = p
        · subst hsp
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hsp, Function.update_of_ne hsp]
          exact e₁
      · have hsp : s ≠ p := fun e => hs (e ▸ hp)
        rw [Function.update_of_ne hsp]
        exact (h' _ fun h₃ => hs (inr_mem_stepSupport.mp h₃)).symm
    rw [writeOp, of_apply, of_apply]
    by_cases h₁ : record j = Function.update (record i) p 0
    · rw [if_pos h₁, if_pos (hrec h' hi hj h₁)]
      rw [hR (record i) (record i') fun s hs => funext fun a => hi _ (inr_mem_stepSupport.mpr hs)]
      exact (hT _).same _ _ _ _ (fun a ha => h _ fun h₂ => ha (inl_mem_stepSupport.mp h₂))
        (fun a ha => h' _ fun h₂ => ha (inl_mem_stepSupport.mp h₂))
        (fun a ha => hi _ (inl_mem_stepSupport.mpr ha)) fun a ha => hj _ (inl_mem_stepSupport.mpr ha)
    · rw [if_neg h₁, if_neg fun h₂ => h₁ (hrec h hi.symm hj.symm h₂)]

end Digits

/-! ### Steps from families of operators -/

theorem exists_factor {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (h : A.PosSemidef) :
    ∃ C : Matrix n n ℂ, A = Cᴴ * C := by
  refine ⟨CkgGap.hermFn h.1 Real.sqrt, ?_⟩
  rw [(CkgGap.hermFn_isHermitian _ _).eq, CkgGap.hermFn_mul]
  conv_lhs => rw [← CkgGap.hermFn_eq_spectral h.1]
  exact (hermFn_congr_eig h.1 fun i => Real.mul_self_sqrt (h.eigenvalues_nonneg i)).symm

section Steps
variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] {q k : ℕ} [NeZero q]

/-- An operator on the registers that depends on the record, which does not change. -/
def blockOp (D : (S → Fin k → Fin q) → Op A q) : Op (A ⊕ (S × Fin k)) q := of fun i j =>
  if record i = record j then D (record i) (i ∘ Sum.inl) (j ∘ Sum.inl) else 0

omit [Fintype A] [DecidableEq A] [DecidableEq S] [NeZero q] in
theorem blockOp_join (D : (S → Fin k → Fin q) → Op A q) (u u' : Word A q) (y y' : S → Fin k → Fin q) :
    blockOp D (join u y) (join u' y') = if y = y' then D y u u' else 0 := rfl

omit [NeZero q] in
theorem posSemidef_blockOp {D : (S → Fin k → Fin q) → Op A q} (h : ∀ y, (D y).PosSemidef) :
    (blockOp D).PosSemidef := by
  choose C hC using fun y => exists_factor (h y)
  have e : blockOp D = (blockOp C)ᴴ * blockOp C := by
    refine ext_join fun u y u' y' => ?_
    rw [blockOp_join, mul_apply, sum_join]
    by_cases hy : y = y'
    · subst hy
      rw [if_pos rfl, hC, mul_apply]
      refine sum_congr rfl fun v _ => ?_
      rw [sum_eq_single y]
      · rw [conjTranspose_apply, conjTranspose_apply, blockOp_join, blockOp_join, if_pos rfl, if_pos rfl]
      · intro z _ hz
        rw [conjTranspose_apply, blockOp_join, if_neg hz, star_zero, zero_mul]
      · exact fun h => absurd (mem_univ _) h
    · rw [if_neg hy]
      refine (sum_eq_zero fun v _ => sum_eq_zero fun z _ => ?_).symm
      rw [conjTranspose_apply, blockOp_join, blockOp_join]
      by_cases hz : z = y
      · rw [if_neg fun h' : z = y' => hy (hz ▸ h'), mul_zero]
      · rw [if_neg hz, star_zero, zero_mul]
  rw [e]
  exact posSemidef_conjTranspose_mul_self _

/-- All digits. -/
def allDigits (A S : Type*) [Fintype S] [DecidableEq A] [DecidableEq S] (k : ℕ) : Finset (A ⊕ (S × Fin k)) :=
  univ.map Function.Embedding.inr

variable {p : S} {T T' : (S → Fin k → Fin q) → Op A q}

omit [Fintype S] [Fintype A] [NeZero q] in
theorem agreeOn_stepSupport {Q : Finset A} {R : Finset S} {i j : Word (A ⊕ (S × Fin k)) q} :
    AgreeOn (stepSupport k Q R) i j ↔
      AgreeOn Q (i ∘ Sum.inl) (j ∘ Sum.inl) ∧ ∀ s ∈ R, record i s = record j s := by
  constructor
  · exact fun h => ⟨fun a ha => h _ (inl_mem_stepSupport.mpr ha),
      fun s hs => funext fun a => h _ (inr_mem_stepSupport.mpr hs)⟩
  · rintro ⟨h₁, h₂⟩ (a | ⟨s, a⟩) hx
    · exact h₁ a (inl_mem_stepSupport.mp hx)
    · exact congrFun (h₂ s (inr_mem_stepSupport.mp hx)) a

theorem blankProj_join (Bl : Finset A) (u u' : Word A q) (y y' : S → Fin k → Fin q) :
    (blankProj (stepSupport k Bl {p}) : Op (A ⊕ (S × Fin k)) q) (join u y) (join u' y') =
      if y = y' ∧ y p = 0 then (blankProj Bl : Op A q) u u' else 0 := by
  rw [blankProj, letterProj, diagonal_apply, blankProj, letterProj, diagonal_apply]
  simp only [join_injective, agreeOn_stepSupport, join_comp_inl, record_join, mem_singleton, forall_eq]
  by_cases hy : y = y' <;> by_cases hu : u = u' <;> by_cases h0 : y p = 0 <;>
    by_cases hB : AgreeOn Bl u 0 <;>
    simp [hy, hu, h0, show (0 : Word (A ⊕ (S × Fin k)) q) ∘ Sum.inl = 0 from rfl,
      show record (0 : Word (A ⊕ (S × Fin k)) q) = 0 from rfl] <;> simp_all

/-- The blank digits are tested by the step itself. -/
theorem writeOp_mul_blankProj (Bl : Finset A) :
    writeOp p T * blankProj (stepSupport k Bl {p}) = writeOp p fun y => T y * blankProj Bl := by
  refine ext_join fun u y u' y' => ?_
  rw [writeOp_mul_apply, writeOp_join]
  simp only [blankProj_join, Function.update_self]
  by_cases h : y' = Function.update y p 0
  · subst h
    simp [mul_apply]
  · rw [if_neg h]
    refine sum_eq_zero fun v _ => ?_
    rw [if_neg fun h₂ => h h₂.1.symm, mul_zero]

/-- A test of the new digits. -/
theorem letterProj_mul_writeOp (a : Word (A ⊕ (S × Fin k)) q) :
    letterProj (stepSupport k ∅ {p}) a * writeOp p T =
      writeOp p fun y => if y p = record a p then T y else 0 := by
  refine ext_join fun u y u' y' => ?_
  rw [letterProj, diagonal_mul, writeOp_join, writeOp_join]
  have h : AgreeOn (stepSupport k (∅ : Finset A) {p}) (join u y) a ↔ y p = record a p := by
    rw [agreeOn_stepSupport]
    simp [AgreeOn]
  simp only [h]
  by_cases h₁ : y p = record a p <;> by_cases h₂ : y' = Function.update y p 0 <;> simp [h₁, h₂]

/-- **A step from a family of operators.** The operators `T y` act on `Q` and depend only on the digits of the
steps in `R`. Their sum over the digits of `p` is an isometry on the words that are blank on `Bl`, and every
outcome has the weight at least `κ`. -/
def familyStep (p : S) (T : (S → Fin k → Fin q) → Op A q) (Q Bl : Finset A) (R : Finset S) {κ : ℝ}
    (hBl : Bl ⊆ Q) (hp : p ∈ R) (hT : ∀ y, SupportedOn Q (T y))
    (hR : ∀ y y', (∀ s ∈ R, y s = y' s) → T y = T y')
    (hiso : ∀ y, ∑ a, (T (Function.update y p a) * blankProj Bl)ᴴ *
      (T (Function.update y p a) * blankProj Bl) = blankProj Bl)
    (hlow : ∀ y, (κ : ℂ) • blankProj Bl ≤ (T y * blankProj Bl)ᴴ * (T y * blankProj Bl)) :
    FlagStep (A ⊕ (S × Fin k)) q (allDigits A S k) κ where
  region := stepSupport k Q R
  blank := stepSupport k Bl {p}
  X := writeOp p T
  blank_subset := by
    rintro (a | f) h
    · exact inl_mem_stepSupport.mpr (hBl (inl_mem_stepSupport.mp h))
    · exact inr_mem_stepSupport.mpr (by rw [mem_singleton.mp (inr_mem_stepSupport.mp h)]; exact hp)
  supp := supportedOn_writeOp hp hT hR
  iso := by
    rw [writeOp_mul_blankProj]
    refine ext_join fun u y u' y' => ?_
    rw [writeOp_gram, blankProj_join]
    refine if_congr Iff.rfl ?_ rfl
    have h := congrFun (congrFun (hiso y) u) u'
    rw [Matrix.sum_apply] at h
    exact h
  digits := stepSupport k ∅ {p}
  digits_subset := by
    rintro (a | f) h
    · exact absurd (inl_mem_stepSupport.mp h) (notMem_empty a)
    · exact inr_mem_stepSupport.mpr (inr_mem_stepSupport.mp h)
  digits_flags := by
    rintro (a | f) h
    · exact absurd (inl_mem_stepSupport.mp h) (notMem_empty a)
    · exact mem_map_of_mem _ (mem_univ f)
  reads := by
    rintro f hf hfp a
    obtain ⟨⟨s, b⟩, -, rfl⟩ := mem_map.mp hf
    have hs : s ≠ p := fun e => hfp (inr_mem_stepSupport.mpr (mem_singleton.mpr e))
    refine ext_join fun u y u' y' => ?_
    rw [letterProj, mul_diagonal, diagonal_mul, writeOp_join]
    by_cases h : y' = Function.update y p 0
    · have h₂ : AgreeOn {Function.Embedding.inr (s, b)} (join u' y') a ↔
          AgreeOn {Function.Embedding.inr (s, b)} (join u y) a := by
        have h₃ : y' s b = y s b := by rw [h, Function.update_of_ne hs]
        simp only [AgreeOn, mem_singleton, forall_eq]
        change y' s b = _ ↔ y s b = _
        rw [h₃]
      simp only [h₂]
      ring
    · rw [if_neg h, zero_mul, mul_zero]
  lower := fun a => by
    rw [writeOp_mul_blankProj, letterProj_mul_writeOp]
    set c := record a p with hc
    have e : (writeOp p fun y => if y p = c then T y * blankProj Bl else 0)ᴴ *
        (writeOp p fun y => if y p = c then T y * blankProj Bl else 0) -
          (κ : ℂ) • blankProj (stepSupport k Bl {p}) = blockOp fun y => if y p = 0 then
        (T (Function.update y p c) * blankProj Bl)ᴴ * (T (Function.update y p c) * blankProj Bl) -
          (κ : ℂ) • blankProj Bl else 0 := by
      refine ext_join fun u y u' y' => ?_
      rw [Matrix.sub_apply, writeOp_gram, Matrix.smul_apply, blankProj_join, blockOp_join]
      by_cases hy : y = y'
      · by_cases h0 : y p = 0
        · rw [if_pos ⟨hy, h0⟩, if_pos ⟨hy, h0⟩, if_pos hy, if_pos h0, Matrix.sub_apply, Matrix.smul_apply]
          congr 1
          rw [sum_eq_single c]
          · rw [Function.update_self, if_pos rfl]
          · intro b _ hb
            rw [Function.update_self, if_neg hb, Matrix.mul_zero, Matrix.zero_apply]
          · exact fun h => absurd (mem_univ _) h
        · rw [if_neg fun h => h0 h.2, if_neg fun h => h0 h.2, if_pos hy, if_neg h0, smul_zero, sub_zero,
            Matrix.zero_apply]
      · rw [if_neg fun h => hy h.1, if_neg fun h => hy h.1, if_neg hy, smul_zero, sub_zero]
    rw [Matrix.le_iff, e]
    refine posSemidef_blockOp fun y => ?_
    split_ifs
    · exact Matrix.le_iff.mp (hlow _)
    · exact PosSemidef.zero

/-- **The branches of a product of steps.** The last step stands on the left. If no step depends on the digits
of a later step, then the part with the record `y` is the product of the operators for this record. It
vanishes unless the digits of all other steps are zero. -/
theorem prod_writeOp_apply (T : S → (S → Fin k → Fin q) → Op A q) : ∀ {l : List S},
    l.Pairwise (fun p p' => ∀ y a, T p' (Function.update y p a) = T p' y) →
    ∀ (u : Word A q) (y) (u' : Word A q), (l.map fun p => writeOp p (T p)).prod (join u y) (join u' 0) =
      if ∀ s ∉ l, y s = 0 then (l.map fun p => T p y).prod u u' else 0
  | [], _, u, y, u' => by
    simp only [List.map_nil, List.prod_nil, List.not_mem_nil, not_false_eq_true, true_imp_iff]
    rw [one_apply, one_apply]
    simp only [join_injective]
    by_cases hy : y = 0
    · subst hy; simp
    · rw [if_neg fun h => hy h.2, if_neg fun h : ∀ s, y s = 0 => hy (funext h)]
  | p :: l, h, u, y, u' => by
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp h
    rw [List.map_cons, List.prod_cons, writeOp_mul_apply]
    simp only [prod_writeOp_apply T h₂]
    have e₁ : (∀ s ∉ l, Function.update y p 0 s = 0) ↔ ∀ s ∉ p :: l, y s = 0 := by
      constructor
      · intro h s hs
        rw [List.mem_cons, not_or] at hs
        have := h s hs.2
        rwa [Function.update_of_ne hs.1] at this
      · intro h s hs
        by_cases hsp : s = p
        · subst hsp; rw [Function.update_self]
        · rw [Function.update_of_ne hsp]
          exact h s (by rw [List.mem_cons, not_or]; exact ⟨hsp, hs⟩)
    have e₂ : (l.map fun p' => T p' (Function.update y p 0)) = l.map fun p' => T p' y :=
      List.map_congr_left fun p' hp' => h₁ p' hp' y 0
    simp only [e₁, e₂, List.map_cons, List.prod_cons]
    split_ifs with hs
    · rw [mul_apply]
    · simp

end Steps

end LocalMeasurement

end LocalExpectations
