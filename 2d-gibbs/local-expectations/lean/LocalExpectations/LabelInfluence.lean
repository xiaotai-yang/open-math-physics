import LocalExpectations.LabelLaw

/-!
# The labels of a local instrument have local influence (Lemma 5)

An instrument writes its flags in a constant number of rounds of local steps. The steps near a set of sites can be
done last. So a flag near a site `x` is an outcome of steps near `x` on a vector in which these steps are left out.
Every outcome has at least a constant probability. This bounds the influence of one flag. If correlations decay in
the vectors in which the steps near two sites are left out, then the outcomes near the two sites are almost
independent, and this bounds the influence of two flags on each other. The conclusion is exactly the hypothesis of
Lemma 6 in the form of `LocalInfluence`.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

section Two
variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {Fl : Finset W} {κ : ℝ} {L : ℕ}
  {pos : W → Site L} {r : ℕ} {X Y : Finset (Site L)}

/-- The far steps contain no register at a site of `X₀`. -/
theorem farPart_notMem : ∀ {ls : List (List (FlagStep W q Fl κ))}, ∀ p ∈ farPart pos r X ls, ∀ w ∈ p.region,
    pos w ∉ X
  | [], p, hp => by simp [farPart] at hp
  | l :: ls, p, hp => fun w hw hX => by
    rw [farPart, List.mem_append] at hp
    rcases hp with hp | hp
    · have h : ¬ NearStep pos X ((ls.length + 1) * r) p := by simpa using (List.mem_filter.mp hp).2
      exact h ⟨w, hw, pos w, hX, by rw [Site.dist_self]; exact Nat.zero_le _⟩
    · exact farPart_notMem p hp w hw hX

/-- The number of near steps is bounded by the number of registers near `X`. -/
theorem GoodRounds.length_near_le {ls : List (List (FlagStep W q Fl κ))} (h : GoodRounds pos r ls) {R N : ℕ}
    (hR : ls.length * r ≤ R) (hN : #(univ.filter fun w => ∃ x ∈ X, Site.dist (pos w) x ≤ R) ≤ N) :
    (nearPart pos r X ls).length ≤ ls.length * N := by
  induction ls with
  | nil => simp [nearPart]
  | cons l ls ih =>
    have h0 : ((l.filter fun p => NearStep pos X ((ls.length + 1) * r) p) ++ nearPart pos r X ls).length ≤
        N + ls.length * N := ?_
    · rw [nearPart, List.length_cons]
      exact h0.trans_eq (by ring)
    rw [List.length_append]
    refine Nat.add_le_add ?_ (ih h.tail ((Nat.mul_le_mul_right r (Nat.le_succ _)).trans hR))
    refine (length_le_card_of_pairwise_disjoint (S := fun p : FlagStep W q Fl κ => p.region)
      (Z := univ.filter fun w => ∃ x ∈ X, Site.dist (pos w) x ≤ R)
      ((h.disjoint l List.mem_cons_self).sublist List.filter_sublist) fun p hp => ?_).trans hN
    obtain ⟨w, hw, x, hx, hd⟩ : NearStep pos X ((ls.length + 1) * r) p := by
      simpa using (List.mem_filter.mp hp).2
    exact not_disjoint_iff.mpr ⟨w, hw, mem_filter.mpr ⟨mem_univ w, x, hx, hd.trans hR⟩⟩

/-- Two sets of sites are far apart for `k` rounds. -/
def Apart (X Y : Finset (Site L)) (R : ℕ) : Prop := ∀ x ∈ X, ∀ y ∈ Y, R < Site.dist x y

theorem Apart.mono {R R' : ℕ} (h : Apart X Y R) (hR : R' ≤ R) : Apart X Y R' :=
  fun x hx y hy => hR.trans_lt (h x hx y hy)

/-- The near steps of two distant sets act on disjoint registers. -/
theorem GoodRounds.disjoint_near {ls ls' : List (List (FlagStep W q Fl κ))} (h : GoodRounds pos r ls)
    (h' : GoodRounds pos r ls') (hXY : Apart X Y ((ls.length + 1) * r + (ls'.length + 1) * r)) :
    ∀ p ∈ nearPart pos r X ls, ∀ p' ∈ nearPart pos r Y ls', Disjoint p.region p'.region :=
  fun p hp p' hp' => disjoint_left.mpr fun w hw hw' => by
    obtain ⟨x, hx, h1⟩ := h.near_region p hp w hw
    obtain ⟨y, hy, h2⟩ := h'.near_region p' hp' w hw'
    have h3 := hXY x hx y hy
    have h4 := Site.dist_triangle x (pos w) y
    rw [Site.dist_comm x (pos w)] at h4
    omega

theorem nearStep_union {R : ℕ} {p : FlagStep W q Fl κ} :
    NearStep pos (X ∪ Y) R p ↔ NearStep pos X R p ∨ NearStep pos Y R p := by
  constructor
  · rintro ⟨w, hw, x, hx, hd⟩
    rcases mem_union.mp hx with hx | hx
    · exact Or.inl ⟨w, hw, x, hx, hd⟩
    · exact Or.inr ⟨w, hw, x, hx, hd⟩
  · rintro (⟨w, hw, x, hx, hd⟩ | ⟨w, hw, x, hx, hd⟩)
    · exact ⟨w, hw, x, mem_union_left _ hx, hd⟩
    · exact ⟨w, hw, x, mem_union_right _ hx, hd⟩

/-- **The near steps of two distant sets factorize.** -/
theorem GoodRounds.stepProd_union : ∀ {ls : List (List (FlagStep W q Fl κ))}, GoodRounds pos r ls →
    Apart X Y (2 * ((ls.length + 1) * r)) →
      stepProd (nearPart pos r (X ∪ Y) ls) = stepProd (nearPart pos r X ls) * stepProd (nearPart pos r Y ls)
  | [], _, _ => by simp [nearPart, stepProd_nil]
  | l :: ls, h, hXY => by
    set R := (ls.length + 1) * r with hR
    have hlen : ((l :: ls).length + 1) * r = R + r := by rw [List.length_cons, hR]; ring
    rw [hlen] at hXY
    have hex : ∀ p ∈ l, NearStep pos X R p → ¬ NearStep pos Y R p := by
      rintro p hp ⟨w, hw, x, hx, h1⟩ ⟨w', hw', y, hy, h2⟩
      have h3 := h.diam l List.mem_cons_self p hp w hw w' hw'
      have h4 := hXY x hx y hy
      have h5 := Site.dist_triangle x (pos w) y
      have h6 := Site.dist_triangle (pos w) (pos w') y
      rw [Site.dist_comm x (pos w)] at h5
      omega
    have h1 := stepProd_filter (l := l.filter fun p => NearStep pos (X ∪ Y) R p)
      ((h.disjoint l List.mem_cons_self).sublist List.filter_sublist) (NearStep pos X R)
    have e1 : ((l.filter fun p => NearStep pos (X ∪ Y) R p).filter fun p => NearStep pos X R p) =
        l.filter fun p => NearStep pos X R p := by
      rw [List.filter_filter]
      refine List.filter_congr fun p _ => ?_
      by_cases hp : NearStep pos X R p <;> simp [hp, nearStep_union]
    have e2 : ((l.filter fun p => NearStep pos (X ∪ Y) R p).filter fun p => ¬ NearStep pos X R p) =
        l.filter fun p => NearStep pos Y R p := by
      rw [List.filter_filter]
      refine List.filter_congr fun p hp => ?_
      by_cases h7 : NearStep pos X R p
      · simp [h7, hex p hp h7]
      · simp [h7, nearStep_union]
    rw [e1, e2] at h1
    have ih := h.tail.stepProd_union (hXY.mono (by omega))
    have hc := stepProd_comm (l := l.filter fun p => NearStep pos Y R p) (l' := nearPart pos r X ls)
      fun p hp p' hp' => by
        have h8 : p ∈ nearPart pos r Y (l :: ls) := by rw [nearPart]; exact List.mem_append_left _ hp
        refine h.disjoint_near h.tail (X := Y) (Y := X) (fun y hy x hx => ?_) p h8 p' hp'
        have h9 := hXY x hx y hy
        rw [Site.dist_comm x y] at h9
        rw [hlen]
        omega
    rw [nearPart, nearPart, nearPart, stepProd_append, stepProd_append, stepProd_append, h1, ih]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (stepProd (l.filter fun p => NearStep pos Y R p)) (stepProd (nearPart pos r X ls)), hc]
    simp only [Matrix.mul_assoc]
    rfl

theorem stepDigits_near_union : ∀ ls : List (List (FlagStep W q Fl κ)), stepDigits (nearPart pos r (X ∪ Y) ls) =
    stepDigits (nearPart pos r X ls) ∪ stepDigits (nearPart pos r Y ls)
  | [] => by ext w; simp [nearPart, mem_stepDigits]
  | l :: ls => by
    have ih := stepDigits_near_union ls
    ext w
    have h1 := Finset.ext_iff.mp ih w
    simp only [mem_stepDigits, mem_union] at h1
    simp only [mem_stepDigits, nearPart, List.mem_append, List.mem_filter, decide_eq_true_eq, nearStep_union,
      mem_union]
    constructor
    · rintro ⟨p, (⟨h2, h3 | h3⟩ | h2), h4⟩
      · exact Or.inl ⟨p, Or.inl ⟨h2, h3⟩, h4⟩
      · exact Or.inr ⟨p, Or.inl ⟨h2, h3⟩, h4⟩
      · rcases h1.mp ⟨p, h2, h4⟩ with ⟨p', h5, h6⟩ | ⟨p', h5, h6⟩
        · exact Or.inl ⟨p', Or.inr h5, h6⟩
        · exact Or.inr ⟨p', Or.inr h5, h6⟩
    · rintro (⟨p, (⟨h2, h3⟩ | h2), h4⟩ | ⟨p, (⟨h2, h3⟩ | h2), h4⟩)
      · exact ⟨p, Or.inl ⟨h2, Or.inl h3⟩, h4⟩
      · obtain ⟨p', h5, h6⟩ := h1.mpr (Or.inl ⟨p, h2, h4⟩)
        exact ⟨p', Or.inr h5, h6⟩
      · exact ⟨p, Or.inl ⟨h2, Or.inr h3⟩, h4⟩
      · obtain ⟨p', h5, h6⟩ := h1.mpr (Or.inr ⟨p, h2, h4⟩)
        exact ⟨p', Or.inr h5, h6⟩

end Two

/-! ### The law of the flags -/

section Law
variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {Fl : Finset W} {κ : ℝ} {L : ℕ}
  {pos : W → Site L} {r : ℕ} {Ph : Type*} [Fintype Ph]

/-- A word of flags as a word on all registers. -/
def flagWord (z : Fl → Fin q) : Word W q := fun w => if h : w ∈ Fl then z ⟨w, h⟩ else 0

theorem flagWord_update (z : Fl → Fin q) (i : Fl) (a : Fin q) {w : W} (hw : w ≠ i) :
    flagWord (Function.update z i a) w = flagWord z w := by
  unfold flagWord
  split_ifs with h
  · exact Function.update_of_ne (fun e => hw (congrArg Subtype.val e)) _ _
  · rfl

/-- The registers that some step of a list needs to be blank. -/
def stepBlank (l : List (FlagStep W q Fl κ)) : Finset W := univ.filter fun w => ∃ p ∈ l, w ∈ p.blank

theorem mem_stepBlank {l : List (FlagStep W q Fl κ)} {w : W} : w ∈ stepBlank l ↔ ∃ p ∈ l, w ∈ p.blank := by
  simp [stepBlank]

theorem blankProj_mul_eq_iff {B : Finset W} {M : Matrix (Word W q) Ph ℂ} :
    blankProj B * M = M ↔ ∀ i k, M i k ≠ 0 → AgreeOn B i 0 := by
  constructor
  · intro h i k hik
    by_contra hB
    apply hik
    rw [← h, blankProj, letterProj, diagonal_mul, if_neg hB, zero_mul]
  · intro h
    ext i k
    rw [blankProj, letterProj, diagonal_mul]
    by_cases hB : AgreeOn B i 0
    · rw [if_pos hB, one_mul]
    · rw [if_neg hB, zero_mul]
      by_contra h0
      exact hB (h i k fun h1 => h0 h1.symm)

theorem blankProj_stepBlank_mul {l : List (FlagStep W q Fl κ)} {M : Matrix (Word W q) Ph ℂ}
    (hM : ∀ p ∈ l, blankProj p.blank * M = M) : blankProj (stepBlank l) * M = M :=
  blankProj_mul_eq_iff.mpr fun i k hik x hx => by
    obtain ⟨p, hp, hxp⟩ := mem_stepBlank.mp hx
    exact blankProj_mul_eq_iff.mp (hM p hp) i k hik x hxp

/-- **Decay of correlations** in a vector on the registers and further spins, for operators on the registers. -/
def Clusters (pos : W → Site L) (C : ℝ) (Φ : Matrix (Word W q) Ph ℂ) : Prop :=
  ∀ (X Y : Finset W) (A B : Op W q) (d : ℕ), SupportedOn X A → SupportedOn Y B → ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
    (∀ x ∈ X, ∀ y ∈ Y, d ≤ Site.dist (pos x) (pos y)) →
      ‖expectOn Φ (A * B) * sqNorm Φ - expectOn Φ A * expectOn Φ B‖ ≤
        C * #X * #Y * Real.exp (-(d / C)) * sqNorm Φ ^ 2

namespace Instrument
variable (𝒮 : Instrument W q pos Fl κ r) (M : Matrix (Word W q) Ph ℂ)

/-- **The weight of the word `z` of flags** in the output of the instrument on the vector `M`. -/
def weight (z : Fl → Fin q) : ℝ :=
  sqNorm (letterProj Fl (flagWord z) * (stepProd 𝒮.rounds.flatten * M))

/-- The vector in which the steps near `X₀` are left out, with the letters of `z` at the other flags. -/
def partialOut (X₀ : Finset (Site L)) (z : Fl → Fin q) : Matrix (Word W q) Ph ℂ :=
  letterProj (stepDigits (farPart pos r X₀ 𝒮.rounds)) (flagWord z) * (stepProd (farPart pos r X₀ 𝒮.rounds) * M)

theorem goodRounds : GoodRounds pos r 𝒮.rounds := ⟨𝒮.disjoint, 𝒮.diam⟩

theorem fresh_pairwise : 𝒮.rounds.flatten.Pairwise fun p p' => Disjoint p.blank p'.region :=
  List.pairwise_map.mp 𝒮.fresh

theorem flags_eq (X₀ : Finset (Site L)) : Fl = stepDigits (nearPart pos r X₀ 𝒮.rounds) ∪
    stepDigits (farPart pos r X₀ 𝒮.rounds) := by
  refine Subset.antisymm (fun f hf => ?_) (union_subset (stepDigits_subset _) (stepDigits_subset _))
  obtain ⟨p, hp, hfp⟩ := 𝒮.cover f hf
  rcases mem_near_or_far (pos := pos) (r := r) (X₀ := X₀) hp with h | h
  · exact mem_union_left _ (mem_stepDigits.mpr ⟨p, h, hfp⟩)
  · exact mem_union_right _ (mem_stepDigits.mpr ⟨p, h, hfp⟩)

/-- The output is obtained from `partialOut` by the near steps. -/
theorem outcome_eq (X₀ : Finset (Site L)) (z : Fl → Fin q) :
    letterProj Fl (flagWord z) * (stepProd 𝒮.rounds.flatten * M) =
      letterProj (stepDigits (nearPart pos r X₀ 𝒮.rounds)) (flagWord z) *
        (stepProd (nearPart pos r X₀ 𝒮.rounds) * 𝒮.partialOut M X₀ z) := by
  have hd : ∀ p ∈ nearPart pos r X₀ 𝒮.rounds, Disjoint (stepDigits (farPart pos r X₀ 𝒮.rounds)) p.digits :=
    fun p hp => disjoint_left.mpr fun w hw hw' => by
      obtain ⟨p', hp', h1⟩ := mem_stepDigits.mp hw
      exact disjoint_left.mp (rel_near_far (fun _ _ h => h.symm) 𝒮.digits_disjoint p hp p' hp') hw' h1
  have hc := (stepProd_commute_letterProj (stepDigits_subset (farPart pos r X₀ 𝒮.rounds)) hd (flagWord z)).eq
  have h1 : (letterProj Fl (flagWord z) : Op W q) = _ :=
    (congrArg (fun S => (letterProj S (flagWord z) : Op W q)) (𝒮.flags_eq X₀)).trans (letterProj_union _ _ _)
  rw [h1, 𝒮.goodRounds.stepProd_eq (X₀ := X₀), partialOut]
  calc _ = letterProj (stepDigits (nearPart pos r X₀ 𝒮.rounds)) (flagWord z) *
        (letterProj (stepDigits (farPart pos r X₀ 𝒮.rounds)) (flagWord z) * stepProd (nearPart pos r X₀ 𝒮.rounds) *
          (stepProd (farPart pos r X₀ 𝒮.rounds) * M)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [← hc]; simp only [Matrix.mul_assoc]

variable {M}

theorem blank_partialOut (hM : ∀ p ∈ 𝒮.rounds.flatten, blankProj p.blank * M = M) (X₀ : Finset (Site L))
    (z : Fl → Fin q) : ∀ p ∈ nearPart pos r X₀ 𝒮.rounds, blankProj p.blank * 𝒮.partialOut M X₀ z =
      𝒮.partialOut M X₀ z := fun p hp =>
  blankProj_mul_letterProj_mul (blankProj_mul_stepProd_mul (hM p ((nearPart_sublist _).subset hp))
    (𝒮.goodRounds.fresh_near_far 𝒮.fresh_pairwise p hp)) _ _

/-- The conditional probability of the outcomes near `X₀` is bounded below. -/
theorem weight_bounds (hκ : 0 ≤ κ) (hM : ∀ p ∈ 𝒮.rounds.flatten, blankProj p.blank * M = M)
    (X₀ : Finset (Site L)) (z : Fl → Fin q) :
    κ ^ (nearPart pos r X₀ 𝒮.rounds).length * sqNorm (𝒮.partialOut M X₀ z) ≤ 𝒮.weight M z ∧
      𝒮.weight M z ≤ sqNorm (𝒮.partialOut M X₀ z) := by
  rw [weight, 𝒮.outcome_eq M X₀ z]
  exact sqNorm_outcome_bounds hκ (𝒮.fresh_pairwise.sublist (nearPart_sublist _))
    (𝒮.digits_disjoint.sublist (nearPart_sublist _)) (𝒮.blank_partialOut hM X₀ z) _

/-- A change of a flag at a site of `X₀` does not change the vector without the near steps. -/
theorem partialOut_update {X₀ : Finset (Site L)} {i : Fl} (hi : pos i ∈ X₀) (z : Fl → Fin q) (a : Fin q) :
    𝒮.partialOut M X₀ (Function.update z i a) = 𝒮.partialOut M X₀ z := by
  rw [partialOut, partialOut, letterProj_congr fun w hw => flagWord_update z i a fun e => ?_]
  obtain ⟨p, hp, h1⟩ := mem_stepDigits.mp hw
  exact farPart_notMem p hp w (p.blank_subset (p.digits_subset h1)) (e ▸ hi)

theorem weight_pos (hκ : 0 < κ) (hM : ∀ p ∈ 𝒮.rounds.flatten, blankProj p.blank * M = M) (hM0 : M ≠ 0)
    (z : Fl → Fin q) : 0 < 𝒮.weight M z := by
  have h := (sqNorm_outcome_bounds hκ.le 𝒮.fresh_pairwise 𝒮.digits_disjoint hM (flagWord z)).1
  have e : stepDigits 𝒮.rounds.flatten = Fl := Subset.antisymm (stepDigits_subset _) fun f hf => by
    obtain ⟨p, hp, h1⟩ := 𝒮.cover f hf
    exact mem_stepDigits.mpr ⟨p, hp, h1⟩
  rw [e] at h
  exact (mul_pos (pow_pos hκ _) (sqNorm_pos hM0)).trans_le h

/-! #### The influence of one flag -/

theorem abs_log_weight_sub_le (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hM : ∀ p ∈ 𝒮.rounds.flatten, blankProj p.blank * M = M) (hM0 : M ≠ 0) {K : ℕ}
    (hK : ∀ x, (nearPart pos r {x} 𝒮.rounds).length ≤ K) (i : Fl) (z : Fl → Fin q) (a : Fin q) :
    |Real.log (𝒮.weight M (Function.update z i a)) - Real.log (𝒮.weight M z)| ≤ K * Real.log (1 / κ) := by
  obtain ⟨h1, h2⟩ := 𝒮.weight_bounds hκ.le hM {pos i} z
  obtain ⟨h3, h4⟩ := 𝒮.weight_bounds hκ.le hM {pos i} (Function.update z i a)
  rw [𝒮.partialOut_update (mem_singleton_self _)] at h3 h4
  set P := sqNorm (𝒮.partialOut M {pos i} z)
  have w1 := 𝒮.weight_pos hκ hM hM0 z
  have w2 := 𝒮.weight_pos hκ hM hM0 (Function.update z i a)
  have hP : 0 < P := w1.trans_le h2
  have hpow : κ ^ K ≤ κ ^ (nearPart pos r {pos i} 𝒮.rounds).length := pow_le_pow_of_le_one hκ.le hκ1 (hK _)
  have hkP : 0 < κ ^ K * P := mul_pos (pow_pos hκ K) hP
  have l1 := Real.log_le_log hkP ((mul_le_mul_of_nonneg_right hpow hP.le).trans h1)
  have l2 := Real.log_le_log hkP ((mul_le_mul_of_nonneg_right hpow hP.le).trans h3)
  have l3 := Real.log_le_log w1 h2
  have l4 := Real.log_le_log w2 h4
  rw [Real.log_mul (pow_pos hκ K).ne' hP.ne', Real.log_pow] at l1 l2
  rw [one_div, Real.log_inv, abs_le]
  constructor <;> linarith

end Instrument

/-! #### Two flags -/

/-- A number close to a product, on the logarithmic scale. -/
theorem abs_log_sub_le {P w x y δ k : ℝ} (hP : 0 < P) (hk : 0 < k) (hw : 0 < w) (hx : k * P ≤ x) (hy : k * P ≤ y)
    (h : |w * P - x * y| ≤ δ * P ^ 2) (hδ : δ / k ^ 2 ≤ 1 / 2) :
    |Real.log w + Real.log P - Real.log x - Real.log y| ≤ 2 * (δ / k ^ 2) := by
  have hx0 : 0 < x := (mul_pos hk hP).trans_le hx
  have hy0 : 0 < y := (mul_pos hk hP).trans_le hy
  have hxy : 0 < x * y := mul_pos hx0 hy0
  have hkxy : (k * P) ^ 2 ≤ x * y := by
    rw [sq]; exact mul_le_mul hx hy (mul_pos hk hP).le hx0.le
  have hδ0 : 0 ≤ δ := by
    by_contra h0
    have h1 := (abs_nonneg _).trans h
    nlinarith [sq_nonneg P, pow_pos hP 2]
  set u := w * P / (x * y) with hu
  have hu0 : 0 < u := div_pos (mul_pos hw hP) hxy
  have hθ : |u - 1| ≤ δ / k ^ 2 := by
    have e : u - 1 = (w * P - x * y) / (x * y) := by rw [hu]; field_simp
    rw [e, abs_div, abs_of_pos hxy, div_le_div_iff₀ hxy (pow_pos hk 2)]
    calc |w * P - x * y| * k ^ 2 ≤ δ * P ^ 2 * k ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg k)
      _ = δ * (k * P) ^ 2 := by ring
      _ ≤ δ * (x * y) := mul_le_mul_of_nonneg_left hkxy hδ0
  have e : Real.log w + Real.log P - Real.log x - Real.log y = Real.log u := by
    rw [hu, Real.log_div (mul_pos hw hP).ne' hxy.ne', Real.log_mul hw.ne' hP.ne', Real.log_mul hx0.ne' hy0.ne']
    ring
  rw [e]
  obtain ⟨h1, h2⟩ := abs_le.mp hθ
  have hu2 : 1 / 2 ≤ u := by linarith
  have h3 := Real.log_le_sub_one_of_pos hu0
  have h4 := Real.one_sub_inv_le_log_of_pos hu0
  have h5 : -(2 * (δ / k ^ 2)) ≤ 1 - u⁻¹ := by
    have h6 : u⁻¹ - 1 = (1 - u) / u := by field_simp
    have h7 : (1 - u) / u ≤ 2 * (δ / k ^ 2) := by
      rw [div_le_iff₀ hu0]
      nlinarith [div_nonneg hδ0 (pow_pos hk 2).le]
    linarith
  rw [abs_le]
  constructor
  · linarith
  · have : 0 ≤ δ / k ^ 2 := div_nonneg hδ0 (pow_pos hk 2).le
    linarith

theorem expectOn_gram (Φ : Matrix (Word W q) Ph ℂ) (A : Op W q) :
    expectOn Φ (Aᴴ * A) = (sqNorm (A * Φ) : ℂ) := by
  have h : expectOn Φ (Aᴴ * A) = trace ((A * Φ)ᴴ * (A * Φ)) := by
    rw [expectOn, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [h]
  exact Complex.ext rfl (Complex.le_def.mp (posSemidef_conjTranspose_mul_self (A * Φ)).trace_nonneg).2.symm

/-- The test of the outcomes of a list of steps, on the words that are blank where the steps need it. -/
def stepTest (l : List (FlagStep W q Fl κ)) (z : Word W q) : Op W q :=
  letterProj (stepDigits l) z * (stepProd l * blankProj (stepBlank l))

theorem supportedOn_stepTest (l : List (FlagStep W q Fl κ)) (z : Word W q) :
    SupportedOn (stepRegion l) (stepTest l z) := by
  have h1 : stepBlank l ⊆ stepRegion l := fun w hw => by
    obtain ⟨p, hp, h⟩ := mem_stepBlank.mp hw
    exact mem_stepRegion.mpr ⟨p, hp, p.blank_subset h⟩
  have h2 : stepDigits l ⊆ stepRegion l := fun w hw => by
    obtain ⟨p, hp, h⟩ := mem_stepDigits.mp hw
    exact mem_stepRegion.mpr ⟨p, hp, p.blank_subset (p.digits_subset h)⟩
  exact ((FreeCircuits.supportedOn_letterProj _ z).mono h2).mul
    ((supportedOn_stepProd l).mul ((supportedOn_blankProj _).mono h1))

theorem norm_letterProj_le (A : Finset W) (z : Word W q) : ‖(letterProj A z : Op W q)‖ ≤ 1 := by
  rw [letterProj, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  split_ifs <;> simp

theorem norm_stepTest_le {l : List (FlagStep W q Fl κ)}
    (hf : l.Pairwise fun p p' => Disjoint p.blank p'.region) (z : Word W q) : ‖stepTest l z‖ ≤ 1 := by
  have h1 : (stepProd l * blankProj (stepBlank l))ᴴ * (stepProd l * blankProj (stepBlank l)) =
      blankProj (stepBlank l) := by
    refine isoProd_iso (l.map FlagStep.toIsoStep) (List.pairwise_map.mpr hf) fun p hp w hw => ?_
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    exact mem_stepBlank.mpr ⟨p', hp', hw⟩
  have h2 : ‖stepProd l * blankProj (stepBlank l)‖ ≤ 1 := by
    have h3 := l2_opNorm_conjTranspose_mul_self (stepProd l * blankProj (stepBlank l))
    rw [h1] at h3
    have h4 : ‖(blankProj (stepBlank l) : Op W q)‖ ≤ 1 := norm_letterProj_le _ _
    nlinarith [norm_nonneg (stepProd l * blankProj (stepBlank l))]
  calc ‖stepTest l z‖ ≤ ‖(letterProj (stepDigits l) z : Op W q)‖ * ‖stepProd l * blankProj (stepBlank l)‖ :=
        norm_mul_le _ _
    _ ≤ 1 * 1 := mul_le_mul (norm_letterProj_le _ _) h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem stepTest_mul {l : List (FlagStep W q Fl κ)} {Φ : Matrix (Word W q) Ph ℂ}
    (h : ∀ p ∈ l, blankProj p.blank * Φ = Φ) (z : Word W q) :
    stepTest l z * Φ = letterProj (stepDigits l) z * (stepProd l * Φ) := by
  rw [stepTest]
  simp only [Matrix.mul_assoc]
  rw [blankProj_stepBlank_mul h]

theorem stepTest_congr {l : List (FlagStep W q Fl κ)} {z z' : Word W q} (h : ∀ w ∈ stepDigits l, z w = z' w) :
    stepTest l z = stepTest l z' := by rw [stepTest, stepTest, letterProj_congr h]

theorem mem_nearPart_union {X Y : Finset (Site L)} : ∀ {ls : List (List (FlagStep W q Fl κ))},
    ∀ p ∈ nearPart pos r X ls, p ∈ nearPart pos r (X ∪ Y) ls ∧ p ∈ nearPart pos r (Y ∪ X) ls
  | [], p, hp => by simp [nearPart] at hp
  | l :: ls, p, hp => by
    rw [nearPart, List.mem_append] at hp
    rw [nearPart, nearPart, List.mem_append, List.mem_append]
    rcases hp with hp | hp
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
      have h2 : NearStep pos X ((ls.length + 1) * r) p := by simpa using h2
      exact ⟨Or.inl (List.mem_filter.mpr ⟨h1, by simpa using nearStep_union.mpr (Or.inl h2)⟩),
        Or.inl (List.mem_filter.mpr ⟨h1, by simpa using nearStep_union.mpr (Or.inr h2)⟩)⟩
    · exact ⟨Or.inr (mem_nearPart_union p hp).1, Or.inr (mem_nearPart_union p hp).2⟩

namespace Instrument
variable (𝒮 : Instrument W q pos Fl κ r) {M : Matrix (Word W q) Ph ℂ} {X Y : Finset (Site L)}

/-- The steps near two distant sets act on disjoint registers. -/
theorem disjoint_two (hXY : Apart X Y (2 * ((𝒮.rounds.length + 1) * r))) :
    ∀ p ∈ nearPart pos r X 𝒮.rounds, ∀ p' ∈ nearPart pos r Y 𝒮.rounds, Disjoint p.region p'.region :=
  𝒮.goodRounds.disjoint_near 𝒮.goodRounds (hXY.mono (by omega))

/-- The weight as the squared norm after two commuting tests. -/
theorem weight_eq_two (hM : ∀ p ∈ 𝒮.rounds.flatten, blankProj p.blank * M = M)
    (hXY : Apart X Y (2 * ((𝒮.rounds.length + 1) * r))) (z : Fl → Fin q) :
    𝒮.weight M z = sqNorm (stepTest (nearPart pos r X 𝒮.rounds) (flagWord z) *
      (stepTest (nearPart pos r Y 𝒮.rounds) (flagWord z) * 𝒮.partialOut M (X ∪ Y) z)) := by
  set nX := nearPart pos r X 𝒮.rounds with hnX
  set nY := nearPart pos r Y 𝒮.rounds with hnY
  set Φ := 𝒮.partialOut M (X ∪ Y) z with hΦ
  have hdis := 𝒮.disjoint_two hXY
  have hbX : ∀ p ∈ nX, blankProj p.blank * Φ = Φ := fun p hp =>
    𝒮.blank_partialOut hM (X ∪ Y) z p (mem_nearPart_union p hp).1
  have hbY : ∀ p ∈ nY, blankProj p.blank * Φ = Φ := fun p hp =>
    𝒮.blank_partialOut hM (X ∪ Y) z p (mem_nearPart_union p hp).2
  have hbX' : ∀ p ∈ nX, blankProj p.blank * (stepTest nY (flagWord z) * Φ) = stepTest nY (flagWord z) * Φ :=
    fun p hp => by
      rw [stepTest_mul hbY]
      exact blankProj_mul_letterProj_mul (blankProj_mul_stepProd_mul (hbX p hp) fun p' hp' =>
        (hdis p hp p' hp').mono_left p.blank_subset) _ _
  have hdig : ∀ p ∈ nX, Disjoint (stepDigits nY) p.digits := fun p hp => disjoint_left.mpr fun w hw hw' => by
    obtain ⟨p', hp', h1⟩ := mem_stepDigits.mp hw
    exact disjoint_left.mp (hdis p hp p' hp') (p.blank_subset (p.digits_subset hw'))
      (p'.blank_subset (p'.digits_subset h1))
  have hc := (stepProd_commute_letterProj (stepDigits_subset nY) hdig (flagWord z)).eq
  rw [weight, 𝒮.outcome_eq M (X ∪ Y) z, stepDigits_near_union, letterProj_union,
    𝒮.goodRounds.stepProd_union hXY, stepTest_mul hbX', stepTest_mul hbY]
  congr 1
  calc _ = letterProj (stepDigits nX) (flagWord z) * (letterProj (stepDigits nY) (flagWord z) * stepProd nX *
        (stepProd nY * Φ)) := by simp only [Matrix.mul_assoc]; rfl
    _ = _ := by rw [← hc]; simp only [Matrix.mul_assoc]

/-- **The tests near two distant sets are almost independent.** -/
theorem abs_weight_mul_sub_le {C : ℝ} (hM : ∀ p ∈ 𝒮.rounds.flatten, blankProj p.blank * M = M)
    (hXY : Apart X Y (2 * ((𝒮.rounds.length + 1) * r))) (z : Fl → Fin q)
    (hC : Clusters pos C (𝒮.partialOut M (X ∪ Y) z)) {d : ℕ}
    (hd : ∀ x ∈ stepRegion (nearPart pos r X 𝒮.rounds), ∀ y ∈ stepRegion (nearPart pos r Y 𝒮.rounds),
      d ≤ Site.dist (pos x) (pos y)) :
    |𝒮.weight M z * sqNorm (𝒮.partialOut M (X ∪ Y) z) -
      sqNorm (stepTest (nearPart pos r X 𝒮.rounds) (flagWord z) * 𝒮.partialOut M (X ∪ Y) z) *
        sqNorm (stepTest (nearPart pos r Y 𝒮.rounds) (flagWord z) * 𝒮.partialOut M (X ∪ Y) z)| ≤
      C * #(stepRegion (nearPart pos r X 𝒮.rounds)) * #(stepRegion (nearPart pos r Y 𝒮.rounds)) *
        Real.exp (-(d / C)) * sqNorm (𝒮.partialOut M (X ∪ Y) z) ^ 2 := by
  have hw := 𝒮.weight_eq_two hM hXY z
  set nX := nearPart pos r X 𝒮.rounds with hnX
  set nY := nearPart pos r Y 𝒮.rounds with hnY
  set Φ := 𝒮.partialOut M (X ∪ Y) z with hΦ
  set TX := stepTest nX (flagWord z) with hTX
  set TY := stepTest nY (flagWord z) with hTY
  have sX : SupportedOn (stepRegion nX) TX := supportedOn_stepTest nX _
  have sY : SupportedOn (stepRegion nY) TY := supportedOn_stepTest nY _
  have hdis : Disjoint (stepRegion nX) (stepRegion nY) := disjoint_stepRegion (𝒮.disjoint_two hXY)
  have nTX : ‖TX‖ ≤ 1 := norm_stepTest_le (𝒮.fresh_pairwise.sublist (nearPart_sublist _)) _
  have nTY : ‖TY‖ ≤ 1 := norm_stepTest_le (𝒮.fresh_pairwise.sublist (nearPart_sublist _)) _
  have gram_le : ∀ T : Op W q, ‖T‖ ≤ 1 → ‖Tᴴ * T‖ ≤ 1 := fun T hT => by
    rw [l2_opNorm_conjTranspose_mul_self]
    nlinarith [norm_nonneg T]
  have hc : TYᴴ * (TXᴴ * TX) = TXᴴ * TX * TYᴴ :=
    sY.conjTranspose.mul_comm (sX.conjTranspose.mul sX) hdis.symm
  have e1 : (TX * TY)ᴴ * (TX * TY) = TXᴴ * TX * (TYᴴ * TY) := by
    rw [conjTranspose_mul]
    calc TYᴴ * TXᴴ * (TX * TY) = TYᴴ * (TXᴴ * TX) * TY := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hc]; simp only [Matrix.mul_assoc]
  have h := hC (stepRegion nX) (stepRegion nY) (TXᴴ * TX) (TYᴴ * TY) d (sX.conjTranspose.mul sX)
    (sY.conjTranspose.mul sY) (gram_le TX nTX) (gram_le TY nTY) hd
  rw [← e1, expectOn_gram, expectOn_gram, expectOn_gram, Matrix.mul_assoc, ← hw, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

end Instrument

/-! #### The conclusion -/

variable [NeZero L]

omit [NeZero q] in
theorem card_near_le {N₀ : ℕ} (hN : ∀ x, #{w | pos w = x} ≤ N₀) (x : Site L) (R : ℕ) :
    #(univ.filter fun w => ∃ y ∈ ({x} : Finset (Site L)), Site.dist (pos w) y ≤ R) ≤ N₀ * (2 * R + 1) ^ 2 := by
  refine (card_le_mul_card_image_of_maps_to (f := pos) (t := {y | Site.dist x y ≤ R}) (fun w hw => ?_) N₀
    fun y _ => ?_).trans (Nat.mul_le_mul_left _ (Site.card_ball_le x R))
  · obtain ⟨y, hy, h⟩ := (mem_filter.mp hw).2
    rw [mem_singleton.mp hy, Site.dist_comm] at h
    exact mem_filter.mpr ⟨mem_univ _, h⟩
  · refine (card_le_card fun w hw => ?_).trans (hN y)
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩

theorem abs_sub_le_of_two {a b c d t : ℝ} (h1 : |a - b| ≤ t) (h2 : |c - d| ≤ t) : |a - b - c + d| ≤ 2 * t := by
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Four numbers that are close to sums of two parts. -/
theorem abs_four_le {w₀₀ w₁₀ w₀₁ w₁₁ p x₀ x₁ y₀ y₁ u : ℝ} (h₀₀ : |w₀₀ + p - x₀ - y₀| ≤ u)
    (h₁₀ : |w₁₀ + p - x₁ - y₀| ≤ u) (h₀₁ : |w₀₁ + p - x₀ - y₁| ≤ u) (h₁₁ : |w₁₁ + p - x₁ - y₁| ≤ u) :
    |w₁₁ - w₁₀ - w₀₁ + w₀₀| ≤ 4 * u := by
  obtain ⟨a1, a2⟩ := abs_le.mp h₀₀
  obtain ⟨b1, b2⟩ := abs_le.mp h₁₀
  obtain ⟨c1, c2⟩ := abs_le.mp h₀₁
  obtain ⟨d1, d2⟩ := abs_le.mp h₁₁
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The lower bound for the outcomes of the near steps, for any word of flags. -/
theorem Instrument.le_sqNorm_stepTest (𝒮 : Instrument W q pos Fl κ r) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    {l : List (FlagStep W q Fl κ)} (hl : l.Sublist 𝒮.rounds.flatten) {K : ℕ} (hlK : l.length ≤ K)
    {Φ : Matrix (Word W q) Ph ℂ} (hb : ∀ p ∈ l, blankProj p.blank * Φ = Φ) (z : Word W q) :
    κ ^ K * sqNorm Φ ≤ sqNorm (stepTest l z * Φ) := by
  have h1 := (sqNorm_outcome_bounds hκ.le (𝒮.fresh_pairwise.sublist hl) (𝒮.digits_disjoint.sublist hl) hb z).1
  rw [stepTest_mul hb]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hκ.le hκ1 hlK) (sqNorm_nonneg Φ)).trans h1

/-- The weight for a word of flags with the same letters away from two distant sites. -/
theorem Instrument.abs_log_weight_le (𝒮 : Instrument W q pos Fl κ r) (hκ : 0 < κ) (hκ1 : κ ≤ 1) {C : ℝ}
    (hC : 0 < C) {M : Matrix (Word W q) Ph ℂ} (hM : ∀ p ∈ 𝒮.rounds.flatten, blankProj p.blank * M = M)
    (hM0 : M ≠ 0) {K N R : ℕ} (hkr : (𝒮.rounds.length + 1) * r ≤ R)
    (hlen : ∀ x, (nearPart pos r {x} 𝒮.rounds).length ≤ K)
    (hreg : ∀ x, #(stepRegion (nearPart pos r {x} 𝒮.rounds)) ≤ N) {x y : Site L}
    (hxy : 2 * R < Site.dist x y) {z z' : Fl → Fin q}
    (hzz : 𝒮.partialOut M ({x} ∪ {y}) z' = 𝒮.partialOut M ({x} ∪ {y}) z)
    (hcl : Clusters pos C (𝒮.partialOut M ({x} ∪ {y}) z'))
    (hu : C * N * N / (κ ^ K) ^ 2 * Real.exp ((2 * R - Site.dist x y) / C) ≤ 1 / 2) :
    |Real.log (𝒮.weight M z') + Real.log (sqNorm (𝒮.partialOut M ({x} ∪ {y}) z)) -
      Real.log (sqNorm (stepTest (nearPart pos r {x} 𝒮.rounds) (flagWord z') * 𝒮.partialOut M ({x} ∪ {y}) z)) -
      Real.log (sqNorm (stepTest (nearPart pos r {y} 𝒮.rounds) (flagWord z') * 𝒮.partialOut M ({x} ∪ {y}) z))| ≤
        2 * (C * N * N / (κ ^ K) ^ 2 * Real.exp ((2 * R - Site.dist x y) / C)) := by
  have hap : Apart ({x} : Finset (Site L)) {y} (2 * ((𝒮.rounds.length + 1) * r)) := fun x' hx y' hy => by
    rw [mem_singleton.mp hx, mem_singleton.mp hy]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hkr) hxy
  have hdR : ((Site.dist x y - 2 * R : ℕ) : ℝ) = Site.dist x y - 2 * R := by
    rw [Nat.cast_sub hxy.le]; push_cast; ring
  have hdist : ∀ v ∈ stepRegion (nearPart pos r {x} 𝒮.rounds), ∀ w ∈ stepRegion (nearPart pos r {y} 𝒮.rounds),
      Site.dist x y - 2 * R ≤ Site.dist (pos v) (pos w) := fun v hv w hw => by
    obtain ⟨p, hp, hvp⟩ := mem_stepRegion.mp hv
    obtain ⟨p', hp', hwp⟩ := mem_stepRegion.mp hw
    obtain ⟨x', hx', h1⟩ := 𝒮.goodRounds.near_region p hp v hvp
    obtain ⟨y', hy', h2⟩ := 𝒮.goodRounds.near_region p' hp' w hwp
    rw [mem_singleton.mp hx'] at h1
    rw [mem_singleton.mp hy'] at h2
    have h3 := Site.dist_triangle x (pos v) y
    have h4 := Site.dist_triangle (pos v) (pos w) y
    rw [Site.dist_comm x (pos v)] at h3
    omega
  have hmain := 𝒮.abs_weight_mul_sub_le hM hap z' hcl hdist
  rw [hzz] at hmain
  have hPpos : 0 < sqNorm (𝒮.partialOut M ({x} ∪ {y}) z) :=
    (𝒮.weight_pos hκ hM hM0 z).trans_le (𝒮.weight_bounds hκ.le hM _ z).2
  have hbX : ∀ p ∈ nearPart pos r {x} 𝒮.rounds, blankProj p.blank * 𝒮.partialOut M ({x} ∪ {y}) z =
      𝒮.partialOut M ({x} ∪ {y}) z := fun p hp =>
    𝒮.blank_partialOut hM _ z p (mem_nearPart_union p hp).1
  have hbY : ∀ p ∈ nearPart pos r {y} 𝒮.rounds, blankProj p.blank * 𝒮.partialOut M ({x} ∪ {y}) z =
      𝒮.partialOut M ({x} ∪ {y}) z := fun p hp =>
    𝒮.blank_partialOut hM _ z p (mem_nearPart_union p hp).2
  have hδ : C * N * N * Real.exp (-((Site.dist x y - 2 * R : ℕ) / C)) / (κ ^ K) ^ 2 =
      C * N * N / (κ ^ K) ^ 2 * Real.exp ((2 * R - Site.dist x y) / C) := by
    rw [hdR, show -((Site.dist x y - 2 * R : ℝ) / C) = (2 * R - Site.dist x y) / C by ring]; ring
  rw [← hδ] at hu ⊢
  refine abs_log_sub_le hPpos (pow_pos hκ K) (𝒮.weight_pos hκ hM hM0 z')
    (𝒮.le_sqNorm_stepTest hκ hκ1 (nearPart_sublist _) (hlen x) hbX _)
    (𝒮.le_sqNorm_stepTest hκ hκ1 (nearPart_sublist _) (hlen y) hbY _) (hmain.trans ?_) hu
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h2 : (#(stepRegion (nearPart pos r {x} 𝒮.rounds)) : ℝ) ≤ N := by exact_mod_cast hreg x
  have h3 : (#(stepRegion (nearPart pos r {y} 𝒮.rounds)) : ℝ) ≤ N := by exact_mod_cast hreg y
  gcongr

theorem stepTest_update {X : Finset (Site L)} (𝒮 : Instrument W q pos Fl κ r) {i : Fl} {R : ℕ}
    (hkr : (𝒮.rounds.length + 1) * r ≤ R) (hi : ∀ x ∈ X, R < Site.dist (pos i) x) (z : Fl → Fin q) (a : Fin q) :
    stepTest (nearPart pos r X 𝒮.rounds) (flagWord (Function.update z i a)) =
      stepTest (nearPart pos r X 𝒮.rounds) (flagWord z) :=
  stepTest_congr fun w hw => flagWord_update z i a fun e => by
    obtain ⟨p, hp, h1⟩ := mem_stepDigits.mp hw
    obtain ⟨x', hx', h2⟩ := 𝒮.goodRounds.near_region p hp w (p.blank_subset (p.digits_subset h1))
    rw [e] at h2
    have := hi x' hx'
    omega

/-- **The influence of two distant flags.** -/
theorem Instrument.abs_mixed_le (𝒮 : Instrument W q pos Fl κ r) (hκ : 0 < κ) (hκ1 : κ ≤ 1) {C : ℝ}
    (hC : 0 < C) {M : Matrix (Word W q) Ph ℂ} (hM : ∀ p ∈ 𝒮.rounds.flatten, blankProj p.blank * M = M)
    (hM0 : M ≠ 0) {K N R : ℕ} (hkr : (𝒮.rounds.length + 1) * r ≤ R)
    (hlen : ∀ x, (nearPart pos r {x} 𝒮.rounds).length ≤ K)
    (hreg : ∀ x, #(stepRegion (nearPart pos r {x} 𝒮.rounds)) ≤ N)
    (hcl : ∀ X₀ : Finset (Site L), #X₀ ≤ 2 → ∀ z, Clusters pos C (𝒮.partialOut M X₀ z)) {i j : Fl} (hij : i ≠ j)
    (hnear : 2 * R < Site.dist (pos i) (pos j)) (z : Fl → Fin q) (a b : Fin q)
    (hu : C * N * N / (κ ^ K) ^ 2 * Real.exp ((2 * R - Site.dist (pos i) (pos j)) / C) ≤ 1 / 2) :
    |Real.log (𝒮.weight M (Function.update (Function.update z i a) j b)) -
      Real.log (𝒮.weight M (Function.update z i a)) - Real.log (𝒮.weight M (Function.update z j b)) +
      Real.log (𝒮.weight M z)| ≤
        8 * (C * N * N / (κ ^ K) ^ 2 * Real.exp ((2 * R - Site.dist (pos i) (pos j)) / C)) := by
  have hiX : pos i ∈ ({(pos i)} ∪ {(pos j)} : Finset (Site L)) := mem_union_left _ (mem_singleton_self _)
  have hjY : pos j ∈ ({(pos i)} ∪ {(pos j)} : Finset (Site L)) := mem_union_right _ (mem_singleton_self _)
  have hc2 : #({(pos i)} ∪ {(pos j)} : Finset (Site L)) ≤ 2 := card_union_le _ _
  have key := fun z' hz' => 𝒮.abs_log_weight_le (z := z) (z' := z') hκ hκ1 hC hM hM0 hkr hlen hreg hnear hz'
    (hcl _ hc2 z') hu
  have xj : ∀ z' : Fl → Fin q, stepTest (nearPart pos r {(pos i)} 𝒮.rounds) (flagWord (Function.update z' j b)) =
      stepTest (nearPart pos r {(pos i)} 𝒮.rounds) (flagWord z') := fun z' =>
    stepTest_update 𝒮 hkr (fun x hx => by rw [mem_singleton.mp hx, Site.dist_comm]; omega) z' b
  have yi : ∀ z' : Fl → Fin q, stepTest (nearPart pos r {(pos j)} 𝒮.rounds) (flagWord (Function.update z' i a)) =
      stepTest (nearPart pos r {(pos j)} 𝒮.rounds) (flagWord z') := fun z' =>
    stepTest_update 𝒮 hkr (fun x hx => by rw [mem_singleton.mp hx]; omega) z' a
  have e1 := 𝒮.partialOut_update (M := M) hiX z a
  have w00 := key z rfl
  have w10 := key (Function.update z i a) e1
  have w01 := key (Function.update z j b) (𝒮.partialOut_update hjY z b)
  have w11 := key (Function.update (Function.update z i a) j b) ((𝒮.partialOut_update hjY _ b).trans e1)
  rw [yi] at w10
  rw [xj] at w01
  rw [xj, Function.update_comm hij, yi, Function.update_comm hij.symm] at w11
  have h := abs_four_le w00 w10 w01 w11
  exact h.trans_eq (by ring)

/-- **Lemma 5 for the labels of a local instrument.** If the vectors in which the steps near at most two sites
are left out have correlations that decay with the length `C`, then the weights of the labels have local
influence, with a constant that depends only on `κ`, `C`, the number of rounds, the diameter of the steps and the
number of registers at a site. -/
theorem Instrument.exists_localInfluence.{u, v} {κ C : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hC : 0 < C) (k r N₀ : ℕ) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ {W : Type u} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {L : ℕ} [NeZero L]
      {pos : W → Site L} {Fl : Finset W} (𝒮 : Instrument W q pos Fl κ r) {Ph : Type v} [Fintype Ph]
      (M : Matrix (Word W q) Ph ℂ), 𝒮.rounds.length ≤ k → (∀ x, #{w | pos w = x} ≤ N₀) →
        (∀ p ∈ 𝒮.rounds.flatten, blankProj p.blank * M = M) → M ≠ 0 →
        (∀ X₀ : Finset (Site L), #X₀ ≤ 2 → ∀ z, Clusters pos C (𝒮.partialOut M X₀ z)) →
          LocalInfluence (fun i : Fl => pos i) Λ (𝒮.weight M) := by
  obtain ⟨R, hR⟩ : ∃ R, R = (k + 1) * r := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = N₀ * (2 * R + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = k * N := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = K * Real.log (1 / κ) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = C * N * N / (κ ^ K) ^ 2 := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = (2 * T + (8 + 4 * T) * U) * Real.exp (2 * R / C) := ⟨_, rfl⟩
  have hlog : 0 ≤ Real.log (1 / κ) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hκ).mpr hκ1)
  have hT0 : 0 ≤ T := by rw [hT]; exact mul_nonneg (Nat.cast_nonneg _) hlog
  have hκK : 0 < κ ^ K := pow_pos hκ K
  have hU0 : 0 ≤ U := by rw [hU]; positivity
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  refine ⟨T + C₁ + C, by positivity, ?_⟩
  intro W _ _ q _ L _ pos Fl 𝒮 Ph _ M hk hreg hM hM0 hcl
  have hkr : (𝒮.rounds.length + 1) * r ≤ R := hR ▸ Nat.mul_le_mul_right r (by omega)
  have hcard : ∀ x, #(univ.filter fun w => ∃ y ∈ ({x} : Finset (Site L)), Site.dist (pos w) y ≤ R) ≤ N :=
    fun x => hN ▸ card_near_le hreg x R
  have hlen : ∀ x, (nearPart pos r {x} 𝒮.rounds).length ≤ K := fun x =>
    (𝒮.goodRounds.length_near_le (R := R) ((Nat.mul_le_mul_right r (Nat.le_succ _)).trans hkr)
      (hcard x)).trans (hK ▸ Nat.mul_le_mul_right N hk)
  have hreg' : ∀ x, #(stepRegion (nearPart pos r {x} 𝒮.rounds)) ≤ N := fun x =>
    (card_le_card fun w hw => by
      obtain ⟨p, hp, hwp⟩ := mem_stepRegion.mp hw
      obtain ⟨y, hy, hd⟩ := 𝒮.goodRounds.near_region p hp w hwp
      exact mem_filter.mpr ⟨mem_univ w, y, hy, hd.trans hkr⟩).trans (hcard x)
  have hsingle : ∀ (i : Fl) (z : Fl → Fin q) (a : Fin q),
      |Real.log (𝒮.weight M (Function.update z i a)) - Real.log (𝒮.weight M z)| ≤ T := fun i z a =>
    hT ▸ 𝒮.abs_log_weight_sub_le hκ hκ1 hM hM0 hlen i z a
  refine LocalInfluence.of_exp (C := T + C₁) (c := 1 / C) (by positivity) (𝒮.weight_pos hκ hM hM0)
    (fun i z a => (hsingle i z a).trans (by linarith)) (fun i j hij z a b => ?_) (by linarith)
    (by rw [one_div_one_div]; linarith)
  have hexp : Real.exp (-(1 / C * Site.dist (pos i) (pos j))) = Real.exp (-(Site.dist (pos i) (pos j) / C)) := by
    ring_nf
  rw [hexp]
  have htriv := abs_sub_le_of_two (hsingle j (Function.update z i a) b) (hsingle j z b)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show C₁ ≤ T + C₁ by linarith) (Real.exp_pos _).le)
  have hC₁e : C₁ * Real.exp (-(Site.dist (pos i) (pos j) / C)) =
      (2 * T + (8 + 4 * T) * U) * Real.exp ((2 * R - Site.dist (pos i) (pos j)) / C) := by
    rw [hC₁, mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hC₁e]
  by_cases hnear : Site.dist (pos i) (pos j) ≤ 2 * R
  · have h1 : (1 : ℝ) ≤ Real.exp ((2 * R - Site.dist (pos i) (pos j)) / C) :=
      Real.one_le_exp (div_nonneg (by
        have : (Site.dist (pos i) (pos j) : ℝ) ≤ 2 * R := by exact_mod_cast hnear
        linarith) hC.le)
    have h2 : 0 ≤ (8 + 4 * T) * U := by positivity
    calc _ ≤ 2 * T := htriv
      _ ≤ (2 * T + (8 + 4 * T) * U) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · obtain ⟨e, he⟩ : ∃ e, e = Real.exp ((2 * R - Site.dist (pos i) (pos j)) / C) := ⟨_, rfl⟩
    have he0 : 0 < e := he ▸ Real.exp_pos _
    rw [← he]
    have hTe : 0 ≤ T * e := by positivity
    have hUe : 0 ≤ U * e := by positivity
    have hTU : 0 ≤ T * (U * e) := by positivity
    by_cases hsmall : U * e ≤ 1 / 2
    · have h3 := 𝒮.abs_mixed_le hκ hκ1 hC hM hM0 hkr hlen hreg' hcl hij (not_le.mp hnear) z a b
        (by rw [← hU, ← he]; exact hsmall)
      rw [← hU, ← he] at h3
      refine h3.trans ?_
      nlinarith
    · have h4 := not_le.mp hsmall
      refine htriv.trans ?_
      nlinarith

end Law

end LocalExpectations
