import LocalExpectations.Instrument

/-!
# The law of the labels of a local instrument (Lemma 5)

An instrument acts on a vector on the registers and on some further spins. The vector is given by a matrix `M`:
its rows are the words on the registers and its columns are the states of the other spins. The weight of the word
`z` of flags is the squared norm of the part of the output in which the flags show `z`.

**The argument.** Let `X₀` be a set of sites. The steps near `X₀` can be done after all others: a step counts as
near if it comes close to `X₀`, and the radius grows from round to round, so that a later step that meets a near
step is near as well. So the weights of the outcomes near `X₀`, given all other outcomes, are the expectations of
local operators in one vector `Φ`, in which the steps near `X₀` have not been performed.
* Every outcome of a step has probability at least `κ`. This bounds the change of a log weight.
* If `X₀` consists of two distant sites, the operators factorize, and the mixed second difference of the log
  weights is bounded by the decay of correlations in `Φ`.

The hypothesis is that these vectors `Φ` have exponentially decaying correlations (`Clusters`). For the
measurement of the paper this is Lemma 4. The conclusion `LocalInfluence` is the hypothesis of Lemma 6. This is
simpler than the comparison of prefixes in the paper, because a change of a label is not compared through the
preparation of the branch, and no local dependence of the preparation on the labels is needed.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

section Lists
variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {Fl : Finset W} {κ : ℝ}

theorem isoProd_append (l l' : List (IsoStep W q)) : isoProd (l ++ l') = isoProd l * isoProd l' := by
  induction l with
  | nil => rw [List.nil_append, isoProd, Matrix.one_mul]
  | cons p l ih => rw [List.cons_append, isoProd, isoProd, ih, Matrix.mul_assoc]

/-- The product of a list of steps that write labels. -/
def stepProd (l : List (FlagStep W q Fl κ)) : Op W q := isoProd (l.map FlagStep.toIsoStep)

theorem stepProd_nil : stepProd ([] : List (FlagStep W q Fl κ)) = 1 := rfl

theorem stepProd_cons (p : FlagStep W q Fl κ) (l : List (FlagStep W q Fl κ)) :
    stepProd (p :: l) = p.X * stepProd l := rfl

theorem stepProd_append (l l' : List (FlagStep W q Fl κ)) : stepProd (l ++ l') = stepProd l * stepProd l' := by
  rw [stepProd, List.map_append, isoProd_append]; rfl

/-- The registers on which a list of steps acts. -/
def stepRegion (l : List (FlagStep W q Fl κ)) : Finset W := univ.filter fun w => ∃ p ∈ l, w ∈ p.region

theorem mem_stepRegion {l : List (FlagStep W q Fl κ)} {w : W} : w ∈ stepRegion l ↔ ∃ p ∈ l, w ∈ p.region := by
  simp [stepRegion]

theorem supportedOn_stepProd (l : List (FlagStep W q Fl κ)) : SupportedOn (stepRegion l) (stepProd l) :=
  supportedOn_isoProd fun p hp w hw => by
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    exact mem_stepRegion.mpr ⟨p', hp', hw⟩

theorem disjoint_stepRegion {l l' : List (FlagStep W q Fl κ)}
    (h : ∀ p ∈ l, ∀ p' ∈ l', Disjoint p.region p'.region) : Disjoint (stepRegion l) (stepRegion l') :=
  disjoint_left.mpr fun w hw hw' => by
    obtain ⟨p, hp, h1⟩ := mem_stepRegion.mp hw
    obtain ⟨p', hp', h2⟩ := mem_stepRegion.mp hw'
    exact disjoint_left.mp (h p hp p' hp') h1 h2

theorem stepProd_comm {l l' : List (FlagStep W q Fl κ)}
    (h : ∀ p ∈ l, ∀ p' ∈ l', Disjoint p.region p'.region) : stepProd l * stepProd l' = stepProd l' * stepProd l :=
  (supportedOn_stepProd l).mul_comm (supportedOn_stepProd l') (disjoint_stepRegion h)

/-- The steps of one round can be divided into two groups. -/
theorem stepProd_filter {l : List (FlagStep W q Fl κ)} (h : l.Pairwise fun p p' => Disjoint p.region p'.region)
    (S : FlagStep W q Fl κ → Prop) [DecidablePred S] :
    stepProd l = stepProd (l.filter S) * stepProd (l.filter fun p => ¬ S p) := by
  induction l with
  | nil => simp [stepProd_nil]
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    by_cases hS : S p
    · rw [List.filter_cons_of_pos (by simpa using hS), List.filter_cons_of_neg (by simpa using hS), stepProd_cons,
        stepProd_cons, ih h2, Matrix.mul_assoc]
    · rw [List.filter_cons_of_neg (by simpa using hS), List.filter_cons_of_pos (by simpa using hS), stepProd_cons,
        stepProd_cons, ih h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      congr 1
      have h3 := stepProd_comm (l := [p]) (l' := l.filter S) fun p' hp' p'' hp'' => by
        rw [List.mem_singleton.mp hp']
        exact h1 p'' (List.mem_of_mem_filter hp'')
      rwa [stepProd_cons, stepProd_nil, Matrix.mul_one] at h3

/-! ### Letters -/

theorem letterProj_union (A B : Finset W) (z : Word W q) :
    (letterProj (A ∪ B) z : Op W q) = letterProj A z * letterProj B z := by
  rw [letterProj, letterProj, letterProj, diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hA : AgreeOn A i z
  · by_cases hB : AgreeOn B i z
    · have h : AgreeOn (A ∪ B) i z := fun x hx => (mem_union.mp hx).elim (hA x) (hB x)
      rw [if_pos hA, if_pos hB, if_pos h, one_mul]
    · have h : ¬ AgreeOn (A ∪ B) i z := fun h => hB fun x hx => h x (mem_union_right _ hx)
      rw [if_neg hB, if_neg h, mul_zero]
  · have h : ¬ AgreeOn (A ∪ B) i z := fun h => hA fun x hx => h x (mem_union_left _ hx)
    rw [if_neg hA, if_neg h, zero_mul]

theorem letterProj_comm (A B : Finset W) (z z' : Word W q) :
    (letterProj A z : Op W q) * letterProj B z' = letterProj B z' * letterProj A z := by
  rw [letterProj, letterProj, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

theorem letterProj_congr {A : Finset W} {z z' : Word W q} (h : ∀ w ∈ A, z w = z' w) :
    (letterProj A z : Op W q) = letterProj A z' := by
  rw [letterProj, letterProj]
  congr 1
  funext i
  exact if_congr ⟨fun h' x hx => (h' x hx).trans (h x hx), fun h' x hx => (h' x hx).trans (h x hx).symm⟩ rfl rfl

/-- A step commutes with tests of flags that it does not write. -/
theorem FlagStep.commute_letterProj (p : FlagStep W q Fl κ) {A : Finset W} (hA : A ⊆ Fl)
    (hp : Disjoint A p.digits) (z : Word W q) : Commute p.X (letterProj A z) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have h : (letterProj ∅ z : Op W q) = 1 := by
      rw [letterProj, ← diagonal_one]
      congr 1
      funext i
      exact if_pos fun x hx => absurd hx (notMem_empty x)
    rw [h]
    exact Commute.one_right _
  | insert f A hf ih =>
    rw [insert_eq, letterProj_union]
    refine Commute.mul_right (p.reads f (hA (mem_insert_self f A)) ?_ z)
      (ih (fun x hx => hA (mem_insert_of_mem hx)) (hp.mono_left (subset_insert f A)))
    exact disjoint_left.mp hp (mem_insert_self f A)

/-- The flags that a list of steps writes. -/
def stepDigits (l : List (FlagStep W q Fl κ)) : Finset W := univ.filter fun w => ∃ p ∈ l, w ∈ p.digits

theorem mem_stepDigits {l : List (FlagStep W q Fl κ)} {w : W} : w ∈ stepDigits l ↔ ∃ p ∈ l, w ∈ p.digits := by
  simp [stepDigits]

theorem stepDigits_subset (l : List (FlagStep W q Fl κ)) : stepDigits l ⊆ Fl := fun w hw => by
  obtain ⟨p, -, h⟩ := mem_stepDigits.mp hw
  exact p.digits_flags h

theorem stepDigits_cons (p : FlagStep W q Fl κ) (l : List (FlagStep W q Fl κ)) :
    stepDigits (p :: l) = p.digits ∪ stepDigits l := by
  ext w; simp [mem_stepDigits]

theorem stepProd_commute_letterProj {l : List (FlagStep W q Fl κ)} {A : Finset W} (hA : A ⊆ Fl)
    (h : ∀ p ∈ l, Disjoint A p.digits) (z : Word W q) : Commute (stepProd l) (letterProj A z) := by
  induction l with
  | nil => rw [stepProd_nil]; exact Commute.one_left _
  | cons p l ih =>
    rw [stepProd_cons]
    exact (p.commute_letterProj hA (h p List.mem_cons_self) z).mul_left
      (ih fun p' hp' => h p' (List.mem_cons_of_mem p hp'))

end Lists

/-! ### The steps near a set of sites -/

section Rounds
variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {Fl : Finset W} {κ : ℝ} {L : ℕ}
  (pos : W → Site L) (r : ℕ) (X₀ : Finset (Site L))

/-- A step comes within distance `R` of the set `X₀`. -/
def NearStep (R : ℕ) (p : FlagStep W q Fl κ) : Prop := ∃ w ∈ p.region, ∃ x ∈ X₀, Site.dist (pos w) x ≤ R

instance (R : ℕ) : DecidablePred (NearStep (q := q) (Fl := Fl) (κ := κ) pos X₀ R) := fun _ => Classical.dec _

/-- The steps near `X₀`. In the round number `t`, counted from the first one, these are the steps that come
within distance `t r`. The list has the last round first. -/
def nearPart : List (List (FlagStep W q Fl κ)) → List (FlagStep W q Fl κ)
  | [] => []
  | l :: ls => (l.filter fun p => NearStep pos X₀ ((ls.length + 1) * r) p) ++ nearPart ls

/-- The other steps. -/
def farPart : List (List (FlagStep W q Fl κ)) → List (FlagStep W q Fl κ)
  | [] => []
  | l :: ls => (l.filter fun p => ¬ NearStep pos X₀ ((ls.length + 1) * r) p) ++ farPart ls

variable {pos r X₀}

theorem nearPart_sublist : ∀ ls : List (List (FlagStep W q Fl κ)), (nearPart pos r X₀ ls).Sublist ls.flatten
  | [] => List.Sublist.slnil
  | _ :: ls => by
    rw [nearPart, List.flatten_cons]
    exact List.filter_sublist.append (nearPart_sublist ls)

theorem farPart_sublist : ∀ ls : List (List (FlagStep W q Fl κ)), (farPart pos r X₀ ls).Sublist ls.flatten
  | [] => List.Sublist.slnil
  | _ :: ls => by
    rw [farPart, List.flatten_cons]
    exact List.filter_sublist.append (farPart_sublist ls)

theorem mem_near_or_far : ∀ {ls : List (List (FlagStep W q Fl κ))} {p : FlagStep W q Fl κ}, p ∈ ls.flatten →
    p ∈ nearPart pos r X₀ ls ∨ p ∈ farPart pos r X₀ ls
  | [], p, h => by simp at h
  | l :: ls, p, h => by
    rw [List.flatten_cons, List.mem_append] at h
    rw [nearPart, farPart, List.mem_append, List.mem_append]
    rcases h with h | h
    · by_cases hp : NearStep pos X₀ ((ls.length + 1) * r) p
      · exact Or.inl (Or.inl (List.mem_filter.mpr ⟨h, by simpa using hp⟩))
      · exact Or.inr (Or.inl (List.mem_filter.mpr ⟨h, by simpa using hp⟩))
    · exact (mem_near_or_far h).imp Or.inr Or.inr

/-- The hypotheses on the rounds: disjoint regions in a round, and small regions. -/
structure GoodRounds (pos : W → Site L) (r : ℕ) (ls : List (List (FlagStep W q Fl κ))) : Prop where
  disjoint : ∀ l ∈ ls, l.Pairwise fun p p' => Disjoint p.region p'.region
  diam : ∀ l ∈ ls, ∀ p ∈ l, ∀ x ∈ p.region, ∀ y ∈ p.region, Site.dist (pos x) (pos y) ≤ r

theorem GoodRounds.tail {l : List (FlagStep W q Fl κ)} {ls : List (List (FlagStep W q Fl κ))}
    (h : GoodRounds pos r (l :: ls)) : GoodRounds pos r ls :=
  ⟨fun l' hl' => h.disjoint l' (List.mem_cons_of_mem l hl'), fun l' hl' => h.diam l' (List.mem_cons_of_mem l hl')⟩

/-- The regions of the near steps stay close to `X₀`. -/
theorem GoodRounds.near_region : ∀ {ls : List (List (FlagStep W q Fl κ))}, GoodRounds pos r ls →
    ∀ p ∈ nearPart pos r X₀ ls, ∀ w ∈ p.region, ∃ x ∈ X₀, Site.dist (pos w) x ≤ (ls.length + 1) * r
  | [], _, p, hp => by simp [nearPart] at hp
  | l :: ls, h, p, hp => fun w hw => by
    rw [nearPart, List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨hpl, hn⟩ := List.mem_filter.mp hp
      obtain ⟨w₀, hw₀, x, hx, hd⟩ : NearStep pos X₀ ((ls.length + 1) * r) p := by simpa using hn
      refine ⟨x, hx, (Site.dist_triangle _ (pos w₀) _).trans ?_⟩
      have h1 := h.diam l List.mem_cons_self p hpl w hw w₀ hw₀
      rw [List.length_cons]
      calc _ ≤ r + (ls.length + 1) * r := Nat.add_le_add h1 hd
        _ = _ := by ring
    · obtain ⟨x, hx, hd⟩ := h.tail.near_region p hp w hw
      exact ⟨x, hx, hd.trans (Nat.mul_le_mul_right r (by rw [List.length_cons]; omega))⟩

/-- A far step does not meet the near steps of the earlier rounds. -/
theorem GoodRounds.disjoint_far {l : List (FlagStep W q Fl κ)} {ls : List (List (FlagStep W q Fl κ))}
    (h : GoodRounds pos r (l :: ls)) {p p' : FlagStep W q Fl κ}
    (hp : ¬ NearStep pos X₀ ((ls.length + 1) * r) p) (hp' : p' ∈ nearPart pos r X₀ ls) :
    Disjoint p.region p'.region := disjoint_left.mpr fun w hw hw' => by
  obtain ⟨x, hx, hd⟩ := h.tail.near_region p' hp' w hw'
  exact hp ⟨w, hw, x, hx, hd⟩

/-- **The near steps can be done last.** -/
theorem GoodRounds.stepProd_eq : ∀ {ls : List (List (FlagStep W q Fl κ))}, GoodRounds pos r ls →
    stepProd ls.flatten = stepProd (nearPart pos r X₀ ls) * stepProd (farPart pos r X₀ ls)
  | [], _ => by simp [nearPart, farPart, stepProd_nil]
  | l :: ls, h => by
    have h1 := stepProd_filter (h.disjoint l List.mem_cons_self) (NearStep pos X₀ ((ls.length + 1) * r))
    have h2 := stepProd_comm (l := l.filter fun p => ¬ NearStep pos X₀ ((ls.length + 1) * r) p)
      (l' := nearPart pos r X₀ ls) fun p hp p' hp' =>
        h.disjoint_far (by simpa using (List.mem_filter.mp hp).2) hp'
    rw [List.flatten_cons, stepProd_append, h1, h.tail.stepProd_eq, nearPart, farPart, stepProd_append,
      stepProd_append]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (stepProd (l.filter _)) (stepProd (nearPart pos r X₀ ls)), h2]
    simp only [Matrix.mul_assoc]

/-- A symmetric relation between all pairs of steps holds between near and far steps. -/
theorem rel_near_far {R : FlagStep W q Fl κ → FlagStep W q Fl κ → Prop} (hR : Symmetric R) :
    ∀ {ls : List (List (FlagStep W q Fl κ))}, ls.flatten.Pairwise R →
      ∀ p ∈ nearPart pos r X₀ ls, ∀ p' ∈ farPart pos r X₀ ls, R p p'
  | [], _, p, hp => by simp [nearPart] at hp
  | l :: ls, h, p, hp => fun p' hp' => by
    rw [List.flatten_cons, List.pairwise_append] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [nearPart, List.mem_append] at hp
    rw [farPart, List.mem_append] at hp'
    rcases hp with hp | hp <;> rcases hp' with hp' | hp'
    · obtain ⟨hpl, hn⟩ := List.mem_filter.mp hp
      obtain ⟨hpl', hn'⟩ := List.mem_filter.mp hp'
      refine h1.forall hR hpl hpl' fun e => ?_
      subst e
      simp only [decide_eq_true_eq] at hn hn'
      exact hn' hn
    · exact h3 p (List.mem_of_mem_filter hp) p' ((farPart_sublist ls).subset hp')
    · exact hR (h3 p' (List.mem_of_mem_filter hp') p ((nearPart_sublist ls).subset hp))
    · exact rel_near_far hR h2 p hp p' hp'

/-- The blank registers of a near step are not used by the far steps, also not by the later ones. -/
theorem GoodRounds.fresh_near_far : ∀ {ls : List (List (FlagStep W q Fl κ))}, GoodRounds pos r ls →
    (ls.flatten.Pairwise fun p p' => Disjoint p.blank p'.region) →
      ∀ p ∈ nearPart pos r X₀ ls, ∀ p' ∈ farPart pos r X₀ ls, Disjoint p.blank p'.region
  | [], _, _, p, hp => by simp [nearPart] at hp
  | l :: ls, hg, h, p, hp => fun p' hp' => by
    rw [List.flatten_cons, List.pairwise_append] at h
    obtain ⟨-, h2, h3⟩ := h
    rw [nearPart, List.mem_append] at hp
    rw [farPart, List.mem_append] at hp'
    rcases hp with hp | hp <;> rcases hp' with hp' | hp'
    · obtain ⟨hpl, hn⟩ := List.mem_filter.mp hp
      obtain ⟨hpl', hn'⟩ := List.mem_filter.mp hp'
      refine ((hg.disjoint l List.mem_cons_self).forall (fun _ _ h => h.symm) hpl hpl' fun e => ?_).mono_left
        p.blank_subset
      subst e
      simp only [decide_eq_true_eq] at hn hn'
      exact hn' hn
    · exact h3 p (List.mem_of_mem_filter hp) p' ((farPart_sublist ls).subset hp')
    · exact (hg.disjoint_far (by simpa using (List.mem_filter.mp hp').2) hp).symm.mono_left p.blank_subset
    · exact hg.tail.fresh_near_far h2 p hp p' hp'

end Rounds

/-! ### Weights of outcomes -/

section Weights
variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {Fl : Finset W} {κ : ℝ} {Ph : Type*}
  [Fintype Ph]

/-- The squared norm of a vector on the registers and on further spins, given as a matrix. -/
def sqNorm (M : Matrix (Word W q) Ph ℂ) : ℝ := (trace (Mᴴ * M)).re

/-- The expectation of an operator on the registers, without normalization. -/
def expectOn (M : Matrix (Word W q) Ph ℂ) (A : Op W q) : ℂ := trace (Mᴴ * A * M)

theorem expectOn_mono {A B : Op W q} (h : A ≤ B) (M : Matrix (Word W q) Ph ℂ) :
    (expectOn M A).re ≤ (expectOn M B).re := by
  have h1 : (Mᴴ * (B - A) * M).PosSemidef := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same M
  have h2 := (Complex.le_def.mp h1.trace_nonneg).1
  rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Complex.sub_re, Complex.zero_re] at h2
  exact sub_nonneg.mp h2

theorem sqNorm_eq_expectOn (M : Matrix (Word W q) Ph ℂ) : sqNorm M = (expectOn M 1).re := by
  rw [sqNorm, expectOn, Matrix.mul_one]

theorem sqNorm_mul (A : Op W q) (M : Matrix (Word W q) Ph ℂ) : sqNorm (A * M) = (expectOn M (Aᴴ * A)).re := by
  rw [sqNorm, expectOn, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem sqNorm_nonneg (M : Matrix (Word W q) Ph ℂ) : 0 ≤ sqNorm M :=
  (Complex.le_def.mp (posSemidef_conjTranspose_mul_self M).trace_nonneg).1

theorem sqNorm_pos {M : Matrix (Word W q) Ph ℂ} (h : M ≠ 0) : 0 < sqNorm M := by
  refine lt_of_le_of_ne (sqNorm_nonneg M) fun h0 => h ?_
  have h1 := (posSemidef_conjTranspose_mul_self M).trace_nonneg
  have h2 : trace (Mᴴ * M) = 0 := Complex.ext h0.symm (Complex.le_def.mp h1).2.symm
  exact trace_conjTranspose_mul_self_eq_zero_iff.mp h2

theorem letterProj_le_one (A : Finset W) (z : Word W q) : (letterProj A z : Op W q) ≤ 1 := by
  rw [Matrix.le_iff, letterProj, ← diagonal_one, diagonal_sub]
  refine PosSemidef.diagonal fun i => ?_
  by_cases h : AgreeOn A i z
  · rw [if_pos h, sub_self]; exact le_rfl
  · rw [if_neg h, sub_zero]; exact zero_le_one

theorem letterProj_gram (A : Finset W) (z : Word W q) :
    (letterProj A z : Op W q)ᴴ * letterProj A z = letterProj A z := by
  rw [(letterProj_isProj A z).adj, (letterProj_isProj A z).sq]

/-- A step after a vector that is blank on its blank registers: every outcome has at least the part `κ` of the
squared norm, and at most all of it. -/
theorem FlagStep.sqNorm_bounds (p : FlagStep W q Fl κ) {M : Matrix (Word W q) Ph ℂ}
    (hM : blankProj p.blank * M = M) (z : Word W q) :
    κ * sqNorm M ≤ sqNorm (letterProj p.digits z * (p.X * M)) ∧
      sqNorm (letterProj p.digits z * (p.X * M)) ≤ sqNorm M := by
  have e : letterProj p.digits z * (p.X * M) = letterProj p.digits z * (p.X * blankProj p.blank) * M := by
    conv_lhs => rw [← hM]
    simp only [Matrix.mul_assoc]
  have eM : sqNorm M = (expectOn M (blankProj p.blank)).re := by
    rw [expectOn, Matrix.mul_assoc, hM]; rfl
  constructor
  · rw [e, sqNorm_mul, eM]
    have h := expectOn_mono (p.lower z) M
    rw [expectOn, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h
    exact h
  · rw [e, Matrix.mul_assoc, sqNorm_mul, letterProj_gram]
    refine (expectOn_mono (letterProj_le_one _ z) _).trans ?_
    rw [← sqNorm_eq_expectOn, sqNorm_mul, p.iso, eM]

theorem blankProj_mul_letterProj_mul {B : Finset W} {M : Matrix (Word W q) Ph ℂ} (hM : blankProj B * M = M)
    (A : Finset W) (z : Word W q) : blankProj B * (letterProj A z * M) = letterProj A z * M := by
  rw [← Matrix.mul_assoc, blankProj, letterProj_comm, Matrix.mul_assoc]
  exact congrArg _ hM

theorem blankProj_mul_stepProd_mul {B : Finset W} {M : Matrix (Word W q) Ph ℂ} (hM : blankProj B * M = M)
    {l : List (FlagStep W q Fl κ)} (h : ∀ p ∈ l, Disjoint B p.region) :
    blankProj B * (stepProd l * M) = stepProd l * M := by
  have h1 : Disjoint B (stepRegion l) := disjoint_left.mpr fun w hw hw' => by
    obtain ⟨p, hp, h2⟩ := mem_stepRegion.mp hw'
    exact disjoint_left.mp (h p hp) hw h2
  rw [← Matrix.mul_assoc, (supportedOn_blankProj B).mul_comm (supportedOn_stepProd l) h1, Matrix.mul_assoc, hM]

/-- **The outcomes of a list of steps.** -/
theorem sqNorm_outcome_bounds {l : List (FlagStep W q Fl κ)} (hκ : 0 ≤ κ)
    (hf : l.Pairwise fun p p' => Disjoint p.blank p'.region)
    (hd : l.Pairwise fun p p' => Disjoint p.digits p'.digits) {M : Matrix (Word W q) Ph ℂ}
    (hM : ∀ p ∈ l, blankProj p.blank * M = M) (z : Word W q) :
    κ ^ l.length * sqNorm M ≤ sqNorm (letterProj (stepDigits l) z * (stepProd l * M)) ∧
      sqNorm (letterProj (stepDigits l) z * (stepProd l * M)) ≤ sqNorm M := by
  induction l with
  | nil =>
    have h : (letterProj (stepDigits ([] : List (FlagStep W q Fl κ))) z : Op W q) = 1 := by
      rw [letterProj, ← diagonal_one]
      congr 1
      funext i
      exact if_pos fun x hx => by simp [mem_stepDigits] at hx
    rw [h, stepProd_nil, Matrix.one_mul, Matrix.one_mul]
    simp
  | cons p l ih =>
    obtain ⟨hf1, hf2⟩ := List.pairwise_cons.mp hf
    obtain ⟨hd1, hd2⟩ := List.pairwise_cons.mp hd
    obtain ⟨h1, h2⟩ := ih hf2 hd2 fun p' hp' => hM p' (List.mem_cons_of_mem p hp')
    set Ψ := letterProj (stepDigits l) z * (stepProd l * M) with hΨ
    have hb : blankProj p.blank * Ψ = Ψ :=
      blankProj_mul_letterProj_mul (blankProj_mul_stepProd_mul (hM p List.mem_cons_self) hf1) _ z
    have hdis : Disjoint (stepDigits l) p.digits := disjoint_left.mpr fun w hw hw' => by
      obtain ⟨p', hp', h3⟩ := mem_stepDigits.mp hw
      exact disjoint_left.mp (hd1 p' hp') hw' h3
    have hc := (p.commute_letterProj (stepDigits_subset l) hdis z).eq
    have e : letterProj (stepDigits (p :: l)) z * (stepProd (p :: l) * M) =
        letterProj p.digits z * (p.X * Ψ) := by
      rw [stepDigits_cons, letterProj_union, stepProd_cons, hΨ]
      calc letterProj p.digits z * letterProj (stepDigits l) z * (p.X * stepProd l * M)
          = letterProj p.digits z * (letterProj (stepDigits l) z * p.X * (stepProd l * M)) := by
            simp only [Matrix.mul_assoc]
        _ = letterProj p.digits z * (p.X * (letterProj (stepDigits l) z * (stepProd l * M))) := by
            rw [← hc]; simp only [Matrix.mul_assoc]
    obtain ⟨h3, h4⟩ := p.sqNorm_bounds hb z
    rw [e]
    refine ⟨?_, h4.trans h2⟩
    calc κ ^ (p :: l).length * sqNorm M = κ * (κ ^ l.length * sqNorm M) := by
          rw [List.length_cons, pow_succ]; ring
      _ ≤ κ * sqNorm Ψ := mul_le_mul_of_nonneg_left h1 hκ
      _ ≤ _ := h3

end Weights

end LocalExpectations
