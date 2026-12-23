import GibbsDepth.LegWords
import GibbsDepth.ThermalList
import GibbsDepth.StepWords
import GibbsDepth.LegPieces
import GibbsDepth.OperatorBlocks

/-!
# The thermal corrections as sums over words (P1e), first part

`corr j Z` of `ThermalList.lean` is `N⁻¹ V_old⁻¹ V_new N` with the old steps `N` after `Z`. Its change is
`N⁻¹ V_old⁻¹ (V_new - V_old) N` (`Scales.corr_op_sub_one`). The old step of `Z` may be computed with the terms that both
regions contain (`commonTerms`), the new one with all terms of the new region; these two families of terms agree near `Z`
(`Scales.oldFamily_eq_newFamily`), so by the locality of the legs only long legs see the difference.

* `prod_range_sub_prod_range`: the telescoping of a difference of ordered products.
* `Scales.stepFamily`, `Scales.oldFamily`, `Scales.newFamily`: the families of terms of the steps, on the labels
  `torusLabels L r₀`; `Scales.gen_eq_stepFamily`, `Scales.gen_eq_oldFamily`, `Scales.gen_succ_eq_newFamily`.
* `TermLabels.legBound_subset_thicken`: on the torus, the bound of a leg with `k` full steps and `n` residual events lies in
  the ball of radius `F r₀ (k + 1) + (2 F + 1) r₀ n` about the slope (`F` stages of the product formula).
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

/-! ### Telescoping -/

/-- **Telescoping** of a difference of two ordered products: the factors before the place `k` are those of `g`, the
factors after it those of `f`. -/
theorem prod_range_sub_prod_range {R : Type*} [Ring R] (f g : ℕ → R) (n : ℕ) :
    ((List.range n).map f).prod - ((List.range n).map g).prod =
      ∑ k ∈ range n, ((List.range k).map g).prod * (f k - g k) * (((List.range n).drop (k + 1)).map f).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : ∀ k ∈ range n, (((List.range (n + 1)).drop (k + 1)).map f).prod =
        (((List.range n).drop (k + 1)).map f).prod * f n := by
      intro k hk
      rw [List.range_succ, List.drop_append_of_le_length (by simpa using (mem_range.mp hk)), List.map_append,
        List.prod_append, List.map_singleton, List.prod_singleton]
    have hn : (((List.range (n + 1)).drop (n + 1)).map f).prod = 1 := by
      rw [List.drop_eq_nil_of_le (by simp)]; rfl
    rw [sum_range_succ, hn, mul_one, sum_congr rfl fun k hk => by rw [hs k hk, ← mul_assoc], ← sum_mul, ← ih]
    rw [List.range_succ, List.map_append, List.map_append, List.prod_append, List.prod_append, List.map_singleton,
      List.map_singleton, List.prod_singleton, List.prod_singleton]
    noncomm_ring

/-! ### The bound of a leg on the torus -/

namespace TermLabels

open Leg

variable {L r₀ : ℕ} [NeZero L] (kS : ℕ) (Z : Finset (Site L))

/-- The radius added by one residual event: the cone of its support has diameter at most `(2 F + 1) r₀`. -/
theorem reach_supp_subset_thicken {i : Finset (Site L)} {B : Finset (Site L)} {ρ : ℕ} (hB : B ⊆ thicken Z ρ)
    (hd : ¬ Disjoint ((torusLabels L r₀).reach (suzuki (numColors r₀) kS) ((torusLabels L r₀).supp i)) B) :
    (torusLabels L r₀).reach (suzuki (numColors r₀) kS) ((torusLabels L r₀).supp i) ⊆
      thicken Z (ρ + (2 * (suzuki (numColors r₀) kS).length + 1) * r₀) := by
  obtain ⟨x, hxR, hxB⟩ := not_disjoint_iff.mp hd
  have hR := torusLabels.reach_subset (L := L) (suzuki (numColors r₀) kS) ((torusLabels L r₀).supp i)
  obtain ⟨s', hs', hxs'⟩ := mem_thicken.mp (hR hxR)
  obtain ⟨z, hz, hxz⟩ := mem_thicken.mp (hB hxB)
  intro y hy
  obtain ⟨s, hs, hys⟩ := mem_thicken.mp (hR hy)
  have hss' := torusLabels.diamLE_supp i s hs s' hs'
  refine mem_thicken.mpr ⟨z, hz, ?_⟩
  have h1 := Site.dist_triangle y s z
  have h2 := Site.dist_triangle s s' z
  have h3 := Site.dist_triangle s' x z
  have h4 := Site.dist_comm s' x
  have e : (2 * (suzuki (numColors r₀) kS).length + 1) * r₀ =
      (suzuki (numColors r₀) kS).length * r₀ + r₀ + (suzuki (numColors r₀) kS).length * r₀ := by ring
  omega

theorem evBound_subset {B B' : Finset (Site L)} {ρ : ℕ} {e : Ev (Finset (Site L))} (hB : B ⊆ thicken Z ρ)
    (h : (torusLabels L r₀).evBound kS (some B) e = some B') :
    B' ⊆ thicken Z (ρ + if e.isLeft then (2 * (suzuki (numColors r₀) kS).length + 1) * r₀ else 0) := by
  rcases e with ⟨i, m⟩ | m
  · by_cases hd : Disjoint ((torusLabels L r₀).reach (suzuki (numColors r₀) kS) ((torusLabels L r₀).supp i)) B
    · simp [evBound, hd] at h
    · simp only [evBound, hd, if_false, Option.some.injEq] at h
      rw [← h]
      simp only [Sum.isLeft_inl, if_true]
      exact union_subset (hB.trans (thicken_mono Subset.rfl (Nat.le_add_right _ _)))
        (reach_supp_subset_thicken kS Z hB hd)
  · simp only [evBound, Option.some.injEq] at h
    rw [← h]
    simpa using hB

theorem foldl_evBound_subset {d : List (Ev (Finset (Site L)))} :
    ∀ {B B' : Finset (Site L)} {ρ : ℕ}, B ⊆ thicken Z ρ →
      d.foldl ((torusLabels L r₀).evBound kS) (some B) = some B' →
      B' ⊆ thicken Z (ρ + (2 * (suzuki (numColors r₀) kS).length + 1) * r₀ * (d.filter Sum.isLeft).length) := by
  induction d with
  | nil =>
    intro B B' ρ hB h
    simp only [List.foldl_nil, Option.some.injEq] at h
    rw [← h]; simpa using hB
  | cons e d ih =>
    intro B B' ρ hB h
    rw [List.foldl_cons] at h
    cases h₁ : (torusLabels L r₀).evBound kS (some B) e with
    | none => rw [h₁, foldl_evBound_none] at h; exact absurd h (by simp)
    | some B₁ =>
      rw [h₁] at h
      have h2 := ih (evBound_subset kS Z hB h₁) h
      refine h2.trans (thicken_mono Subset.rfl (le_of_eq ?_))
      rcases e with _ | _ <;> simp <;> ring

theorem ivBound_subset {c : List (Ev (Finset (Site L)))} {B B' : Finset (Site L)} {ρ : ℕ} (hB : B ⊆ thicken Z ρ)
    (h : (torusLabels L r₀).ivBound kS (some B) c = some B') :
    B' ⊆ thicken Z (ρ + (2 * (suzuki (numColors r₀) kS).length + 1) * r₀ * (c.filter Sum.isLeft).length) := by
  have h1 := foldl_evBound_subset kS Z hB h
  rwa [List.filter_reverse, List.length_reverse] at h1

theorem foldl_full_subset : ∀ (cl : List (List (Ev (Finset (Site L))))) {B B' : Finset (Site L)} {ρ : ℕ},
    B ⊆ thicken Z ρ →
    cl.foldl (fun oB c => (torusLabels L r₀).ivBound kS (oB.map ((torusLabels L r₀).reach (suzuki (numColors r₀) kS))) c)
      (some B) = some B' →
    B' ⊆ thicken Z (ρ + cl.length * ((suzuki (numColors r₀) kS).length * r₀) +
      (2 * (suzuki (numColors r₀) kS).length + 1) * r₀ * (cl.map fun c => (c.filter Sum.isLeft).length).sum) := by
  intro cl
  induction cl with
  | nil =>
    intro B B' ρ hB h
    simp only [List.foldl_nil, Option.some.injEq] at h
    rw [← h]; simpa using hB
  | cons c cl ih =>
    intro B B' ρ hB h
    rw [List.foldl_cons, Option.map_some] at h
    cases h₁ : (torusLabels L r₀).ivBound kS (some ((torusLabels L r₀).reach (suzuki (numColors r₀) kS) B)) c with
    | none => rw [h₁, foldl_full_none] at h; exact absurd h (by simp)
    | some B₁ =>
      rw [h₁] at h
      have hR : (torusLabels L r₀).reach (suzuki (numColors r₀) kS) B ⊆
          thicken Z (ρ + (suzuki (numColors r₀) kS).length * r₀) :=
        (torusLabels.reach_subset _ B).trans ((thicken_mono hB le_rfl).trans (thicken_thicken_subset Z _ _))
      have h2 := ih (ivBound_subset kS Z hR h₁) h
      refine h2.trans (thicken_mono Subset.rfl (le_of_eq ?_))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      push_cast
      ring

/-- **The bound of a leg on the torus.** A leg with `k` full steps and `n` residual events lives in the ball of radius
`F r₀ (k + 1) + (2 F + 1) r₀ n` about the slope, `F` the number of stages of the product formula. -/
theorem legBound_subset_thicken {k : ℕ} {ω : LegData (Finset (Site L)) k} {B : Finset (Site L)}
    (h : (torusLabels L r₀).legBound kS Z ω = some B) :
    B ⊆ thicken Z ((k + 1) * ((suzuki (numColors r₀) kS).length * r₀) +
      (2 * (suzuki (numColors r₀) kS).length + 1) * r₀ * legRes ω) := by
  rw [legBound] at h
  cases h₀ : (torusLabels L r₀).ivBound kS (some ((torusLabels L r₀).reach (suzuki (numColors r₀) kS) Z)) ω.2.1 with
  | none => rw [h₀, foldl_full_none] at h; exact absurd h (by simp)
  | some B₀ =>
    rw [h₀] at h
    have h1 := ivBound_subset kS Z (torusLabels.reach_subset _ Z) h₀
    have h2 := foldl_full_subset kS Z _ h1 h
    refine h2.trans (thicken_mono Subset.rfl (le_of_eq ?_))
    rw [List.length_ofFn, legRes, List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    ring

end TermLabels

/-! ### Supports of the letters -/

section PartSupport
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {S : Finset V} {D : ℕ → Op V q}

theorem supportedOn_propPart (hD : ∀ n, SupportedOn S (D n)) : ∀ i, SupportedOn S (propPart D i)
  | 0 => by rw [propPart_zero]; exact SupportedOn.one S
  | s + 1 => by
    rw [propPart_succ]
    exact (SupportedOn.sum fun n hn => (supportedOn_propPart hD (s - n)).mul (hD n)).smul _

theorem supportedOn_invPart (hD : ∀ n, SupportedOn S (D n)) : ∀ i, SupportedOn S (invPart D i)
  | 0 => by rw [invPart_zero]; exact SupportedOn.one S
  | s + 1 => by
    rw [invPart_succ]
    exact ((SupportedOn.sum fun n hn => (hD n).mul (supportedOn_invPart hD (s - n))).smul _).neg

theorem supportedOn_remPart (hD : ∀ n, SupportedOn S (D n)) (N i : ℕ) : SupportedOn S (remPart D N i) := by
  unfold remPart
  split_ifs
  · exact supportedOn_zero S
  · exact SupportedOn.sum fun j _ => (supportedOn_propPart hD j).mul (hD _)

theorem supportedOn_defectPart (hD : ∀ n, SupportedOn S (D n)) (N i : ℕ) : SupportedOn S (defectPart D N i) := by
  unfold defectPart
  split_ifs
  · exact supportedOn_zero S
  · refine (SupportedOn.sum fun j _ => ?_).neg
    split_ifs
    · exact (supportedOn_propPart hD j).mul (supportedOn_invPart hD _)
    · exact supportedOn_zero S

end PartSupport

namespace TermLabels
open Leg

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q Λ : ℕ} {G : TermLabels V ι Λ}
  {h : ι → Op V q} {b : ℝ} {kS : ℕ} {Z : Finset V} {P : Op V q} {ν : ℝ → ℂ} {a : ℝ}

/-- A leg lives on its bound. -/
theorem Terms.supportedOn_stepLeg (hh : G.Terms h b) (hPZ : SupportedOn Z P) {p : Atom ι} {B : Finset V}
    (hp : G.legBound kS Z p.2.2 = some B) : SupportedOn B (G.stepLeg h kS Z P ν a p) :=
  (hh.supportedOn_legOp hPZ hp _).smul _

theorem Terms.stepLeg_eq_zero (hh : G.Terms h b) (hPZ : SupportedOn Z P) {p : Atom ι}
    (hp : G.legBound kS Z p.2.2 = none) : G.stepLeg h kS Z P ν a p = 0 := by
  rw [stepLeg, hh.legOp_eq_zero hPZ hp, smul_zero]

/-- **The main coefficients live on the cone of `K₀ + 1` frame steps.** -/
theorem Terms.supportedOn_Dmain (hh : G.Terms h b) (hPZ : SupportedOn Z P) (c : Cuts) (n : ℕ) :
    SupportedOn ((G.reach (suzuki Λ kS))^[c.K₀ + 1] Z) (G.Dmain h kS Z P ν a c n) := by
  refine SupportedOn.sum fun p hp => ?_
  have hm := mem_mainLegs.mp (mem_filter.mp hp).1
  have hb := legBound_of_isRight (G := G) (kS := kS) (Z := Z) p.2.2
    (fun e he => by
      have := hm.2.2.2.1 e he
      rcases e with e | e
      · exact absurd this (by simp [IsMainEv])
      · rfl)
    (fun j e he => by
      have := hm.2.2.2.2 j e he
      rcases e with e | e
      · exact absurd this (by simp [IsMainEv])
      · rfl)
  have hk : p.2.1 ≤ c.K₀ := hm.1
  exact (hh.supportedOn_stepLeg hPZ hb).mono (G.iterate_reach_mono _ (by omega) Z)

/-- **The support of a letter**: the main cone and the bound of its leg (a letter whose leg is not linked vanishes). -/
theorem Terms.supportedOn_glOp (hh : G.Terms h b) (hPZ : SupportedOn Z P) (c : Cuts) (x : GLetter ι) {B : Finset V}
    (hB : (G.reach (suzuki Λ kS))^[c.K₀ + 1] Z ⊆ B)
    (hleg : ∀ y : ℕ × Atom ι × ℕ × List ℕ, x = Sum.inl y → ∀ B', G.legBound kS Z y.2.1.2.2 = some B' → B' ⊆ B) :
    SupportedOn B (G.glOp h kS Z P ν a c x) := by
  have hD : ∀ n, SupportedOn B (G.Dmain h kS Z P ν a c n) := fun n => (hh.supportedOn_Dmain hPZ c n).mono hB
  rcases x with y | y
  · simp only [glOp, StepWords.letterOp]
    split_ifs
    · cases hp : G.legBound kS Z y.2.1.2.2 with
      | none => rw [hh.stepLeg_eq_zero hPZ hp, mul_zero, zero_mul, zero_mul]; exact supportedOn_zero B
      | some B' =>
        exact (((supportedOn_propPart hD _).mul ((hh.supportedOn_stepLeg hPZ hp).mono (hleg y rfl B' hp))).mul
          (supportedOn_invPart hD _)).mul (SupportedOn.list_prod fun A hA => by
            obtain ⟨k, -, rfl⟩ := List.mem_map.mp hA; exact supportedOn_defectPart hD _ _)
    · exact supportedOn_zero B
  · simp only [glOp, StepWords.letterOp]
    split_ifs
    · exact ((supportedOn_remPart hD _ _).mul (supportedOn_invPart hD _)).mul (SupportedOn.list_prod fun A hA => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hA; exact supportedOn_defectPart hD _ _)
    · exact supportedOn_zero B

end TermLabels

/-! ### Conjugation by the factors of a cone -/

section Dress
variable {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- Removing positions outside the cone does not change the cone. -/
theorem reached_filter (S : ι → Finset V) (D : ι → Prop) [DecidablePred D] (p : ι → Prop) [DecidablePred p] :
    ∀ (l : List ι) (Z : Finset V), (∀ x ∈ reached S D l Z, p x) → reached S D (l.filter p) Z = reached S D l Z
  | [], _, _ => rfl
  | i :: l, Z, h => by
    by_cases hc : D i ∨ ¬ Disjoint (S i) Z
    · rw [reached_cons_of_pos hc] at h ⊢
      have hp : p i := h i List.mem_cons_self
      rw [List.filter_cons_of_pos (by simpa using hp), reached_cons_of_pos hc,
        reached_filter S D p l (Z ∪ S i) fun x hx => h x (List.mem_cons_of_mem i hx)]
    · rw [reached_cons_of_neg hc] at h ⊢
      by_cases hp : p i
      · rw [List.filter_cons_of_pos (by simpa using hp), reached_cons_of_neg hc, reached_filter S D p l Z h]
      · rw [List.filter_cons_of_neg (by simpa using hp), reached_filter S D p l Z h]

theorem prod_reverse_mul_prod {f g : ι → Op V q} :
    ∀ {l : List ι}, (∀ x ∈ l, g x * f x = 1) → (l.reverse.map g).prod * (l.map f).prod = 1
  | [], _ => by simp
  | i :: l, h => by
    have ih := prod_reverse_mul_prod (f := f) (g := g) (l := l) fun x hx => h x (List.mem_cons_of_mem i hx)
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    calc (l.reverse.map g).prod * g i * (f i * (l.map f).prod)
        = (l.reverse.map g).prod * (g i * f i) * (l.map f).prod := by noncomm_ring
      _ = 1 := by rw [h i List.mem_cons_self, mul_one, ih]

theorem prod_mul_prod_reverse {f g : ι → Op V q} :
    ∀ {l : List ι}, (∀ x ∈ l, f x * g x = 1) → (l.map f).prod * (l.reverse.map g).prod = 1
  | [], _ => by simp
  | i :: l, h => by
    have ih := prod_mul_prod_reverse (f := f) (g := g) (l := l) fun x hx => h x (List.mem_cons_of_mem i hx)
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    calc f i * (l.map f).prod * ((l.reverse.map g).prod * g i)
        = f i * ((l.map f).prod * (l.reverse.map g).prod) * g i := by noncomm_ring
      _ = 1 := by rw [ih, mul_one, h i List.mem_cons_self]

/-- **Conjugation by an ordered product of invertible local factors** only needs the factors of the cone of the
conjugated operator. -/
theorem conj_eq_conj_reached {S : ι → Finset V} {f g : ι → Op V q} {l : List ι}
    (hf : ∀ x ∈ l, SupportedOn (S x) (f x)) (hfg : ∀ x ∈ l, f x * g x = 1) (hgf : ∀ x ∈ l, g x * f x = 1)
    {W : Finset V} {X : Op V q} (hX : SupportedOn W X) :
    (l.reverse.map g).prod * X * (l.map f).prod =
      ((reached S (fun _ => False) l W).reverse.map g).prod * X *
        ((reached S (fun _ => False) l W).map f).prod := by
  set D : ι → Prop := fun _ => False
  set A := ((unreached S D l W).map f).prod
  set Bm := ((reached S D l W).map f).prod
  set Ai := ((unreached S D l W).reverse.map g).prod
  set Bi := ((reached S D l W).reverse.map g).prod
  have hu : ∀ x ∈ unreached S D l W, x ∈ l := fun x hx => (unreached_sublist S D l W).subset hx
  have hr : ∀ x ∈ reached S D l W, x ∈ l := fun x hx => (reached_sublist S D l W).subset hx
  have hAiA : Ai * A = 1 := prod_reverse_mul_prod fun x hx => hgf x (hu x hx)
  have hBiB : Bi * Bm = 1 := prod_reverse_mul_prod fun x hx => hgf x (hr x hx)
  have hBBi : Bm * Bi = 1 := prod_mul_prod_reverse fun x hx => hfg x (hr x hx)
  have hprod : (l.map f).prod = A * Bm := OperatorBlocks.prod_eq_unreached_mul_reached D hf W
  have hinv : (l.reverse.map g).prod = Bi * Ai := by
    have h1 : (l.reverse.map g).prod * (l.map f).prod = 1 := prod_reverse_mul_prod hgf
    have h2 : (A * Bm) * (Bi * Ai) = 1 := by
      have hAAi : A * Ai = 1 := prod_mul_prod_reverse fun x hx => hfg x (hu x hx)
      rw [mul_assoc, ← mul_assoc Bm, hBBi, one_mul, hAAi]
    calc (l.reverse.map g).prod = (l.reverse.map g).prod * ((A * Bm) * (Bi * Ai)) := by rw [h2, mul_one]
      _ = ((l.reverse.map g).prod * (l.map f).prod) * (Bi * Ai) := by rw [hprod]; noncomm_ring
      _ = Bi * Ai := by rw [h1, one_mul]
  have hXA : X * A = A * X := by
    have h := OperatorBlocks.mul_prod_eq D hf hX
    rw [hprod] at h
    have h' : X * A * Bm = A * X * Bm := by rw [mul_assoc, h, mul_assoc]
    calc X * A = X * A * Bm * Bi := by rw [mul_assoc (X * A), hBBi, mul_one]
      _ = A * X * Bm * Bi := by rw [h']
      _ = A * X := by rw [mul_assoc (A * X), hBBi, mul_one]
  rw [hinv, hprod]
  calc Bi * Ai * X * (A * Bm) = Bi * Ai * (X * A) * Bm := by noncomm_ring
    _ = Bi * (Ai * A) * X * Bm := by rw [hXA]; noncomm_ring
    _ = Bi * X * Bm := by rw [hAiA, mul_one]

/-- **Conjugation by the factors of a filtered list**: if the filter keeps the whole cone, nothing changes. -/
theorem conj_eq_conj_filter {S : ι → Finset V} {f g : ι → Op V q} {l : List ι}
    (hf : ∀ x ∈ l, SupportedOn (S x) (f x)) (hfg : ∀ x ∈ l, f x * g x = 1) (hgf : ∀ x ∈ l, g x * f x = 1)
    {W : Finset V} {X : Op V q} (hX : SupportedOn W X) (p : ι → Prop) [DecidablePred p]
    (hp : ∀ x ∈ reached S (fun _ => False) l W, p x) :
    (l.reverse.map g).prod * X * (l.map f).prod =
      ((l.filter p).reverse.map g).prod * X * ((l.filter p).map f).prod := by
  have hsub : ∀ x ∈ l.filter p, x ∈ l := fun x hx => (List.mem_filter.mp hx).1
  rw [conj_eq_conj_reached hf hfg hgf hX,
    conj_eq_conj_reached (fun x hx => hf x (hsub x hx)) (fun x hx => hfg x (hsub x hx))
      (fun x hx => hgf x (hsub x hx)) hX, reached_filter S _ p l W hp]

/-- A term and the list after it form a sublist. -/
theorem cons_after_sublist {ι : Type*} [DecidableEq ι] {Z : ι} : ∀ {l : List ι}, Z ∈ l →
    (Z :: Restoration.after l Z).Sublist l
  | [], h => absurd h (by simp)
  | Y :: l, h => by
    by_cases hY : Y = Z
    · subst hY; rw [Restoration.after_cons_self]
    · rw [Restoration.after_cons_of_ne l hY]
      exact (cons_after_sublist ((List.mem_cons.mp h).resolve_left (Ne.symm hY))).cons Y

end Dress

/-! ### The change of a correction -/

namespace Scales

variable {L r₀ : ℕ} (G : Scales L r₀) [NeZero L] {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b) {ν : ℝ → ℂ}
  (hν : RapidKernel ν)

/-- **The change of a correction**: `N⁻¹ V_old⁻¹ (V_new - V_old) N`. -/
theorem corr_op_sub_one (j : ℕ) (Z : Finset (Site L)) :
    (G.corr H hν j Z).op - 1 = ginv ((Restoration.after (G.late j) Z).map (G.stepGate H hν j)) *
      ((G.stepGate H hν j Z).inv * ((G.stepGate H hν (j + 1) Z).op - (G.stepGate H hν j Z).op)) *
        gprod ((Restoration.after (G.late j) Z).map (G.stepGate H hν j)) := by
  set l := (Restoration.after (G.late j) Z).map (G.stepGate H hν j)
  have h1 : (G.corr H hν j Z).op = ginv l * ((G.stepGate H hν j Z).inv * (G.stepGate H hν (j + 1) Z).op) *
      gprod l := rfl
  have h2 : ginv l * gprod l = 1 := ginv_mul_gprod l
  have h3 : (G.stepGate H hν j Z).inv * (G.stepGate H hν j Z).op = 1 := (G.stepGate H hν j Z).inv_op
  rw [h1, mul_sub, h3]
  calc ginv l * ((G.stepGate H hν j Z).inv * (G.stepGate H hν (j + 1) Z).op) * gprod l - 1
      = ginv l * ((G.stepGate H hν j Z).inv * (G.stepGate H hν (j + 1) Z).op) * gprod l - ginv l * gprod l := by
        rw [h2]
    _ = ginv l * ((G.stepGate H hν j Z).inv * (G.stepGate H hν (j + 1) Z).op - 1) * gprod l := by noncomm_ring

/-! ### The families of terms of the steps -/

/-- The terms of the step of `Y` at level `j`, as a family on the labels `torusLabels L r₀`. -/
def stepFamily (j : ℕ) (Y : Finset (Site L)) : Finset (Site L) → Op (Site L) q :=
  fun Y' => if Y' ∈ G.present Y ∧ Y' ⊆ G.region j Y then H.term Y' else 0

/-- The terms of the old step of `Z` that matter: those that both regions contain. -/
def oldFamily (j : ℕ) (Z : Finset (Site L)) : Finset (Site L) → Op (Site L) q :=
  fun Y' => if Y' ∈ G.commonTerms j Z then H.term Y' else 0

/-- The terms of the new step of `Z`. -/
def newFamily (j : ℕ) (Z : Finset (Site L)) : Finset (Site L) → Op (Site L) q := G.stepFamily H (j + 1) Z

theorem terms_stepFamily (j : ℕ) (Y : Finset (Site L)) : (torusLabels L r₀).Terms (G.stepFamily H j Y) b :=
  torusLabels.terms H _

theorem terms_oldFamily (j : ℕ) (Z : Finset (Site L)) : (torusLabels L r₀).Terms (G.oldFamily H j Z) b :=
  torusLabels.terms H _

theorem terms_newFamily (j : ℕ) (Z : Finset (Site L)) : (torusLabels L r₀).Terms (G.newFamily H j Z) b :=
  torusLabels.terms H _

theorem sum_stepFamily (j : ℕ) (Y : Finset (Site L)) : ∑ Y', G.stepFamily H j Y Y' = G.ham H j Y := by
  calc ∑ Y', G.stepFamily H j Y Y' = ∑ Y' ∈ G.present Y, G.stepFamily H j Y Y' :=
        (sum_subset (subset_univ _) fun Y' _ hY' => by simp [stepFamily, hY']).symm
    _ = ∑ Y' ∈ G.present Y, if Y' ⊆ G.region j Y then H.term Y' else 0 :=
        sum_congr rfl fun Y' hY' => by simp [stepFamily, hY']
    _ = G.ham H j Y := by rw [ham, sum_filter]

theorem sum_oldFamily (j : ℕ) (Z : Finset (Site L)) :
    ∑ Y', G.oldFamily H j Z Y' = ∑ Y ∈ G.commonTerms j Z, H.term Y := by
  change ∑ Y' ∈ univ, (if Y' ∈ G.commonTerms j Z then H.term Y' else 0) = _
  rw [sum_ite_mem, univ_inter]

/-- The generator of an old step, from its family. -/
theorem gen_eq_stepFamily (j : ℕ) (Y : Finset (Site L)) :
    G.gen H ν j Y = stepGen ν (∑ Y', G.stepFamily H j Y Y') (H.term Y) := by
  rw [sum_stepFamily]; rfl

/-- The generator of the new step of `Z`, from its family. -/
theorem gen_succ_eq_newFamily (j : ℕ) (Z : Finset (Site L)) :
    G.gen H ν (j + 1) Z = stepGen ν (∑ Y', G.newFamily H j Z Y') (H.term Z) :=
  G.gen_eq_stepFamily H (j + 1) Z

/-- The generator of the old step of `Z` may be computed with the common terms. -/
theorem gen_eq_oldFamily {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) :
    G.gen H ν j Z = stepGen ν (∑ Y', G.oldFamily H j Z Y') (H.term Z) := by
  funext w
  rw [sum_oldFamily]
  have e : ∀ t, evo (G.ham H j Z + (w : ℂ) • H.term Z) t (H.term Z) =
      evo (∑ Y ∈ G.commonTerms j Z, H.term Y + (w : ℂ) • H.term Z) t (H.term Z) := fun t =>
    G.evo_pathHam_eq H hZ w t
  change flowGen ν (G.ham H j Z + (w : ℂ) • H.term Z) (H.term Z) = _
  simp only [stepGen, flowGen, timeInt, e]

/-- **The old and the new family agree near the slope**: on all labels whose support lies within the distance
`d = ⌊r_j / (200 (r₀ + 1))⌋ r₀` of `Z`. -/
theorem oldFamily_eq_newFamily {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) {Y : Finset (Site L)}
    (hY : (torusLabels L r₀).supp Y ⊆ thicken Z (G.len j / (200 * (r₀ + 1)) * r₀)) :
    G.oldFamily H j Z Y = G.newFamily H j Z Y := by
  by_cases h0 : H.term Y = 0
  · simp [oldFamily, newFamily, stepFamily, h0]
  have hd := H.range Y h0
  rw [torusLabels.supp_eq hd] at hY
  by_cases hc : Y ∈ G.commonTerms j Z
  · have hc' := mem_filter.mp hc
    simp [oldFamily, newFamily, stepFamily, hc, hc'.1, hc'.2.1]
  · simp only [oldFamily, newFamily, stepFamily, if_neg hc]
    split_ifs with h1
    · exfalso
      have hne : Y.Nonempty := by
        by_contra hne
        rw [not_nonempty_iff_eq_empty] at hne
        subst hne
        exact hc (mem_filter.mpr ⟨h1.1, empty_subset _, empty_subset _⟩)
      obtain ⟨y, hy⟩ := hne
      obtain ⟨x, hx, hxy⟩ := mem_thicken.mp (hY hy)
      have := G.lt_dist_of_notMem H hZ h1.1 h1.2 hc h0 hx hy
      rw [Site.dist_comm] at hxy
      omega
    · rfl

/-- **Only long legs see the difference of the old and the new step.** A leg whose bound radius
`F r₀ (k + 1) + (2 F + 1) r₀ n` is at most `d = ⌊r_j / (200 (r₀ + 1))⌋ r₀` has the same operator for both. -/
theorem legOp_old_eq_new {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) (kS : ℕ) {k : ℕ}
    (ω : LegData (Finset (Site L)) k)
    (hrad : (k + 1) * ((suzuki (numColors r₀) kS).length * r₀) +
      (2 * (suzuki (numColors r₀) kS).length + 1) * r₀ * Leg.legRes ω ≤ G.len j / (200 * (r₀ + 1)) * r₀)
    (w u : ℝ) : (torusLabels L r₀).legOp (G.oldFamily H j Z) kS Z (H.term Z) w u ω =
      (torusLabels L r₀).legOp (G.newFamily H j Z) kS Z (H.term Z) w u ω := by
  cases hω : (torusLabels L r₀).legBound kS Z ω with
  | none =>
    rw [(G.terms_oldFamily H j Z).legOp_eq_zero (H.support Z) hω u,
      (G.terms_newFamily H j Z).legOp_eq_zero (H.support Z) hω u]
  | some B =>
    have hB := (TermLabels.legBound_subset_thicken kS Z hω).trans (thicken_mono Subset.rfl hrad)
    exact (G.terms_oldFamily H j Z).legOp_congr (G.terms_newFamily H j Z) (H.support Z) hω
      (fun Y hY => G.oldFamily_eq_newFamily H hZ (hY.trans hB)) u

/-! ### The configurations of a correction (GW1)

The correction is `N⁻¹ V_old⁻¹ V_new N`. All steps are cut into `B` bins (`prop_one_eq_bins`), and every bin is
`Y U` with the dense truncated main propagator `U = U(1 / B)` and the propagator `Y` of the letters
(`Terms.hasSum_bin`). The bin steps `t` of `V_new N` are, in the order of time, the bins of `Z` and then the bins of the
steps after `Z` that the correction meets (`binSteps`).

**Near and far letters.** A letter is NEAR if the ball of radius `letterRad` about its slope (a bound of its support
computed from the counts of the letter) lies in the zone of the level-`i` block of its step, i.e. `letterRad + r₀ ≤
side_i / 8`, and FAR otherwise. With the propagator `1 + N_t` of the near letters (the words of near letters,
`nearProp`) and the far part `Far_t` (the words with a far letter), `Y_t = 1 + N_t + Far_t`, so
`Y_t U_t = (1 + F'_t) U'_t` with `U'_t = (1 + N_t) U_t` (supported in the zone of the block of `t`) and
`F'_t = Far_t (1 + N_t)⁻¹`. With `D'_{≥t} = U'_t U'_{t+1} ⋯` the interaction picture gives
`∏_t (Y_t U_t) = D'_{≥0} ∏_t (1 + F̂'_t)`, `F̂'_t = D'_{≥t}⁻¹ F'_t D'_{≥t}`. The near parts and the dense factors are the
same for the old and the new step of `Z` (they lie where the two families agree), so `D'_{≥0}` cancels:
`corr - 1 = (∏_{t, reversed} (1 + F̂'_t^old)⁻¹) ∑_{t* bin of Z} (∏_{t < t*} (1 + F̂'_t^new)) (F̂'^new_{t*} - F̂'^old_{t*})
(∏_{t > t*} (1 + F̂'_t^old))`, with `(1 + F̂')⁻¹ = ∑_m (-F̂')^m`. Inside the marked bin the far word telescopes once
more over its letters. A configuration chooses the marked bin and, for every bin step, the factors `F'` of its inverse
slot (a list: the power `m`) and of its forward slot (none or one); every factor is a pair (a word with a far letter, a
word of near letters of the inverse series `(1 + N_t)⁻¹`). Every slot is conjugated by `D'_{≥t}`: only FAR letters are
conjugated, and their rarity pays for the dense blocks of the conjugation (LEG.md §8). -/

/-- The parameters of the expansion of a correction: the order `kS` of the product formula, the step `a` of the frame,
the cut-offs `c` of the main part, the number `B` of bins, the level `i` of the blocks. -/
structure GateParams where
  kS : ℕ
  a : ℝ
  c : Cuts
  B : ℕ
  i : ℕ

/-- The steps after `Z` whose regions lie in the support of the correction. They contain all steps that the
correction meets (`hit`), so the correction may be computed with them. -/
def gateSteps (j : ℕ) (Z : Finset (Site L)) : List (Finset (Site L)) :=
  (Restoration.after (G.late j) Z).filter fun Y => decide (G.region j Y ⊆ (G.corr H hν j Z).supp)

/-- **The bin steps** of a correction in the order of time: the bins of `Z`, then the bins of the steps after `Z`.
The first `B` entries are the bins of `Z`. -/
def binSteps (B j : ℕ) (Z : Finset (Site L)) : List (Finset (Site L) × ℕ) :=
  (Z :: G.gateSteps H hν j Z).flatMap fun Y => (List.range B).map fun β => (Y, β)

/-- The family of terms of a bin step `t = (Y, β)`: the family of the step of `Y` with the term `(β / B) P` added at
the label `Y`. For the bins of `Z` the flag `new` selects the new family, otherwise the old family (the common terms). -/
def binFam (B j : ℕ) (Z : Finset (Site L)) (new : Bool) (t : Finset (Site L) × ℕ) :
    Finset (Site L) → Op (Site L) q :=
  TermLabels.binFamily (if t.1 = Z then (if new then G.newFamily H j Z else G.oldFamily H j Z)
    else G.stepFamily H j t.1) t.1 ((t.2 : ℝ) / B) (H.term t.1)

variable (prm : GateParams)

/-- The number of stages of the product formula. -/
def nStages : ℕ := (suzuki (numColors r₀) prm.kS).length

/-- **The radius of a letter**, computed from its counts: the cone of the main part, and for a leg the bound of
`legBound_subset_thicken` (`k` full steps, `n` residual events). -/
def letterRad : Leg.GLetter (Finset (Site L)) → ℕ
  | Sum.inl x => max ((prm.c.K₀ + 1) * (nStages (r₀ := r₀) prm * r₀))
      ((x.2.1.2.1 + 1) * (nStages (r₀ := r₀) prm * r₀) + (2 * nStages (r₀ := r₀) prm + 1) * r₀ * Leg.legRes x.2.1.2.2)
  | Sum.inr _ => (prm.c.K₀ + 1) * (nStages (r₀ := r₀) prm * r₀)

/-- A letter is **far** if its ball may leave the zone of the level-`i` block of its step. -/
def IsFar (x : Leg.GLetter (Finset (Site L))) : Prop := G.side prm.i / 8 < letterRad (r₀ := r₀) prm x + r₀

instance (x : Leg.GLetter (Finset (Site L))) : Decidable (G.IsFar prm x) := by unfold IsFar; infer_instance

/-- The coefficients of the main generator of a bin step. -/
def binMain (j : ℕ) (Z : Finset (Site L)) (new : Bool) (t : Finset (Site L) × ℕ) : ℕ → Op (Site L) q :=
  (torusLabels L r₀).Dmain (G.binFam H prm.B j Z new t) prm.kS t.1 (H.term t.1) ν prm.a prm.c

/-- The letter operators of a bin step. -/
def binLetter (j : ℕ) (Z : Finset (Site L)) (new : Bool) (t : Finset (Site L) × ℕ) :
    Leg.GLetter (Finset (Site L)) → Op (Site L) q :=
  (torusLabels L r₀).glOp (G.binFam H prm.B j Z new t) prm.kS t.1 (H.term t.1) ν prm.a prm.c

/-- The coefficient of a word with a far letter (zero if all its letters are near). -/
def farCoef (w : List (Leg.GLetter (Finset (Site L)))) : ℝ :=
  if ∃ x ∈ w, G.IsFar prm x then IntervalDyson.coef Leg.glDeg (1 / prm.B) w else 0

/-- The coefficient of a word of the inverse series of the near letters (zero if a letter is far). -/
def nearInvCoef (w : List (Leg.GLetter (Finset (Site L)))) : ℝ :=
  if ∀ x ∈ w, ¬ G.IsFar prm x then (-1) ^ w.length * IntervalDyson.coef Leg.glDeg (1 / prm.B) w else 0

/-- The propagator `1 + N_t` of the near letters of a bin step. -/
def nearProp (j : ℕ) (Z : Finset (Site L)) (t : Finset (Site L) × ℕ) : Op (Site L) q :=
  ∑' w : List (Leg.GLetter (Finset (Site L))),
    (if ∀ x ∈ w, ¬ G.IsFar prm x then IntervalDyson.coef Leg.glDeg (1 / prm.B) w else 0) •
      (w.map (G.binLetter H (ν := ν) prm j Z false t)).prod

/-- Its inverse `(1 + N_t)⁻¹`. -/
def nearPropInv (j : ℕ) (Z : Finset (Site L)) (t : Finset (Site L) × ℕ) : Op (Site L) q :=
  ∑' w : List (Leg.GLetter (Finset (Site L))),
    G.nearInvCoef prm w • (w.map (G.binLetter H (ν := ν) prm j Z false t)).reverse.prod

/-- The dense factor `U'_t = (1 + N_t) U(1 / B)` of a bin step (old family for the bins of `Z`; it is the same for
the new one). -/
def binU (j : ℕ) (Z : Finset (Site L)) (t : Finset (Site L) × ℕ) : Op (Site L) q :=
  G.nearProp H (ν := ν) prm j Z t * truncProp (G.binMain H (ν := ν) prm j Z false t) prm.c.N (1 / prm.B)

/-- The inverse `U'_t⁻¹ = Ũ(1 / B) (∑_m Q(1 / B) ^ m) (1 + N_t)⁻¹` of the dense factor of a bin step. -/
def binUinv (j : ℕ) (Z : Finset (Site L)) (t : Finset (Site L) × ℕ) : Op (Site L) q :=
  truncInv (G.binMain H (ν := ν) prm j Z false t) prm.c.N (1 / prm.B) *
    (∑' m : ℕ, defectSum (G.binMain H (ν := ν) prm j Z false t) prm.c.N (1 / prm.B) ^ m) *
      G.nearPropInv H (ν := ν) prm j Z t

/-- **The conjugation by the dense factors from the bin step number `k` on**: `D'_{≥k}⁻¹ X D'_{≥k}`. -/
def conjAt (j : ℕ) (Z : Finset (Site L)) (k : ℕ) (X : Op (Site L) q) : Op (Site L) q :=
  (((G.binSteps H hν prm.B j Z).drop k).reverse.map (G.binUinv H (ν := ν) prm j Z)).prod * X *
    (((G.binSteps H hν prm.B j Z).drop k).map (G.binU H (ν := ν) prm j Z)).prod

end Scales

/-- A factor `F'` of a slot: a word with a far letter and a word of the inverse series of the near letters. -/
abbrev FWord (ι : Type*) := List (Leg.GLetter ι) × List (Leg.GLetter ι)

/-- **A configuration of a correction** with `n` bin steps, the first `B` of them the bins of `Z`. `mark` is the marked
bin step (a bin of `Z`: the coefficient vanishes otherwise), `pos` the marked letter in the far word of the marked slot,
`new` the sign of the marked letter (new `+`, old `-`), `inv k` the factors of `(-F̂'_k)^m` of the inverse slot, `fwd k`
the factor of the forward slot (`none` for `1`; at `mark` the marked factor, which must be present). -/
structure GateConfig (ι : Type*) (n : ℕ) where
  mark : Fin n
  pos : ℕ
  new : Bool
  inv : Fin n → List (FWord ι)
  fwd : Fin n → Option (FWord ι)

namespace Scales

variable {L r₀ : ℕ} (G : Scales L r₀) [NeZero L] {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b) {ν : ℝ → ℂ}
  (hν : RapidKernel ν) (prm : GateParams)

/-- The coefficient of a factor `F'`. -/
def pairCoef (p : FWord (Finset (Site L))) : ℝ := G.farCoef prm p.1 * G.nearInvCoef prm p.2

/-- **The coefficient of a configuration**: the sign `(-1) ^ m` and the coefficients of the factors of every inverse
slot, the coefficients of the forward factors, the sign of the marked letter, and zero unless the marked bin is a bin of
`Z` and its marked letter exists. -/
def gateCoef {n : ℕ} (x : GateConfig (Finset (Site L)) n) : ℂ :=
  ((match x.fwd x.mark with
    | some p => if (x.mark : ℕ) < prm.B ∧ x.pos < p.1.length then (if x.new then 1 else -1) else 0
    | none => 0) : ℂ) *
    (∏ k, (((-1 : ℝ) ^ (x.inv k).length * ((x.inv k).map (G.pairCoef prm)).prod : ℝ) : ℂ)) *
    ∏ k, ((match x.fwd k with | some p => G.pairCoef prm p | none => 1 : ℝ) : ℂ)

/-- The operator of a factor `F'` of the bin step `t`, before the conjugation. -/
def pairOp (j : ℕ) (Z : Finset (Site L)) (new : Bool) (t : Finset (Site L) × ℕ) (p : FWord (Finset (Site L))) :
    Op (Site L) q :=
  (p.1.map (G.binLetter H (ν := ν) prm j Z new t)).prod *
    (p.2.map (G.binLetter H (ν := ν) prm j Z false t)).reverse.prod

/-- The bin step number `k`. -/
def stepAt (j : ℕ) (Z : Finset (Site L)) (k : ℕ) : Finset (Site L) × ℕ := (G.binSteps H hν prm.B j Z).getD k (Z, 0)

/-- The inverse slot `k` of a configuration as an operator, before the conjugation: the product of its factors. -/
def invOp (j : ℕ) (Z : Finset (Site L)) {n : ℕ} (x : GateConfig (Finset (Site L)) n) (k : Fin n) : Op (Site L) q :=
  ((x.inv k).map (G.pairOp H (ν := ν) prm j Z false (G.stepAt H hν prm j Z k))).prod

/-- The forward slot `k` of a configuration as an operator, before the conjugation: new letters before the marked
bin, old letters after it, and in the marked bin old letters before the marked one, the marked letter (new or old) and
new letters after it. -/
def fwdOp (j : ℕ) (Z : Finset (Site L)) {n : ℕ} (x : GateConfig (Finset (Site L)) n) (k : Fin n) : Op (Site L) q :=
  let t := G.stepAt H hν prm j Z k
  match x.fwd k with
  | none => 1
  | some p =>
    if k < x.mark then G.pairOp H (ν := ν) prm j Z true t p
    else if x.mark < k then G.pairOp H (ν := ν) prm j Z false t p
    else ((p.1.take x.pos).map (G.binLetter H (ν := ν) prm j Z false t)).prod *
      (((p.1.drop x.pos).take 1).map (G.binLetter H (ν := ν) prm j Z x.new t)).prod *
      ((p.1.drop (x.pos + 1)).map (G.binLetter H (ν := ν) prm j Z true t)).prod *
      (p.2.map (G.binLetter H (ν := ν) prm j Z false t)).reverse.prod

/-- **The operator of a configuration**: the conjugated inverse slots in the reversed order of time, then the
conjugated forward slots in the order of time. -/
def gateWord (j : ℕ) (Z : Finset (Site L)) {n : ℕ} (x : GateConfig (Finset (Site L)) n) : Op (Site L) q :=
  ((List.finRange n).reverse.map fun k : Fin n => G.conjAt H hν prm j Z k (G.invOp H hν prm j Z x k)).prod *
    ((List.finRange n).map fun k : Fin n => G.conjAt H hν prm j Z k (G.fwdOp H hν prm j Z x k)).prod

/-- **The correction as a sum over configurations (GW1).** Hypotheses: `B > 0` bins small enough for the expansions
of all bin steps (`Terms.hasSum_bin`); the far parts small (`‖F'_t‖ ≤ 1 / 2`, so that `(1 + F')⁻¹ = ∑ (-F')^m`); the main
legs and the zones of the blocks of `Z` inside the region where the old and the new family agree. OPB may adjust the
hypotheses. -/
theorem corr_sub_one_hasSum {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) (hB : 0 < prm.B)
    (hτ : ∀ t ∈ G.binSteps H hν prm.B j Z, ∀ new : Bool,
      ∑ i ∈ range (2 * prm.c.N + 1), |(1 / prm.B : ℝ)| ^ i *
        ‖defectPart (G.binMain H (ν := ν) prm j Z new t) prm.c.N i‖ ≤ 1 / 2)
    (ha : 0 < prm.a)
    (hfar : ∀ t ∈ G.binSteps H hν prm.B j Z, ∀ new : Bool,
      ∑' w : List (Leg.GLetter (Finset (Site L))), |G.farCoef prm w| *
        ‖(w.map (G.binLetter H (ν := ν) prm j Z new t)).prod‖ ≤ 1 / 8)
    (hnear : ∀ t ∈ G.binSteps H hν prm.B j Z, ∀ new : Bool,
      ∑' w : List (Leg.GLetter (Finset (Site L))), |G.nearInvCoef prm w| *
        ‖(w.map (G.binLetter H (ν := ν) prm j Z new t)).reverse.prod‖ ≤ 2)
    (hmain : (prm.c.K₀ + 1) * (nStages (r₀ := r₀) prm * r₀) ≤ G.len j / (200 * (r₀ + 1)) * r₀)
    (hzone : 4 * G.side prm.i ≤ G.len j / (200 * (r₀ + 1)) * r₀) :
    HasSum (fun x : GateConfig (Finset (Site L)) (G.binSteps H hν prm.B j Z).length =>
        G.gateCoef prm x • G.gateWord H hν prm j Z x)
      ((G.corr H hν j Z).op - 1) := by
  sorry

/-! ### The support of the letters of a correction (layer 2d) -/

/-- The family of a bin step is a family of terms. -/
theorem terms_binFam (B j : ℕ) (Z : Finset (Site L)) (new : Bool) {t : Finset (Site L) × ℕ} (ht : DiamLE t.1 r₀) :
    (torusLabels L r₀).Terms (G.binFam H B j Z new t) (b + |(t.2 : ℝ) / B| * ‖H.term t.1‖) := by
  have hPz : SupportedOn ((torusLabels L r₀).supp t.1) (H.term t.1) := by
    rw [torusLabels.supp_eq ht]; exact H.support t.1
  unfold binFam
  split_ifs
  · exact (G.terms_newFamily H j Z).binFamily (H.hermitian t.1) hPz _
  · exact (G.terms_oldFamily H j Z).binFamily (H.hermitian t.1) hPz _
  · exact (G.terms_stepFamily H j t.1).binFamily (H.hermitian t.1) hPz _

/-- **The support of a letter of a bin step**: the ball of radius `letterRad + r₀` about the anchor of its slope. -/
theorem supportedOn_binLetter (j : ℕ) (Z : Finset (Site L)) (new : Bool) {t : Finset (Site L) × ℕ}
    (ht : DiamLE t.1 r₀) (hne : t.1.Nonempty) (x : Leg.GLetter (Finset (Site L))) :
    SupportedOn (thicken {anchor t.1} (letterRad (r₀ := r₀) prm x + r₀)) (G.binLetter H (ν := ν) prm j Z new t x) := by
  have hY : t.1 ⊆ thicken {anchor t.1} r₀ :=
    ht.subset_thicken (Finset.not_disjoint_iff.mpr ⟨anchor t.1, anchor_mem hne, Finset.mem_singleton_self _⟩)
  have hball : ∀ s, thicken t.1 s ⊆ thicken {anchor t.1} (s + r₀) := fun s =>
    (thicken_mono hY le_rfl).trans ((thicken_thicken_subset _ _ _).trans (thicken_mono Subset.rfl (by omega)))
  have hmain : (prm.c.K₀ + 1) * (nStages (r₀ := r₀) prm * r₀) ≤ letterRad (r₀ := r₀) prm x := by
    rcases x with y | y
    · exact le_max_left _ _
    · exact le_rfl
  refine (G.terms_binFam H prm.B j Z new ht).supportedOn_glOp (H.support t.1) prm.c x ?_ ?_
  · exact (torusLabels.iterate_reach_subset _ _ _).trans
      ((hball _).trans (thicken_mono Subset.rfl (by unfold nStages at hmain; omega)))
  · intro y hxy B' hB'
    subst hxy
    have h1 := TermLabels.legBound_subset_thicken prm.kS t.1 hB'
    refine h1.trans ((hball _).trans (thicken_mono Subset.rfl ?_))
    have h2 := le_max_right ((prm.c.K₀ + 1) * (nStages (r₀ := r₀) prm * r₀))
      ((y.2.1.2.1 + 1) * (nStages (r₀ := r₀) prm * r₀) + (2 * nStages (r₀ := r₀) prm + 1) * r₀ * Leg.legRes y.2.1.2.2)
    simp only [letterRad, nStages] at h2 ⊢
    omega

theorem le_foldr_max {a : ℕ} : ∀ {l : List ℕ}, a ∈ l → a ≤ l.foldr max 0
  | [], h => absurd h (by simp)
  | b :: l, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max h).trans (le_max_right _ _)

/-- The radius of a word: the largest radius of its letters. -/
def wordRad (w : List (Leg.GLetter (Finset (Site L)))) : ℕ := (w.map (letterRad (r₀ := r₀) prm)).foldr max 0

/-- The radius of a factor `F'`. -/
def pairRad (p : FWord (Finset (Site L))) : ℕ := max (wordRad (r₀ := r₀) prm p.1) (wordRad (r₀ := r₀) prm p.2)

theorem letterRad_le_wordRad {w : List (Leg.GLetter (Finset (Site L)))} {x : Leg.GLetter (Finset (Site L))}
    (hx : x ∈ w) : letterRad (r₀ := r₀) prm x ≤ wordRad (r₀ := r₀) prm w :=
  le_foldr_max (List.mem_map_of_mem hx)

theorem nonempty_of_mem_order {Y : Finset (Site L)} (hY : Y ∈ G.order) : Y.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  subst h
  have h1 := (G.mem_order.mp hY).1
  have h2 : G.lev ∅ ≤ 0 := G.lev_le_iff.mpr fun x hx => absurd hx (Finset.notMem_empty x)
  omega

/-- The slope of every bin step of a correction is a term of the restoration order. -/
theorem stepAt_mem_order {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) (k : ℕ) :
    (G.stepAt H hν prm j Z k).1 ∈ G.order := by
  unfold stepAt
  rw [List.getD_eq_getElem?_getD]
  cases hk : (G.binSteps H hν prm.B j Z)[k]? with
  | none => exact (G.mem_late.mp hZ).1
  | some t =>
    have ht : t ∈ G.binSteps H hν prm.B j Z := List.mem_of_getElem? hk
    obtain ⟨Y, hY, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨β, -, rfl⟩ := List.mem_map.mp ht
    simp only [Option.getD_some]
    rcases List.mem_cons.mp hY with rfl | hY
    · exact (G.mem_late.mp hZ).1
    · exact (G.late_sublist j).subset ((Restoration.after_sublist _ _).subset (List.mem_filter.mp hY).1)

/-- **The support of a factor `F'`**: the ball of radius `pairRad + r₀` about the anchor of the slope. -/
theorem supportedOn_pairOp (j : ℕ) (Z : Finset (Site L)) (new : Bool) {t : Finset (Site L) × ℕ}
    (ht : t.1 ∈ G.order) (p : FWord (Finset (Site L))) :
    SupportedOn (thicken {anchor t.1} (pairRad (r₀ := r₀) prm p + r₀)) (G.pairOp H (ν := ν) prm j Z new t p) := by
  have hd := (G.mem_order.mp ht).2
  have hne := G.nonempty_of_mem_order ht
  have hl : ∀ (fl : Bool) (w : List (Leg.GLetter (Finset (Site L)))), wordRad (r₀ := r₀) prm w ≤ pairRad (r₀ := r₀) prm p →
      ∀ A ∈ w.map (G.binLetter H (ν := ν) prm j Z fl t),
        SupportedOn (thicken {anchor t.1} (pairRad (r₀ := r₀) prm p + r₀)) A := by
    intro fl w hw A hA
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hA
    exact (G.supportedOn_binLetter H prm j Z fl hd hne x).mono
      (thicken_mono Subset.rfl (by have := letterRad_le_wordRad (r₀ := r₀) prm hx; omega))
  refine (SupportedOn.list_prod (hl new p.1 (le_max_left _ _))).mul (SupportedOn.list_prod fun A hA => ?_)
  exact hl false p.2 (le_max_right _ _) A (List.mem_reverse.mp hA)

/-! ### The dressing of a slot (layer 2b)

The conjugation `D'_{≥k}⁻¹ X D'_{≥k}` of a slot operator `X` that lives on the ball of radius `R` about the anchor of the
slope of its bin step only needs the dense factors of the bin steps from `k` on whose block zone meets the ball of radius
`R + 768 side_i` (the cone of `X` through the late steps stays in that ball, `reached_subset_of_sorted`; the other
factors commute with everything they meet and cancel). This set is STATIC: it depends on `k` and `R` only. -/

/-- The anchor of the slope of the bin step number `k`. -/
def slotAnchor (j : ℕ) (Z : Finset (Site L)) (k : ℕ) : Site L := anchor (G.stepAt H hν prm j Z k).1

/-- **The dense factors of the dressing of a slot**: the bin steps from `k` on whose level-`i` block zone meets the ball
of radius `R + 768 side_i` about the anchor of the slot. -/
def dressSteps (j : ℕ) (Z : Finset (Site L)) (k R : ℕ) : List (Finset (Site L) × ℕ) :=
  ((G.binSteps H hν prm.B j Z).drop k).filter fun t =>
    decide (¬ Disjoint (G.zone prm.i (G.block prm.i t.1).2)
      (thicken {G.slotAnchor H hν prm j Z k} (R + 768 * G.side prm.i)))

/-- **The dressing of a slot (exact).** Hypotheses: the dense factors of the bin steps lie in the zones of their blocks
and are inverse to each other. -/
theorem conjAt_eq_dress {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) (hi : prm.i ≤ G.p) (hij : prm.i ≤ j + 1)
    (hU : ∀ t ∈ G.binSteps H hν prm.B j Z,
      SupportedOn (G.zone prm.i (G.block prm.i t.1).2) (G.binU H (ν := ν) prm j Z t) ∧
      SupportedOn (G.zone prm.i (G.block prm.i t.1).2) (G.binUinv H (ν := ν) prm j Z t) ∧
      G.binU H (ν := ν) prm j Z t * G.binUinv H (ν := ν) prm j Z t = 1 ∧
      G.binUinv H (ν := ν) prm j Z t * G.binU H (ν := ν) prm j Z t = 1)
    (k R : ℕ) {X : Op (Site L) q} (hX : SupportedOn (thicken {G.slotAnchor H hν prm j Z k} R) X) :
    G.conjAt H hν prm j Z k X =
      ((G.dressSteps H hν prm j Z k R).reverse.map (G.binUinv H (ν := ν) prm j Z)).prod * X *
        ((G.dressSteps H hν prm j Z k R).map (G.binU H (ν := ν) prm j Z)).prod := by
  have hl : ∀ t ∈ (G.binSteps H hν prm.B j Z).drop k, t ∈ G.binSteps H hν prm.B j Z :=
    fun t ht => (List.drop_sublist _ _).subset ht
  have hsub : (Z :: G.gateSteps H hν j Z).Sublist (G.late j) :=
    (List.Sublist.cons₂ Z List.filter_sublist).trans (cons_after_sublist hZ)
  have hsort := OperatorBlocks.sorted_of_sublist G (List.drop_sublist k _)
    (OperatorBlocks.sorted_flatMap_late G hij hsub (π := Prod.fst)
      (fun Y => (List.range prm.B).map fun β => (Y, β)) (fun Y _ x hx => by
        obtain ⟨β, -, rfl⟩ := List.mem_map.mp hx; rfl))
  have key := conj_eq_conj_filter (S := fun t : Finset (Site L) × ℕ => G.zone prm.i (G.block prm.i t.1).2)
    (l := (G.binSteps H hν prm.B j Z).drop k)
    (fun t ht => (hU t (hl t ht)).1) (fun t ht => (hU t (hl t ht)).2.2.1) (fun t ht => (hU t (hl t ht)).2.2.2) hX
    (fun t => ¬ Disjoint (G.zone prm.i (G.block prm.i t.1).2)
      (thicken {G.slotAnchor H hν prm j Z k} (R + 768 * G.side prm.i))) (fun t ht => by
      have h1 := OperatorBlocks.reached_subset_of_sorted G hi hsort.1 hsort.2 _ t ht
      have h2 : G.zone prm.i (G.block prm.i t.1).2 ⊆
          thicken {G.slotAnchor H hν prm j Z k} (R + 768 * G.side prm.i) :=
        h1.trans (thicken_thicken_subset _ _ _)
      have h3 : anchor t.1 ∈ G.zone prm.i (G.block prm.i t.1).2 := G.mem_zone_self prm.i (anchor t.1)
      exact Finset.not_disjoint_iff.mpr ⟨anchor t.1, h3, h2 h3⟩)
  exact key

/-! ### The dressed slots -/

/-- The radius of the inverse slot `k` of a configuration. -/
def invRad {n : ℕ} (x : GateConfig (Finset (Site L)) n) (k : Fin n) : ℕ :=
  ((x.inv k).map (pairRad (r₀ := r₀) prm)).foldr max 0

/-- The radius of the forward slot `k` of a configuration. -/
def fwdRad {n : ℕ} (x : GateConfig (Finset (Site L)) n) (k : Fin n) : ℕ :=
  match x.fwd k with
  | none => 0
  | some p => pairRad (r₀ := r₀) prm p

theorem supportedOn_invOp {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) {n : ℕ}
    (x : GateConfig (Finset (Site L)) n) (k : Fin n) :
    SupportedOn (thicken {G.slotAnchor H hν prm j Z k} (invRad (r₀ := r₀) prm x k + r₀))
      (G.invOp H hν prm j Z x k) := by
  refine SupportedOn.list_prod fun A hA => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
  exact (G.supportedOn_pairOp H prm j Z false (G.stepAt_mem_order H hν prm hZ k) p).mono
    (thicken_mono Subset.rfl (by
      have := le_foldr_max (List.mem_map_of_mem (f := pairRad (r₀ := r₀) prm) hp)
      unfold invRad; omega))

theorem supportedOn_fwdOp {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) {n : ℕ}
    (x : GateConfig (Finset (Site L)) n) (k : Fin n) :
    SupportedOn (thicken {G.slotAnchor H hν prm j Z k} (fwdRad (r₀ := r₀) prm x k + r₀))
      (G.fwdOp H hν prm j Z x k) := by
  have ht := G.stepAt_mem_order H hν prm hZ k
  have hd := (G.mem_order.mp ht).2
  have hne := G.nonempty_of_mem_order ht
  unfold fwdOp fwdRad
  cases hk : x.fwd k with
  | none => exact SupportedOn.one _
  | some p =>
    simp only
    have hl : ∀ (fl : Bool) (w : List (Leg.GLetter (Finset (Site L)))),
        (∀ y ∈ w, letterRad (r₀ := r₀) prm y ≤ pairRad (r₀ := r₀) prm p) →
        ∀ A ∈ w.map (G.binLetter H (ν := ν) prm j Z fl (G.stepAt H hν prm j Z k)),
          SupportedOn (thicken {G.slotAnchor H hν prm j Z k} (pairRad (r₀ := r₀) prm p + r₀)) A := by
      intro fl w hw A hA
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hA
      exact (G.supportedOn_binLetter H prm j Z fl hd hne y).mono
        (thicken_mono Subset.rfl (by have := hw y hy; omega))
    have h1 : ∀ y ∈ p.1, letterRad (r₀ := r₀) prm y ≤ pairRad (r₀ := r₀) prm p := fun y hy =>
      (letterRad_le_wordRad (r₀ := r₀) prm hy).trans (le_max_left _ _)
    have h2 : ∀ y ∈ p.2, letterRad (r₀ := r₀) prm y ≤ pairRad (r₀ := r₀) prm p := fun y hy =>
      (letterRad_le_wordRad (r₀ := r₀) prm hy).trans (le_max_right _ _)
    have hp2 : SupportedOn (thicken {G.slotAnchor H hν prm j Z k} (pairRad (r₀ := r₀) prm p + r₀))
        (p.2.map (G.binLetter H (ν := ν) prm j Z false (G.stepAt H hν prm j Z k))).reverse.prod :=
      SupportedOn.list_prod fun A hA => hl false p.2 h2 A (List.mem_reverse.mp hA)
    split_ifs
    · exact (SupportedOn.list_prod (hl true p.1 h1)).mul hp2
    · exact (SupportedOn.list_prod (hl false p.1 h1)).mul hp2
    · refine (((SupportedOn.list_prod (hl false _ fun y hy => h1 y (List.mem_of_mem_take hy))).mul
        (SupportedOn.list_prod (hl x.new _ fun y hy => h1 y
          (List.mem_of_mem_drop (List.mem_of_mem_take hy))))).mul
        (SupportedOn.list_prod (hl true _ fun y hy => h1 y (List.mem_of_mem_drop hy)))).mul hp2

/-- **The dressed inverse slot.** -/
theorem conjAt_invOp_eq_dress {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) (hi : prm.i ≤ G.p)
    (hij : prm.i ≤ j + 1)
    (hU : ∀ t ∈ G.binSteps H hν prm.B j Z,
      SupportedOn (G.zone prm.i (G.block prm.i t.1).2) (G.binU H (ν := ν) prm j Z t) ∧
      SupportedOn (G.zone prm.i (G.block prm.i t.1).2) (G.binUinv H (ν := ν) prm j Z t) ∧
      G.binU H (ν := ν) prm j Z t * G.binUinv H (ν := ν) prm j Z t = 1 ∧
      G.binUinv H (ν := ν) prm j Z t * G.binU H (ν := ν) prm j Z t = 1)
    {n : ℕ} (x : GateConfig (Finset (Site L)) n) (k : Fin n) :
    G.conjAt H hν prm j Z k (G.invOp H hν prm j Z x k) =
      ((G.dressSteps H hν prm j Z k (invRad (r₀ := r₀) prm x k + r₀)).reverse.map
          (G.binUinv H (ν := ν) prm j Z)).prod * G.invOp H hν prm j Z x k *
        ((G.dressSteps H hν prm j Z k (invRad (r₀ := r₀) prm x k + r₀)).map (G.binU H (ν := ν) prm j Z)).prod :=
  G.conjAt_eq_dress H hν prm hZ hi hij hU k _ (G.supportedOn_invOp H hν prm hZ x k)

/-- **The dressed forward slot.** -/
theorem conjAt_fwdOp_eq_dress {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) (hi : prm.i ≤ G.p)
    (hij : prm.i ≤ j + 1)
    (hU : ∀ t ∈ G.binSteps H hν prm.B j Z,
      SupportedOn (G.zone prm.i (G.block prm.i t.1).2) (G.binU H (ν := ν) prm j Z t) ∧
      SupportedOn (G.zone prm.i (G.block prm.i t.1).2) (G.binUinv H (ν := ν) prm j Z t) ∧
      G.binU H (ν := ν) prm j Z t * G.binUinv H (ν := ν) prm j Z t = 1 ∧
      G.binUinv H (ν := ν) prm j Z t * G.binU H (ν := ν) prm j Z t = 1)
    {n : ℕ} (x : GateConfig (Finset (Site L)) n) (k : Fin n) :
    G.conjAt H hν prm j Z k (G.fwdOp H hν prm j Z x k) =
      ((G.dressSteps H hν prm j Z k (fwdRad (r₀ := r₀) prm x k + r₀)).reverse.map
          (G.binUinv H (ν := ν) prm j Z)).prod * G.fwdOp H hν prm j Z x k *
        ((G.dressSteps H hν prm j Z k (fwdRad (r₀ := r₀) prm x k + r₀)).map (G.binU H (ν := ν) prm j Z)).prod :=
  G.conjAt_eq_dress H hν prm hZ hi hij hU k _ (G.supportedOn_fwdOp H hν prm hZ x k)

/-! ### The level of the blocks (GW4) -/

omit [NeZero L] in
/-- **A level of the hierarchy in a window.** If the window `[w₁, w₂]` is wide (`M² w₁ ≤ w₂`), contains `M s`, and `w₁` is
at most the length of the level `j`, some level `i ≤ j` has its side in the window. -/
theorem exists_level {w₁ w₂ j : ℕ} (hj : j ≤ G.p) (h₁ : w₁ ≤ G.len j) (hs : G.M * G.s ≤ w₂)
    (hw : G.M * G.M * w₁ ≤ w₂) : ∃ i ≤ j, w₁ ≤ G.side i ∧ G.side i ≤ w₂ := by
  classical
  have hex : ∃ i, w₁ ≤ G.len i := ⟨j, h₁⟩
  set i := Nat.find hex
  have hi : w₁ ≤ G.len i := Nat.find_spec hex
  have hij : i ≤ j := Nat.find_min' hex h₁
  have hip : i ≤ G.p := hij.trans hj
  refine ⟨i, hij, hi.trans (G.len_le_side hip), (G.side_lt hip).le.trans ?_⟩
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · rw [h0, len, pow_zero, one_mul]; exact hs
  · have hlt : ¬ w₁ ≤ G.len (i - 1) := Nat.find_min hex (by omega)
    have e : G.len i = G.M * G.len (i - 1) := by
      rw [len, len, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos]
    rw [e]
    calc G.M * (G.M * G.len (i - 1)) ≤ G.M * (G.M * w₁) := by gcongr; omega
      _ = G.M * G.M * w₁ := by ring
      _ ≤ w₂ := hw

end Scales

end GibbsDepth
