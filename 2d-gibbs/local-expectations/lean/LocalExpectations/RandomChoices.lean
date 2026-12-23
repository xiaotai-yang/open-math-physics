import GibbsDepth.AssemblyAux
import GibbsDepth.TileProducts
import LocalExpectations.Labels

/-!
# Lemma 3: random numbers from independent choices on boxes

The positions are the vertices or the edges of the mesh torus `Vtx n`. For small `lam` the lemma gives random
numbers `b_i` with `E ∏_{i ∈ J} b_i = lam ^ (4 #J)` for every set `J` of positions. The positions with
`|b_i| > ζ` form groups of bounded diameter at distances larger than `4 l + 4`, and `b_i` depends only on a
bounded number of independent finite choices near `i`.

**The choices.** `BoxChoices` contains the data. There is one choice from a finite alphabet `Fin N` for every
vertex `v` of the mesh, with the law `p`, and it gives a factor to the positions in the box `members v`. Many
boxes are empty, and their choices have no effect. Boxes of one color are disjoint, and there are four colors,
so at most four boxes contain a position. In every single box the product of the factors at `J` has the mean
`lam ^ #J`.

**The random numbers.** `BoxChoices.value R ω i` is the product of four factors after the boxes in `R` have
been revealed, where every other factor is replaced by its mean `lam`. `BoxChoices.number ω i` is the value
after all boxes. The values are bounded by `1/16`, `abs_value_le`. The mean over the choice of one new box of
any product of values is the product of the values before, `sum_value_insert`. This is what the local
isometries of Eq. (32) need. Eq. (29) is `BoxChoices.mean_prod_number`.

**The result.** `random_choices_vertices` and `random_choices_edges` are Lemma 3. The alphabet and the law are
fixed before the size `n` of the mesh. So all constants of the later steps are uniform in the volume, and the
law does not depend on the Hamiltonian. The groups are given by `Clustered`, as in `GibbsDepth.Assembly`.
`exists_boxChoices` is the general version, for a finite set of positions at every vertex and any separation
`W`.

**The proof.** The signs of Lemma 14 in `GibbsDepth` (`separated_signs_width`), which the paper cites as Lemma
49 of Ref. [5], give the choices for one box: for `ε = 2 lam` they are numbers in `[-1, 1]` with the right
means, and we divide them by two. The boxes are the tiles of a checkerboard, enlarged by `d + W` on all sides,
where `d` is the diameter of the groups in one box. All boxes use the same signs on one auxiliary torus, in
coordinates relative to the corner of the box, `supDist_shift`. A mesh of size at most `12 (d + W)` is a
single box. The signs for the finitely many small tori are chosen together, `exists_common_law`, which gives
one alphabet for all sizes. Exceptional positions of the product are exceptional in every box that contains
them. A path of exceptional positions with steps at most `W` stays in one group of the box of its first
position, `clustered_of_home`. So the groups do not become larger.
-/

noncomputable section
open Finset GibbsDepth GibbsDepth.Assembly

namespace LocalExpectations

/-! ### Choices on boxes -/

/-- **Random numbers from independent choices on boxes.** There is one choice from the alphabet `Fin N` for
every vertex `v` of the mesh, with the law `p`. It gives a factor to the positions in the box `members v`,
which lie within the distance `D` of `v`. Many boxes can be empty. Different boxes of one color are disjoint,
and there are four colors. The factors are at most `1/2`, and in every single box the product of the factors
at the positions `J` has the mean `lam ^ #J`. -/
structure BoxChoices {n : ℕ} {I : Type*} (pos : I → Vtx n) {N : ℕ} (p : Fin N → ℝ) (lam : ℝ) (D : ℕ) where
  members : Vtx n → Finset I
  color : Vtx n → Fin 4
  factor : Vtx n → Fin N → I → ℝ
  near : ∀ v, ∀ i ∈ members v, supDist v (pos i) ≤ D
  disjoint : ∀ v v', v ≠ v' → color v = color v' → Disjoint (members v) (members v')
  abs_factor_le : ∀ v c i, |factor v c i| ≤ 1 / 2
  moment : ∀ v, ∀ J ⊆ members v, ∑ c, p c * ∏ i ∈ J, factor v c i = lam ^ #J

namespace BoxChoices
variable {n : ℕ} {I : Type*} [DecidableEq I] {pos : I → Vtx n} {N : ℕ} {p : Fin N → ℝ} {lam : ℝ} {D : ℕ}
  (C : BoxChoices pos p lam D)

/-- The value at the position `i` after the boxes in `R` have been revealed. It is a product of four factors.
A factor of a box that is not revealed is replaced by its mean `lam`, and so are the missing factors if fewer
than four boxes contain `i`. -/
def value (R : Finset (Vtx n)) (ω : Vtx n → Fin N) (i : I) : ℝ :=
  lam ^ (4 - #{v ∈ R | i ∈ C.members v}) * ∏ v ∈ R with i ∈ C.members v, C.factor v (ω v) i

/-- Every position lies in at most four boxes. -/
theorem card_boxes_le (R : Finset (Vtx n)) (i : I) : #{v ∈ R | i ∈ C.members v} ≤ 4 := by
  refine (card_le_card_of_injOn C.color (t := univ) (fun _ _ => mem_univ _) fun v hv v' hv' h => ?_).trans
    (by simp)
  by_contra hne
  exact disjoint_left.mp (C.disjoint v v' hne h) (mem_filter.mp hv).2 (mem_filter.mp hv').2

@[simp] theorem value_empty (ω : Vtx n → Fin N) (i : I) : C.value ∅ ω i = lam ^ 4 := by simp [value]

/-- The value at `i` depends only on the choices of the revealed boxes that contain `i`. -/
theorem value_congr {R : Finset (Vtx n)} {ω ω' : Vtx n → Fin N} {i : I}
    (h : ∀ v ∈ R, i ∈ C.members v → ω v = ω' v) : C.value R ω i = C.value R ω' i := by
  rw [value, value]
  congr 1
  refine prod_congr rfl fun v hv => ?_
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hv
  rw [h v h₁ h₂]

/-- The value at a position off the new box does not change. -/
theorem value_insert_of_notMem {R : Finset (Vtx n)} {v : Vtx n} {i : I} (hi : i ∉ C.members v)
    (ω : Vtx n → Fin N) : C.value (insert v R) ω i = C.value R ω i := by
  rw [value, value, filter_insert, if_neg hi]

/-- In the new box one factor `lam` is replaced by the factor of the choice. -/
theorem lam_mul_value_insert {R : Finset (Vtx n)} {v : Vtx n} (hv : v ∉ R) {i : I} (hi : i ∈ C.members v)
    (ω : Vtx n → Fin N) : lam * C.value (insert v R) ω i = C.factor v (ω v) i * C.value R ω i := by
  have h₁ : v ∉ ({v ∈ R | i ∈ C.members v} : Finset (Vtx n)) := fun h => hv (mem_filter.mp h).1
  have h₂ := C.card_boxes_le (insert v R) i
  rw [filter_insert, if_pos hi, card_insert_of_notMem h₁] at h₂
  rw [value, value, filter_insert, if_pos hi, card_insert_of_notMem h₁, prod_insert h₁]
  obtain ⟨m, hm⟩ : ∃ m, 4 - #{v ∈ R | i ∈ C.members v} = m + 1 :=
    ⟨3 - #{v ∈ R | i ∈ C.members v}, by omega⟩
  rw [hm, show 4 - (#{v ∈ R | i ∈ C.members v} + 1) = m by omega, pow_succ]
  ring

/-- All values are at most `1/16`, so at most `1/2`. -/
theorem abs_value_le (h₀ : 0 ≤ lam) (h₁ : lam ≤ 1 / 2) (R : Finset (Vtx n)) (ω : Vtx n → Fin N) (i : I) :
    |C.value R ω i| ≤ 1 / 16 := by
  have h₂ := C.card_boxes_le R i
  rw [value, abs_mul, abs_pow, abs_of_nonneg h₀, abs_prod]
  calc _ ≤ (1 / 2 : ℝ) ^ (4 - #{v ∈ R | i ∈ C.members v}) * (1 / 2) ^ #{v ∈ R | i ∈ C.members v} := by
        refine mul_le_mul (pow_le_pow_left₀ h₀ h₁ _) ?_ (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
        exact (prod_le_prod (fun _ _ => abs_nonneg _) fun v _ => C.abs_factor_le v (ω v) i).trans_eq
          (prod_const _)
    _ = 1 / 16 := by rw [← pow_add, Nat.sub_add_cancel h₂]; norm_num

/-- A value is at most the factor of any revealed box. -/
theorem abs_value_le_factor (h₀ : 0 ≤ lam) (h₁ : lam ≤ 1 / 2) {R : Finset (Vtx n)} {v : Vtx n} (hv : v ∈ R)
    {i : I} (hi : i ∈ C.members v) (ω : Vtx n → Fin N) : |C.value R ω i| ≤ |C.factor v (ω v) i| := by
  have h₂ : v ∈ ({v ∈ R | i ∈ C.members v} : Finset (Vtx n)) := mem_filter.mpr ⟨hv, hi⟩
  rw [value, abs_mul, abs_pow, abs_of_nonneg h₀, abs_prod, ← mul_prod_erase _ _ h₂]
  have h₃ : lam ^ (4 - #{v ∈ R | i ∈ C.members v}) ≤ 1 := pow_le_one₀ h₀ (by linarith)
  have h₄ : ∏ w ∈ ({v ∈ R | i ∈ C.members v} : Finset (Vtx n)).erase v, |C.factor w (ω w) i| ≤ 1 :=
    prod_le_one (fun _ _ => abs_nonneg _) fun w _ => (C.abs_factor_le w (ω w) i).trans (by norm_num)
  have h₅ : 0 ≤ ∏ w ∈ ({v ∈ R | i ∈ C.members v} : Finset (Vtx n)).erase v, |C.factor w (ω w) i| :=
    prod_nonneg fun _ _ => abs_nonneg _
  calc _ ≤ 1 * (|C.factor v (ω v) i| * 1) := mul_le_mul h₃ (mul_le_mul_of_nonneg_left h₄ (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) h₅) zero_le_one
    _ = _ := by ring

/-- **One box at a time.** The mean over the choice of a new box of a product of values is the product of the
values before. So the values are a martingale, together with all their products. -/
theorem sum_value_insert (h₀ : lam ≠ 0) {R : Finset (Vtx n)} {v : Vtx n} (hv : v ∉ R) (ω : Vtx n → Fin N)
    (J : Finset I) :
    ∑ c, p c * ∏ i ∈ J, C.value (insert v R) (Function.update ω v c) i = ∏ i ∈ J, C.value R ω i := by
  have h₁ : ∀ c, ∀ i ∈ J, C.value (insert v R) (Function.update ω v c) i =
      C.value R ω i * if i ∈ C.members v then lam⁻¹ * C.factor v c i else 1 := fun c i _ => by
    have h₂ : C.value R (Function.update ω v c) i = C.value R ω i := C.value_congr fun w hw _ => by
      rw [Function.update_of_ne]
      rintro rfl
      exact hv hw
    split_ifs with hi
    · have h₃ := C.lam_mul_value_insert hv hi (Function.update ω v c)
      rw [Function.update_self, h₂] at h₃
      rw [← mul_right_inj' h₀, h₃]
      field_simp
    · rw [C.value_insert_of_notMem hi, h₂, mul_one]
  have h₄ : ∀ c, p c * ∏ i ∈ J, C.value (insert v R) (Function.update ω v c) i =
      (∏ i ∈ J, C.value R ω i) * (lam ^ #{i ∈ J | i ∈ C.members v})⁻¹ *
        (p c * ∏ i ∈ J with i ∈ C.members v, C.factor v c i) := fun c => by
    rw [prod_congr rfl (h₁ c), prod_mul_distrib, ← prod_filter, prod_mul_distrib, prod_const, inv_pow]
    ring
  rw [sum_congr rfl fun c _ => h₄ c, ← mul_sum, C.moment v _ fun i hi => (mem_filter.mp hi).2, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ h₀), mul_one]

/-- **Eq. (29)**, for every set of revealed boxes. The choices of all boxes are independent. -/
theorem moment_value [NeZero n] (hp : ∑ c, p c = 1) (R : Finset (Vtx n)) (J : Finset I) :
    ∑ ω : Vtx n → Fin N, (∏ v, p (ω v)) * ∏ i ∈ J, C.value R ω i = lam ^ (4 * #J) := by
  set A : ℝ := ∏ i ∈ J, lam ^ (4 - #{v ∈ R | i ∈ C.members v}) with hA
  have h₁ : ∀ ω, ∏ i ∈ J, C.value R ω i =
      A * ∏ v ∈ R, ∏ i ∈ J with i ∈ C.members v, C.factor v (ω v) i := fun ω => by
    simp only [value, prod_mul_distrib, hA]
    congr 1
    exact prod_comm' fun i v => by simp only [mem_filter]; tauto
  have h₂ : ∀ v, ∑ c, (p c * if v ∈ R then ∏ i ∈ J with i ∈ C.members v, C.factor v c i else 1) =
      if v ∈ R then lam ^ #{i ∈ J | i ∈ C.members v} else 1 := fun v => by
    split_ifs
    · exact C.moment v _ fun i hi => (mem_filter.mp hi).2
    · simpa using hp
  have h₃ : ∏ v ∈ R, lam ^ #{i ∈ J | i ∈ C.members v} = ∏ i ∈ J, lam ^ #{v ∈ R | i ∈ C.members v} := by
    simp only [← prod_const]
    exact prod_comm' fun v i => by simp only [mem_filter]; tauto
  calc _ = A * ∑ ω : Vtx n → Fin N,
        ∏ v, (p (ω v) * if v ∈ R then ∏ i ∈ J with i ∈ C.members v, C.factor v (ω v) i else 1) := by
        rw [mul_sum]
        refine sum_congr rfl fun ω _ => ?_
        rw [h₁, prod_mul_distrib, Fintype.prod_ite_mem]
        ring
    _ = A * ∏ v ∈ R, lam ^ #{i ∈ J | i ∈ C.members v} := by
        rw [← Fintype.prod_sum fun (v : Vtx n) c =>
          p c * if v ∈ R then ∏ i ∈ J with i ∈ C.members v, C.factor v c i else 1]
        rw [prod_congr rfl fun v _ => h₂ v, Fintype.prod_ite_mem]
    _ = lam ^ (4 * #J) := by
        rw [h₃, hA, ← prod_mul_distrib, pow_mul, ← prod_const]
        refine prod_congr rfl fun i _ => ?_
        rw [← pow_add, Nat.sub_add_cancel (C.card_boxes_le R i)]

/-- **The random number `b_i`** of Lemma 3: the value after all boxes have been revealed. -/
def number [NeZero n] (ω : Vtx n → Fin N) (i : I) : ℝ := C.value univ ω i

/-- The same choices for other positions, for instance for a subset of them. -/
def comap {I' : Type*} [Fintype I'] (e : I' ↪ I) : BoxChoices (pos ∘ e) p lam D where
  members v := {i | e i ∈ C.members v}
  color := C.color
  factor v c i := C.factor v c (e i)
  near v i hi := C.near v (e i) ((mem_filter_univ i).mp hi)
  disjoint v v' h h' := disjoint_left.mpr fun i hi hi' =>
    disjoint_left.mp (C.disjoint v v' h h') ((mem_filter_univ i).mp hi) ((mem_filter_univ i).mp hi')
  abs_factor_le v c i := C.abs_factor_le v c (e i)
  moment v J hJ := by
    have h := C.moment v (J.map e) fun i hi => by
      obtain ⟨i', hi', rfl⟩ := mem_map.mp hi
      exact (mem_filter_univ i').mp (hJ hi')
    simpa only [prod_map, card_map] using h

theorem comap_value {I' : Type*} [Fintype I'] [DecidableEq I'] (e : I' ↪ I) (R : Finset (Vtx n))
    (ω : Vtx n → Fin N) (i : I') : (C.comap e).value R ω i = C.value R ω (e i) := by
  simp only [value, comap, mem_filter_univ]

end BoxChoices

/-! ### Exceptional groups -/

theorem clustered_mono {n : ℕ} {I : Type*} {pos : I → Vtx n} {exc exc' : Finset I} {d d' w w' : ℕ}
    (h : Clustered pos exc d w) (he : exc' ⊆ exc) (hd : d ≤ d') (hw : w' ≤ w) : Clustered pos exc' d' w' := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, fun i hi i' hi' => ⟨fun h => ((hg i (he hi) i' (he hi')).1 h).trans hd,
    fun h => hw.trans_lt ((hg i (he hi) i' (he hi')).2 h)⟩⟩

/-- **The path argument.** Suppose that every position `i` has a home, a set of positions that contains all
positions within the distance `d + w` of `i`, and that in every home the exceptional positions form groups of
diameter at most `d` at distances larger than `w`. Then all exceptional positions form such groups: a path of
exceptional positions with steps at most `w` stays in the home of its first position, and in one group there.
-/
theorem clustered_of_home {n : ℕ} {I : Type*} [Finite I] [DecidableEq I] {pos : I → Vtx n} {exc : Finset I}
    {d w : ℕ} (home : I → Finset I) (h₁ : ∀ i j, supDist (pos i) (pos j) ≤ d + w → j ∈ home i)
    (h₂ : ∀ i ∈ exc, Clustered pos {j ∈ exc | j ∈ home i} d w) : Clustered pos exc d w := by
  let r : I → I → Prop := fun i j => i ∈ exc ∧ j ∈ exc ∧ supDist (pos i) (pos j) ≤ w
  have hr : Symmetric r := fun i j ⟨hi, hj, h⟩ => ⟨hj, hi, SeparatedSigns.supDist_comm (pos i) _ ▸ h⟩
  let s : Setoid I :=
    ⟨Relation.ReflTransGen r, fun _ => .refl, fun h => h.symmetric hr, fun h h' => h.trans h'⟩
  obtain ⟨code, hcode⟩ := Countable.exists_injective_nat (Quotient s)
  refine ⟨fun i => code (Quotient.mk s i), fun i hi i' hi' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · -- a path stays in one group of the home of `i`
    have hpath : Relation.ReflTransGen r i i' := Quotient.exact (hcode h)
    obtain ⟨g, hg⟩ := h₂ i hi
    have h0 : i ∈ home i := h₁ i i (by rw [supDist_self]; exact Nat.zero_le _)
    have key : i' ∈ home i ∧ g i = g i' := by
      clear h hi'
      induction hpath with
      | refl => exact ⟨h0, rfl⟩
      | @tail j k _ hjk ih =>
        obtain ⟨hj, hk, hd⟩ := hjk
        obtain ⟨h₃, h₄⟩ := ih
        have h₅ := (hg i (mem_filter.mpr ⟨hi, h0⟩) j (mem_filter.mpr ⟨hj, h₃⟩)).1 h₄
        have h₆ := SeparatedSigns.supDist_triangle (pos i) (pos j) (pos k)
        have h₇ : k ∈ home i := h₁ i k (by omega)
        refine ⟨h₇, h₄.trans ?_⟩
        by_contra hne
        have := (hg j (mem_filter.mpr ⟨hj, h₃⟩) k (mem_filter.mpr ⟨hk, h₇⟩)).2 hne
        omega
    exact (hg i (mem_filter.mpr ⟨hi, h0⟩) i' (mem_filter.mpr ⟨hi', key.1⟩)).1 key.2
  · by_contra hd
    exact h (congrArg code (Quotient.sound (show Relation.ReflTransGen r i i' from
      .single ⟨hi, hi', not_lt.mp hd⟩)))

namespace RandomChoices

/-! ### The law of the choices -/

/-- Random numbers `t c i` in `[-1, 1]` for the positions of a torus, whose products have the means `ε ^ #J`,
and whose exceptional positions form separated groups. -/
structure IsSignLaw {m : ℕ} {T : Type*} {N : ℕ} (p : Fin N → ℝ) (t : Fin N → Vtx m × T → ℝ) (ε ζ : ℝ)
    (d w : ℕ) : Prop where
  abs_le : ∀ c i, |t c i| ≤ 1
  moment : ∀ J : Finset (Vtx m × T), ∑ c, p c * ∏ i ∈ J, t c i = ε ^ #J
  groups : ∀ c, ∃ g : Vtx m × T → ℕ, ∀ i i', ζ < |t c i| → ζ < |t c i'| →
    (g i = g i' → supDist i.1 i'.1 ≤ d) ∧ (g i ≠ g i' → w < supDist i.1 i'.1)

variable {T : Type*} [Fintype T] [DecidableEq T] {W d : ℕ} {ζ ε : ℝ}

/-- **The cited lemma on one torus**, with positive weights: Lemma 14 of `GibbsDepth` for the numbers
`ε_i = ε`. -/
theorem exists_signLaw (hW : 1 ≤ W) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / (4000 * ((Fintype.card T + 1) * (2 * W + 1) ^ 2)))
    (hd : 2 * ⌈2 * W * Real.log (1 / ζ)⌉₊ ≤ d) (m : ℕ) [NeZero m] :
    ∃ (N : ℕ) (p : Fin N → ℝ) (t : Fin N → Vtx m × T → ℝ),
      (∀ c, 0 < p c) ∧ IsSignLaw p t ε ζ d W := by
  have hκ : ∀ x : ZMod m × ZMod m, #{i : Vtx m × T | i.1 = x} ≤ Fintype.card T := fun x => by
    refine (card_le_card_of_injOn (t := (univ : Finset T)) Prod.snd (fun _ _ => mem_univ _)
      fun i hi j hj h => ?_).trans card_univ.le
    exact Prod.ext (((mem_filter_univ i).mp hi).trans ((mem_filter_univ j).mp hj).symm) h
  obtain ⟨n, w, t, hw, ht, hmom, hg⟩ := separated_signs_width hW (fun i : Vtx m × T => i.1) hκ hζ0 hζ1
    (ε := fun _ => ε) (fun _ => hε0) fun _ => hε1
  -- remove the weights that are zero
  let e : Fin (Fintype.card {j // 0 < w j}) ≃ {j // 0 < w j} := (Fintype.equivFin _).symm
  refine ⟨_, fun c => w (e c), fun c => t (e c), fun c => (e c).2, fun c i => ht _ i, fun J => ?_,
    fun c => ?_⟩
  · rw [e.sum_comp fun j : {j // 0 < w j} => w j * ∏ i ∈ J, t j i,
      ← Finset.sum_subtype {j | 0 < w j} (fun j => mem_filter_univ j) fun j => w j * ∏ i ∈ J, t j i,
      sum_filter_of_ne fun j _ h => (hw j).lt_of_ne fun h0 => h (by rw [← h0, zero_mul]), hmom J, prod_const]
  · obtain ⟨g, hg⟩ := hg (e c)
    exact ⟨g, fun i i' hi hi' => ⟨fun h => ((hg i i' hi hi').1 h).trans hd, (hg i i' hi hi').2⟩⟩

/-- A function of one coordinate has the same mean under a product law as under its marginal. -/
theorem sum_prod_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    (p : ∀ i, β i → ℝ) (hp : ∀ i, ∑ c, p i c = 1) (k : ι) (f : β k → ℝ) :
    ∑ x : ∀ i, β i, (∏ i, p i (x i)) * f (x k) = ∑ c, p k c * f c := by
  let q : ∀ i, β i → ℝ := Function.update p k fun c => p k c * f c
  have h₁ : ∀ x : ∀ i, β i, (∏ i, p i (x i)) * f (x k) = ∏ i, q i (x i) := fun x => by
    rw [← mul_prod_erase univ (fun i => p i (x i)) (mem_univ k),
      ← mul_prod_erase univ (fun i => q i (x i)) (mem_univ k)]
    have h₂ : ∏ i ∈ univ.erase k, q i (x i) = ∏ i ∈ univ.erase k, p i (x i) := prod_congr rfl fun i hi => by
      simp only [q]
      rw [Function.update_of_ne (ne_of_mem_erase hi)]
    rw [h₂]
    simp only [q, Function.update_self]
    ring
  rw [sum_congr rfl fun x _ => h₁ x, ← Fintype.prod_sum, ← mul_prod_erase univ _ (mem_univ k)]
  have h₃ : ∏ i ∈ univ.erase k, ∑ c, q i c = 1 := prod_eq_one fun i hi => by
    simp only [q]
    rw [Function.update_of_ne (ne_of_mem_erase hi), hp i]
  rw [h₃, mul_one]
  simp only [q, Function.update_self]

/-- **One alphabet for all small tori.** The choices for the tori of all sizes up to `M` are made at once and
independently. So the alphabet and the law depend only on the parameters and on `M`. -/
theorem exists_common_law (hW : 1 ≤ W) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / (4000 * ((Fintype.card T + 1) * (2 * W + 1) ^ 2)))
    (hd : 2 * ⌈2 * W * Real.log (1 / ζ)⌉₊ ≤ d) (M : ℕ) :
    ∃ (N : ℕ) (p : Fin N → ℝ), (∀ c, 0 < p c) ∧ ∑ c, p c = 1 ∧ ∀ (m : ℕ) [NeZero m], m ≤ M →
      ∃ t : Fin N → Vtx m × T → ℝ, IsSignLaw p t ε ζ d W := by
  choose N p t hp h using fun k : Fin M => exists_signLaw (T := T) hW hζ0 hζ1 hε0 hε1 hd (k + 1)
  have hp1 : ∀ k, ∑ c, p k c = 1 := fun k => by simpa using (h k).moment ∅
  let e : Fin (Fintype.card (∀ k, Fin (N k))) ≃ ∀ k, Fin (N k) := (Fintype.equivFin _).symm
  refine ⟨_, fun c => ∏ k, p k (e c k), fun c => prod_pos fun k _ => hp k _, ?_, fun m _ hm => ?_⟩
  · rw [e.sum_comp fun x : ∀ k, Fin (N k) => ∏ k, p k (x k), ← Fintype.prod_sum]
    exact prod_eq_one fun k _ => hp1 k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
    refine ⟨fun c => t ⟨k, hm⟩ (e c ⟨k, hm⟩), fun c i => (h ⟨k, hm⟩).abs_le _ i, fun J => ?_,
      fun c => (h ⟨k, hm⟩).groups (e c ⟨k, hm⟩)⟩
    rw [← (h ⟨k, hm⟩).moment J, ← sum_prod_mul p hp1 ⟨k, hm⟩ fun c => ∏ i ∈ J, t ⟨k, hm⟩ c i]
    exact e.sum_comp fun x : ∀ k, Fin (N k) => (∏ k, p k (x k)) * ∏ i ∈ J, t ⟨k, hm⟩ (x ⟨k, hm⟩) i

/-! ### Boxes from coordinates on an auxiliary torus -/

section Coordinates
variable {n M N : ℕ} [NeZero n] {I T : Type*} [Fintype I] [DecidableEq I] {pos : I → Vtx n} {p : Fin N → ℝ}
  {lam ζ : ℝ} {d W D : ℕ}

/-- **Boxes with coordinates.** Every box has coordinates in one auxiliary torus that are injective and
preserve the distances. All boxes use the same signs on the auxiliary torus, divided by two. -/
theorem exists_of_coordinates [DecidableEq T] {t : Fin N → Vtx M × T → ℝ} (h : IsSignLaw p t (2 * lam) ζ d W)
    (h₀ : 0 ≤ lam) (h₁ : lam ≤ 1 / 2) (members : Vtx n → Finset I) (color : Vtx n → Fin 4)
    (near : ∀ v, ∀ i ∈ members v, supDist v (pos i) ≤ D)
    (disjoint : ∀ v v', v ≠ v' → color v = color v' → Disjoint (members v) (members v'))
    (φ : Vtx n → I → Vtx M × T) (hinj : ∀ v, Set.InjOn (φ v) (members v))
    (hdist : ∀ v, ∀ i ∈ members v, ∀ j ∈ members v, supDist (φ v i).1 (φ v j).1 = supDist (pos i) (pos j))
    (home : I → Vtx n) (hhome : ∀ i j, supDist (pos i) (pos j) ≤ d + W → j ∈ members (home i)) :
    ∃ C : BoxChoices pos p lam D, ∀ ω, Clustered pos {i | ζ < |C.number ω i|} d W := by
  let C : BoxChoices pos p lam D :=
    { members := members
      color := color
      factor := fun v c i => t c (φ v i) / 2
      near := near
      disjoint := disjoint
      abs_factor_le := fun v c i => by
        rw [abs_div, abs_two]
        exact div_le_div_of_nonneg_right (h.abs_le c _) two_pos.le
      moment := fun v J hJ => by
        have h₂ : Set.InjOn (φ v) J := (hinj v).mono fun i hi => hJ hi
        have h₃ : ∀ c, p c * ∏ i ∈ J, t c (φ v i) / 2 = (2 ^ #J)⁻¹ * (p c * ∏ i ∈ J.image (φ v), t c i) := by
          intro c
          rw [prod_image h₂, prod_div_distrib, prod_const]
          ring
        rw [sum_congr rfl fun c _ => h₃ c, ← mul_sum, h.moment, card_image_of_injOn h₂, mul_pow,
          inv_mul_cancel_left₀ (by positivity)] }
  refine ⟨C, fun ω => clustered_of_home (fun i => members (home i)) hhome fun i _ => ?_⟩
  obtain ⟨g, hg⟩ := h.groups (ω (home i))
  have h₂ : ∀ j ∈ ({j ∈ ({i | ζ < |C.number ω i|} : Finset I) | j ∈ members (home i)} : Finset I),
      j ∈ members (home i) ∧ ζ < |t (ω (home i)) (φ (home i) j)| := fun j hj => by
    obtain ⟨hj, hj'⟩ := mem_filter.mp hj
    refine ⟨hj', ((mem_filter_univ j).mp hj).trans_le
      ((C.abs_value_le_factor h₀ h₁ (mem_univ _) hj' ω).trans ?_)⟩
    change |t (ω (home i)) (φ (home i) j) / 2| ≤ _
    rw [abs_div, abs_two]
    linarith [abs_nonneg (t (ω (home i)) (φ (home i) j))]
  refine ⟨fun j => g (φ (home i) j), fun j hj j' hj' => ?_⟩
  obtain ⟨h₃, h₄⟩ := h₂ j hj
  obtain ⟨h₅, h₆⟩ := h₂ j' hj'
  rw [← hdist _ j h₃ j' h₅]
  exact hg _ _ h₄ h₆

end Coordinates

/-! ### Relative coordinates -/

/-- Numbers below half of the length of a cycle have their usual distance on the cycle. -/
theorem cyc_natCast_sub {S M i j : ℕ} [NeZero M] (hS : 2 * S ≤ M) (hi : i < S) (hj : j < S) :
    cyc ((i : ZMod M) - (j : ZMod M)) = ((i : ℤ) - j).natAbs := by
  wlog h : j ≤ i generalizing i j
  · rw [SeparatedSigns.cyc_sub_comm, this hj hi (by omega)]
    omega
  have h₁ : (i : ZMod M).val = i := ZMod.val_natCast_of_lt (by omega)
  have h₂ : (j : ZMod M).val = j := ZMod.val_natCast_of_lt (by omega)
  rw [SeparatedSigns.cyc_sub_of_le (by rwa [h₁, h₂]), h₁, h₂]
  omega

/-- The coordinates of `x` relative to the corner `a`, on the torus of size `M`. -/
def shift {n : ℕ} (M : ℕ) (a x : Vtx n) : Vtx M := (((x.1 - a.1).val : ZMod M), ((x.2 - a.2).val : ZMod M))

/-- `x` lies in the square of side `S` at the corner `a`. -/
def InSquare {n : ℕ} (S : ℕ) (a x : Vtx n) : Prop := (x.1 - a.1).val < S ∧ (x.2 - a.2).val < S

/-- Relative coordinates preserve the distances in a square that is small compared with both tori. -/
theorem supDist_shift {n M S : ℕ} [NeZero n] [NeZero M] (hn : 2 * S ≤ n) (hM : 2 * S ≤ M) {a x y : Vtx n}
    (hx : InSquare S a x) (hy : InSquare S a y) : supDist (shift M a x) (shift M a y) = supDist x y := by
  have key : ∀ u v b : ZMod n, (u - b).val < S → (v - b).val < S →
      cyc (((u - b).val : ZMod M) - ((v - b).val : ZMod M)) = cyc (u - v) := fun u v b hu hv => by
    rw [cyc_natCast_sub hM hu hv, ← cyc_natCast_sub hn hu hv, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      sub_sub_sub_cancel_right]
  rw [supDist, supDist]
  exact congrArg₂ max (key _ _ _ hx.1 hy.1) (key _ _ _ hx.2 hy.2)

theorem shift_injective {n M S : ℕ} [NeZero n] (hM : 2 * S ≤ M) {a x y : Vtx n} (hx : InSquare S a x)
    (hy : InSquare S a y) (h : shift M a x = shift M a y) : x = y := by
  have key : ∀ u v b : ZMod n, (u - b).val < S → (v - b).val < S →
      ((u - b).val : ZMod M) = ((v - b).val : ZMod M) → u = v := fun u v b hu hv e => by
    have h₁ := CircAux.natCast_inj_of_lt (by omega : (u - b).val < M) (by omega : (v - b).val < M) e
    exact sub_left_injective (ZMod.val_injective n h₁)
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h
  exact Prod.ext (key _ _ _ hx.1 hy.1 h₁) (key _ _ _ hx.2 hy.2 h₂)

/-- A box lies in the square at its corner. -/
theorem inSquare_of_mem_box {n S n₁ n₂ : ℕ} {a b : ZMod n} (h₁ : n₁ ≤ S) (h₂ : n₂ ≤ S) (hS : S ≤ n)
    {x : Vtx n} (hx : x ∈ box a b n₁ n₂) : InSquare S (a, b) x := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_box.mp hx
  rw [InSquare]
  simp only [add_sub_cancel_left]
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
  omega

/-! ### The boxes on the mesh -/

section Boxes
variable {T : Type*} [Fintype T] [DecidableEq T] {N : ℕ} {p : Fin N → ℝ} {lam ζ : ℝ} {d W : ℕ}

/-- **A small torus** is a single box, at the vertex `0`. -/
theorem exists_small {n : ℕ} [NeZero n] {t : Fin N → Vtx n × T → ℝ} (h : IsSignLaw p t (2 * lam) ζ d W)
    (h₀ : 0 ≤ lam) (h₁ : lam ≤ 1 / 2) (hn : n ≤ 12 * (d + W)) :
    ∃ C : BoxChoices (Prod.fst : Vtx n × T → Vtx n) p lam (6 * (d + W)),
      ∀ ω, Clustered Prod.fst {i | ζ < |C.number ω i|} d W := by
  refine exists_of_coordinates h h₀ h₁ (fun v => if v = 0 then univ else ∅) (fun _ => 0) (fun v i _ => ?_)
    (fun v v' hne _ => ?_) (fun _ => id) (fun _ => Set.injOn_id _) (fun _ _ _ _ _ => rfl) (fun _ => 0)
    fun i j _ => by simp
  · have h₂ := cyc_le_half (v.1 - i.1.1)
    have h₃ := cyc_le_half (v.2 - i.1.2)
    exact max_le (by omega) (by omega)
  · dsimp only
    by_cases hv : v = 0
    · rw [if_neg fun hv' : v' = 0 => hne (hv.trans hv'.symm)]
      exact disjoint_empty_right _
    · rw [if_neg hv]
      exact disjoint_empty_left _

/-- The first vertex of the tile `k`, for `K` arcs on every axis. -/
def corner (n K : ℕ) (k : ℕ × ℕ) : Vtx n := ((arcStart n K k.1 : ZMod n), (arcStart n K k.2 : ZMod n))

theorem tileIdx_corner {n K : ℕ} [NeZero n] (hK : 1 ≤ K) (hKn : K ≤ n) {k : ℕ × ℕ} (hk : k ∈ tileIndices K) :
    tileIdx K (corner n K k) = k := by
  obtain ⟨h₁, h₂⟩ := mem_tileIndices.mp hk
  have hpos (i : ℕ) : 0 < arcLen n K i := (Nat.div_pos hKn hK).trans_le (le_arcLen n K i)
  exact Prod.ext ((arcIdx_eq_iff_exists hK h₁).mpr ⟨0, hpos _, by rw [Nat.cast_zero, add_zero]; rfl⟩)
    ((arcIdx_eq_iff_exists hK h₂).mpr ⟨0, hpos _, by rw [Nat.cast_zero, add_zero]; rfl⟩)

/-- **A large torus.** The boxes are the tiles of a checkerboard, enlarged by `d + W` on all sides. A box is
attached to the first vertex of its tile. -/
theorem exists_large (hW : 1 ≤ W) {n : ℕ} [NeZero n] [NeZero (12 * (d + W))]
    {t : Fin N → Vtx (12 * (d + W)) × T → ℝ} (h : IsSignLaw p t (2 * lam) ζ d W) (h₀ : 0 ≤ lam)
    (h₁ : lam ≤ 1 / 2) (hn : 12 * (d + W) ≤ n) :
    ∃ C : BoxChoices (Prod.fst : Vtx n × T → Vtx n) p lam (6 * (d + W)),
      ∀ ω, Clustered Prod.fst {i | ζ < |C.number ω i|} d W := by
  obtain ⟨R, hR⟩ : ∃ R, R = d + W := ⟨_, rfl⟩
  obtain ⟨K, h2, hK, hKn, hw, hw'⟩ := exists_arc_number_dvd (L := n) (m := 2) (w := 2 * R) (by omega)
    (by omega) (by omega)
  -- the box at a vertex
  let members : Vtx n → Finset (Vtx n × T) := fun v =>
    if v = corner n K (tileIdx K v) then
      ({i | i.1 ∈ TileProducts.region n K R (tileIdx K v)} : Finset (Vtx n × T)) else ∅
  have hmem : ∀ v i, i ∈ members v → v = corner n K (tileIdx K v) ∧
      i.1 ∈ TileProducts.region n K R (tileIdx K v) := fun v i hi => by
    simp only [members] at hi
    split_ifs at hi with hv
    · exact ⟨hv, (mem_filter_univ i).mp hi⟩
    · exact absurd hi (notMem_empty i)
  let color : Vtx n → Fin 4 := fun v => ⟨(tileIdx K v).1 % 2 + 2 * ((tileIdx K v).2 % 2), by omega⟩
  have hcol : ∀ v v', color v = color v' → tileIdx K v' ∈ TileProducts.colorIndices K (color v) := by
    intro v v' h
    have h : (tileIdx K v).1 % 2 + 2 * ((tileIdx K v).2 % 2) =
      (tileIdx K v').1 % 2 + 2 * ((tileIdx K v').2 % 2) := Fin.ext_iff.mp h
    refine TileProducts.mem_colorIndices.mpr ⟨tileIdx_mem hK v', ?_, ?_⟩ <;>
    · simp only [color]
      omega
  -- coordinates relative to the corner of the box
  let a : Vtx n → Vtx n := fun v => ((arcStart n K (tileIdx K v).1 : ℕ) - (R : ZMod n),
    (arcStart n K (tileIdx K v).2 : ℕ) - (R : ZMod n))
  have hsq : ∀ v i, i ∈ members v → InSquare (6 * R) (a v) i.1 := fun v i hi => by
    have hl₁ := arcLen_le hK n (tileIdx K v).1
    have hl₂ := arcLen_le hK n (tileIdx K v).2
    exact inSquare_of_mem_box (by omega) (by omega) (by omega) (hmem v i hi).2
  refine exists_of_coordinates h h₀ h₁ members color (fun v i hi => ?_) (fun v v' hne hc => ?_)
    (fun v i => (shift (12 * (d + W)) (a v) i.1, i.2)) (fun v i hi j hj e => ?_) (fun v i hi j hj => ?_)
    (fun i => corner n K (tileIdx K i.1)) fun i j hij => ?_
  · -- the box is near its vertex
    obtain ⟨y, hy, hxy⟩ := (TileProducts.mem_region hK hKn (tileIdx_mem hK v)).mp (hmem v i hi).2
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.mp hy
    have h₂ : supDist v y ≤ n / K :=
      max_le (cyc_le_of_arcIdx_eq hK e₁.symm) (cyc_le_of_arcIdx_eq hK e₂.symm)
    have h₃ := SeparatedSigns.supDist_triangle v y i.1
    rw [SeparatedSigns.supDist_comm y i.1] at h₃
    omega
  · -- boxes of one color are disjoint
    refine disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨e₁, h₂⟩ := hmem v i hi
    obtain ⟨e₂, h₃⟩ := hmem v' i hi'
    have h₄ := TileProducts.lt_dist_of_region (L := n) (g := 0) (e := R) hK hKn h2 (by omega) (hcol v v rfl)
      (hcol v v' hc) (fun e => hne (by rw [e₁, e₂, e])) h₂ h₃
    rw [Site.dist_self] at h₄
    exact lt_irrefl _ h₄
  · obtain ⟨h₂, h₃⟩ := Prod.ext_iff.mp e
    exact Prod.ext (shift_injective (S := 6 * R) (by omega) (hsq v i hi) (hsq v j hj) h₂) h₃
  · exact supDist_shift (S := 6 * R) (by omega) (by omega) (hsq v i hi) (hsq v j hj)
  · -- the home of `i` is the box of its tile
    have hk := tileIdx_mem hK i.1
    simp only [members]
    rw [tileIdx_corner hK hKn hk, if_pos rfl]
    refine (mem_filter_univ j).mpr ((TileProducts.mem_region hK hKn hk).mpr ⟨i.1, rfl, ?_⟩)
    rw [SeparatedSigns.supDist_comm, hR]
    exact hij

end Boxes

end RandomChoices

open RandomChoices in
/-- **Lemma 3** for a finite set `T` of positions at every vertex of the mesh and for a general separation
`W`. The alphabet `Fin N` and the law `p` of the choices depend only on the parameters, and not on the size
`n` of the mesh. -/
theorem exists_boxChoices (T : Type*) [Fintype T] [DecidableEq T] {W d : ℕ} (hW : 1 ≤ W) {ζ lam : ℝ}
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (h₀ : 0 ≤ lam)
    (h₁ : 2 * lam ≤ 1 / (4000 * ((Fintype.card T + 1) * (2 * W + 1) ^ 2)))
    (hd : 2 * ⌈2 * W * Real.log (1 / ζ)⌉₊ ≤ d) :
    ∃ (N : ℕ) (p : Fin N → ℝ), (∀ c, 0 < p c) ∧ ∑ c, p c = 1 ∧ ∀ (n : ℕ) [NeZero n],
      ∃ C : BoxChoices (Prod.fst : Vtx n × T → Vtx n) p lam (6 * (d + W)),
        ∀ ω, Clustered Prod.fst {i | ζ < |C.number ω i|} d W := by
  obtain ⟨N, p, hp, hp1, h⟩ := exists_common_law (T := T) hW hζ0 hζ1 (by positivity : 0 ≤ 2 * lam) h₁ hd
    (12 * (d + W))
  have h₂ : lam ≤ 1 / 2 := by
    have h₃ : 1 / (4000 * (((Fintype.card T : ℕ) + 1 : ℝ) * (2 * W + 1) ^ 2)) ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (by positivity)
      have h₄ : (1 : ℝ) ≤ (Fintype.card T : ℕ) + 1 := by
        linarith [(Nat.cast_nonneg (Fintype.card T) : (0 : ℝ) ≤ _)]
      have h₅ : (1 : ℝ) ≤ (2 * W + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg W : (0 : ℝ) ≤ _)])
      nlinarith [mul_le_mul h₄ h₅ zero_le_one (by linarith)]
    linarith
  refine ⟨N, p, hp, hp1, fun n _ => ?_⟩
  rcases le_total n (12 * (d + W)) with hn | hn
  · obtain ⟨t, ht⟩ := h n hn
    exact exists_small ht h₀ h₂ hn
  · haveI : NeZero (12 * (d + W)) := ⟨by omega⟩
    obtain ⟨t, ht⟩ := h (12 * (d + W)) le_rfl
    exact exists_large hW ht h₀ h₂ hn

/-! ### Consequences for the random numbers -/

/-- The law of the choices of all boxes, which are independent. -/
def choiceLaw {n N : ℕ} [NeZero n] (p : Fin N → ℝ) (ω : Vtx n → Fin N) : ℝ := ∏ v, p (ω v)

theorem choiceLaw_pos {n N : ℕ} [NeZero n] {p : Fin N → ℝ} (hp : ∀ c, 0 < p c) (ω : Vtx n → Fin N) :
    0 < choiceLaw p ω := prod_pos fun v _ => hp (ω v)

theorem sum_choiceLaw {n N : ℕ} [NeZero n] {p : Fin N → ℝ} (hp : ∑ c, p c = 1) :
    ∑ ω : Vtx n → Fin N, choiceLaw p ω = 1 := by
  simp only [choiceLaw]
  rw [← Fintype.prod_sum fun (_ : Vtx n) c => p c]
  exact prod_eq_one fun _ _ => hp

/-- There is at least one choice. -/
theorem nonempty_choices {N : ℕ} {p : Fin N → ℝ} (hp : ∑ c, p c = 1) : Nonempty (Fin N) := by
  by_contra h
  rw [not_nonempty_iff] at h
  simp at hp

namespace BoxChoices
variable {n : ℕ} {I : Type*} [DecidableEq I] {pos : I → Vtx n} {N : ℕ} {p : Fin N → ℝ} {lam : ℝ} {D : ℕ}
  (C : BoxChoices pos p lam D)

/-- **One color at a time.** If a set `S` of boxes of one color is revealed at once, the value at a position
of the box `v` in `S` changes only by the choice of this box. -/
theorem value_union_of_color {R S : Finset (Vtx n)} {v : Vtx n} (hv : v ∈ S)
    (hS : ∀ u ∈ S, C.color u = C.color v) {i : I} (hi : i ∈ C.members v) (ω : Vtx n → Fin N) :
    C.value (R ∪ S) ω i = C.value (insert v R) ω i := by
  have h : ({u ∈ R ∪ S | i ∈ C.members u} : Finset (Vtx n)) = {u ∈ insert v R | i ∈ C.members u} := by
    ext u
    simp only [mem_filter, mem_union, mem_insert]
    refine and_congr_left fun hu => ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with h | h
      · exact .inr h
      · refine .inl (by_contra fun hne => ?_)
        exact disjoint_left.mp (C.disjoint u v hne (hS u h)) hu hi
    · rcases h with rfl | h
      · exact .inr hv
      · exact .inl h
  rw [value, value, h]

variable [NeZero n]

/-- The random numbers are at most `1/16`. The paper needs only `1/2`. -/
theorem abs_number_le (h₀ : 0 ≤ lam) (h₁ : lam ≤ 1 / 2) (ω : Vtx n → Fin N) (i : I) :
    |C.number ω i| ≤ 1 / 16 := C.abs_value_le h₀ h₁ univ ω i

/-- **Eq. (29).** `E ∏_{i ∈ J} b_i = lam ^ (4 #J)` for every set `J` of positions. -/
theorem mean_prod_number (hp : ∑ c, p c = 1) (J : Finset I) :
    mean (choiceLaw p) (fun ω => ∏ i ∈ J, C.number ω i) = lam ^ (4 * #J) := C.moment_value hp univ J

/-- **Locality.** The random number at `i` depends only on the choices at the vertices within the distance `D`
of `i`, at most four of them. -/
theorem number_congr {ω ω' : Vtx n → Fin N} {i : I} (h : ∀ v, supDist v (pos i) ≤ D → ω v = ω' v) :
    C.number ω i = C.number ω' i := C.value_congr fun v _ hi => h v (C.near v i hi)

theorem comap_number {I' : Type*} [Fintype I'] [DecidableEq I'] (e : I' ↪ I) (ω : Vtx n → Fin N) (i : I') :
    (C.comap e).number ω i = C.number ω (e i) := C.comap_value e univ ω i

end BoxChoices

/-- Groups of a subset of the positions, or of positions with other names. -/
theorem clustered_comap {n : ℕ} {I I' : Type*} {pos : I → Vtx n} {exc : Finset I} {d w : ℕ}
    (h : Clustered pos exc d w) (e : I' → I) {exc' : Finset I'} (he : ∀ i ∈ exc', e i ∈ exc) :
    Clustered (pos ∘ e) exc' d w := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g ∘ e, fun i hi i' hi' => hg (e i) (he i hi) (e i') (he i' hi')⟩

/-- **The end points of edges.** The slack of two in the separation of the first ends gives the separation of
all ends. -/
theorem clustered_ends {n : ℕ} [NeZero n] {exc : Finset (Edg n)} {d w : ℕ}
    (h : Clustered Prod.fst exc d (w + 2)) :
    ∃ g : Edg n → ℕ, ∀ e ∈ exc, ∀ e' ∈ exc, ∀ x ∈ ({e.1, tip e} : Finset (Vtx n)),
      ∀ y ∈ ({e'.1, tip e'} : Finset (Vtx n)),
        (g e = g e' → supDist x y ≤ d + 2) ∧ (g e ≠ g e' → w < supDist x y) := by
  have htip : ∀ e : Edg n, ∀ x ∈ ({e.1, tip e} : Finset (Vtx n)), supDist e.1 x ≤ 1 := fun e x hx => by
    rcases mem_insert.mp hx with rfl | hx
    · rw [supDist_self]; exact zero_le_one
    · rw [mem_singleton.mp hx, SeparatedSigns.supDist_comm]
      obtain ⟨v, b⟩ := e
      have h₁ : ∀ a b : ZMod n, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → supDist (v + (a, b)) v ≤ 1 := by
        intro a b ha hb
        simpa using supDist_sub_le (v + (a, b)) ha hb
      cases b
      · exact h₁ 1 0 (.inr rfl) (.inl rfl)
      · exact h₁ 0 1 (.inl rfl) (.inr rfl)
  obtain ⟨g, hg⟩ := h
  refine ⟨g, fun e he e' he' x hx y hy => ?_⟩
  have a₁ := htip e x hx
  have a₂ := htip e' y hy
  have a₃ := SeparatedSigns.supDist_triangle x e.1 y
  have a₄ := SeparatedSigns.supDist_triangle e.1 e'.1 y
  have a₅ := SeparatedSigns.supDist_triangle e.1 x e'.1
  have a₆ := SeparatedSigns.supDist_triangle x y e'.1
  rw [SeparatedSigns.supDist_comm x e.1] at a₃
  rw [SeparatedSigns.supDist_comm y e'.1] at a₆
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (hg e he e' he').1 h
    omega
  · have := (hg e he e' he').2 h
    omega

namespace RandomChoices

/-! ### The numerical conditions -/

theorem size_le {l W κ : ℕ} (hl : 2 ≤ l) (hW : W ≤ 4 * l + 6) {lam : ℝ}
    (h : lam ≤ 1 / (2 * 10 ^ 6 * (κ + 1)) / l ^ 2) : 2 * lam ≤ 1 / (4000 * ((κ + 1) * (2 * W + 1) ^ 2)) := by
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hW' : (W : ℝ) ≤ 4 * l + 6 := by exact_mod_cast hW
  have hκ : (0 : ℝ) < κ + 1 := by positivity
  have h₁ : 4000 * (2 * (W : ℝ) + 1) ^ 2 ≤ 10 ^ 6 * (l : ℝ) ^ 2 := by
    have h₂ : (2 * (W : ℝ) + 1) ^ 2 ≤ (8 * l + 13) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  calc 2 * lam ≤ 2 * (1 / (2 * 10 ^ 6 * (κ + 1)) / l ^ 2) := by linarith
    _ = 1 / (10 ^ 6 * l ^ 2 * (κ + 1)) := by field_simp
    _ ≤ 1 / (4000 * ((κ + 1) * (2 * W + 1) ^ 2)) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        calc 4000 * ((κ + 1) * (2 * (W : ℝ) + 1) ^ 2) = 4000 * (2 * (W : ℝ) + 1) ^ 2 * (κ + 1) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h₁ hκ.le

theorem diam_le {W d : ℕ} {ζ c : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (h₁ : 4 * (W : ℝ) ≤ c) (h₂ : 2 ≤ c)
    (hd : c * (1 + Real.log (1 / ζ)) ≤ d) : 2 * ⌈2 * W * Real.log (1 / ζ)⌉₊ ≤ d := by
  have hlog : 0 < Real.log (1 / ζ) := Real.log_pos (by rw [lt_div_iff₀ hζ0]; linarith)
  have h₃ : (⌈2 * (W : ℝ) * Real.log (1 / ζ)⌉₊ : ℝ) < 2 * W * Real.log (1 / ζ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h₄ : (2 * ⌈2 * (W : ℝ) * Real.log (1 / ζ)⌉₊ : ℝ) ≤ d := by
    nlinarith [mul_le_mul_of_nonneg_right h₁ hlog.le]
  exact_mod_cast h₄

end RandomChoices

/-! ### Lemma 3 -/

open RandomChoices

/-- **Lemma 3**, for random numbers at the vertices of the mesh. -/
theorem random_choices_vertices {l d : ℕ} (hl : 2 ≤ l) {ζ lam : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (h₀ : 0 < lam)
    (h₁ : lam ≤ 1 / (4 * 10 ^ 6) / l ^ 2) (hd : 24 * l * (1 + Real.log (1 / ζ)) ≤ d) :
    ∃ (N : ℕ) (p : Fin N → ℝ), (∀ c, 0 < p c) ∧ ∑ c, p c = 1 ∧ ∀ (n : ℕ) [NeZero n],
      ∃ C : BoxChoices (id : Vtx n → Vtx n) p lam (6 * (d + (4 * l + 4))),
        ∀ ω, Clustered id {v | ζ < |C.number ω v|} d (4 * l + 4) := by
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨N, p, hp, hp1, h⟩ := exists_boxChoices Unit (W := 4 * l + 4) (d := d) (by omega) hζ0 hζ1 h₀.le
    (size_le hl (by omega) (h₁.trans_eq (by rw [Fintype.card_unit]; norm_num)))
    (diam_le hζ0 hζ1 (by push_cast; linarith) (by linarith) hd)
  refine ⟨N, p, hp, hp1, fun n _ => ?_⟩
  obtain ⟨C, hC⟩ := h n
  let e : Vtx n ↪ Vtx n × Unit := ⟨fun v => (v, ()), fun v v' h => congrArg Prod.fst h⟩
  refine ⟨C.comap e, fun ω => clustered_comap (hC ω) e fun v hv => ?_⟩
  exact (mem_filter_univ _).mpr (((mem_filter_univ v).mp hv).trans_eq (congrArg abs (C.comap_number e ω v)))

/-- **Lemma 3**, for random numbers on the edges of the mesh. The distances are those of the first ends of the
edges. The separation is larger by two than for the vertices, so that `clustered_ends` gives the separation
`4 l + 4` for all ends. -/
theorem random_choices_edges {l d : ℕ} (hl : 2 ≤ l) {ζ lam : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (h₀ : 0 < lam)
    (h₁ : lam ≤ 1 / (6 * 10 ^ 6) / l ^ 2) (hd : 28 * l * (1 + Real.log (1 / ζ)) ≤ d) :
    ∃ (N : ℕ) (p : Fin N → ℝ), (∀ c, 0 < p c) ∧ ∑ c, p c = 1 ∧ ∀ (n : ℕ) [NeZero n],
      ∃ C : BoxChoices (Prod.fst : Edg n → Vtx n) p lam (6 * (d + (4 * l + 6))),
        ∀ ω, Clustered Prod.fst {e | ζ < |C.number ω e|} d (4 * l + 6) := by
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  exact exists_boxChoices Bool (W := 4 * l + 6) (d := d) (by omega) hζ0 hζ1 h₀.le
    (size_le hl le_rfl (h₁.trans_eq (by rw [Fintype.card_bool]; norm_num)))
    (diam_le hζ0 hζ1 (by push_cast; linarith) (by linarith) hd)

end LocalExpectations
