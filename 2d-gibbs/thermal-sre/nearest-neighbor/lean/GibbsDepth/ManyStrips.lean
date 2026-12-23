import GibbsDepth.ManyStripsAux

/-!
# An entropy estimate for many strips with long interactions (Lemma 22)

Main results, for `K = ∑ e ∈ E, k e` on the ends `A`, `C` and any number of strips `B i`:

* `many_strips_decay`: Eq. (376), `F_K(X, Y) - P(K) ≤ C exp(-d⁵ / 2)` for all states `X` on `AB` and `Y` on
  `BC` with the same reduction to `B`. The constant `stripConst q κ C₀ C₁ c` depends only on the dimension `q`
  of a spin, the number `κ` of spins in an ordinary term, and the constants in the dimensions of the strips.
* `many_strips_decay_of_scale`: the same bound with the constant one, for `d ≥ stripScale q κ C₀ C₁ c`.
* `many_strips_cmi_decay`: the conditional mutual information `I(A : C | B)` of the Gibbs state of `K`.
* `StripSystem.pressure_bound`: the bound with explicit constants, for arbitrary dimensions and any time `T`.

The hypotheses are collected in `StripSystem`. `WithinSteps`, `ClearBall` and `CrossesCut` are defined in
`GibbsDepth/ManyStripsAux.lean`. `clearBall_of_dist` and `clearBall_of_strip` are criteria for `ClearBall`.

## Hypotheses

Large terms are arbitrary inside the ends and inside the chambers of a strip. Compared with the hypotheses
of the paper the following is not needed.

* No bound on the numbers of spins, terms and strips. Only the total norm of the ordinary terms that meet the
  strips enters.
* The balls around the crossing terms of the further cuts have to be ordinary and to avoid the ends, but they
  may contain crossing terms of other cuts. The balls at the reserve cut must not contain terms that cross
  the central cut.
* No condition on the balls around the terms that cross the central cut of a strip with large terms.
* An ordinary strip may contain large terms outside the balls around the terms that cross its cut.

## The proof

The proof follows the paper, with these changes.

* Instead of the interaction picture (381) the evolution `U` is compared with `U_L U_{L \ A}† U_{BC}`, where
  `L` is the part to the left of the central cuts. This is an operator on `AB` times an operator on `BC`. The
  derivative of the interpolation is `D_P(s)` for the crossing terms `P`, as in (382).
* The supremum `G(t)` runs over finite words of evolutions and pulses, and over the partitions `state J` in
  which the reserve cut is used in the strips `i ∈ J`.
* For (377) the crossing terms with ordinary balls are deleted from the evolution of the operator at the left
  end, because they almost commute with it. Then the iteration (379) runs over the exceptional terms alone,
  and no operator has to be localized in two chambers.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
namespace ManyStrips

/-! ## The geometry of the strips -/

section Definitions
variable {V : Type} {ι I : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The setting of Lemma 22: a Hamiltonian `∑ e ∈ E, k e` with ordinary and with large terms, and a partition
of the spins into the two ends `A`, `C` and the strips `B i`.

* `ord e` says that the term `e` is ordinary. All other terms are arbitrary.
* `ch v` is the number of the chamber of `v` inside its strip. An ordinary strip (`¬ big i`) has the left part
  `ch v = 0` and the right part `ch v ≠ 0`. A strip with large terms (`big i`) has the chambers `0, …, m + 2`.
  Its cut `j` lies between the chambers `j` and `j + 1`. The cuts `j < m` are the further cuts, `m` is the
  central cut and `m + 1` is the reserve cut.
* `exc e` marks the exceptional crossing terms at the further cuts and at the reserve cut.
* `h` and `H` are the radii of the balls around crossing terms, in steps between intersecting terms.
* `κ`, `d` and `tot` bound the number of spins in an ordinary term, the total norm of the ordinary terms at a
  spin, and the total norm of all ordinary terms that meet the strips. `βH` and `βh` bound the total norm of
  the exceptional terms at one further cut and at one reserve cut. -/
structure StripSystem (A C : Finset V) (E : Finset ι) (k : ι → Op V q) (S : ι → Finset V)
    (ord exc : ι → Prop) [DecidablePred ord] [DecidablePred exc] (B : I → Finset V) (big : I → Prop)
    (ch : V → ℕ) (κ m h H : ℕ) (d tot βh βH : ℝ) : Prop where
  herm : ∀ e ∈ E, (k e).IsHermitian
  supp : ∀ e ∈ E, SupportedOn (S e) (k e)
  /-- This field and the next four: the ends and the strips are disjoint and cover all spins. -/
  disj_ends : Disjoint A C
  disj_left : ∀ i, Disjoint (B i) A
  disj_right : ∀ i, Disjoint (B i) C
  disj_strips : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  cover : ∀ v, v ∈ A ∨ v ∈ C ∨ ∃ i, v ∈ B i
  /-- No term meets both ends or two strips. -/
  one_end : ∀ e ∈ E, Disjoint (S e) A ∨ Disjoint (S e) C
  one_strip : ∀ e ∈ E, ∀ i, ¬ Disjoint (S e) (B i) → S e ⊆ B i ∪ (A ∪ C)
  /-- Couplings between an end and a strip are ordinary. -/
  coupling : ∀ e ∈ E, ∀ i, ¬ Disjoint (S e) (B i) → ¬ S e ⊆ B i → ord e
  /-- The bounds on the ordinary terms that meet the strips. Terms inside the ends are not restricted. -/
  card_le : ∀ e ∈ E, ord e → ¬ S e ⊆ A ∪ C → #(S e) ≤ κ
  incident : ∀ v, v ∉ A → v ∉ C → ∑ e ∈ E with ord e ∧ v ∈ S e, ‖k e‖ ≤ d
  total : ∑ e ∈ E with ord e ∧ ¬ S e ⊆ A ∪ C, ‖k e‖ ≤ tot
  /-- Couplings to `A` meet the first chamber only, couplings to `C` meet the last one only. -/
  left_end : ∀ e ∈ E, ¬ Disjoint (S e) A → ∀ i, ∀ v ∈ S e, v ∈ B i → ch v = 0
  right_end : ∀ e ∈ E, ¬ Disjoint (S e) C → ∀ i, ∀ v ∈ S e, v ∈ B i →
    ch v ≠ 0 ∧ (big i → m + 2 ≤ ch v)
  /-- The balls around the terms that cross the cut of an ordinary strip. -/
  ordinary_cut : ∀ i, ¬ big i → ∀ e ∈ E, S e ⊆ B i → (∃ v ∈ S e, ch v = 0) → (∃ v ∈ S e, ch v ≠ 0) →
    ClearBall A C E S ord h e
  /-- A term meets at most two chambers, and they are consecutive. Crossing terms are ordinary. -/
  step : ∀ i, big i → ∀ e ∈ E, S e ⊆ B i → ∀ v ∈ S e, ∀ w ∈ S e, ch v ≤ ch w + 1
  cross_ord : ∀ i, big i → ∀ e ∈ E, ∀ j, CrossesCut S (B i) ch j e → ord e
  /-- The further cuts, with radius `H`. -/
  further_exc : ∀ i, big i → ∀ j < m, ∑ e ∈ E with exc e ∧ CrossesCut S (B i) ch j e, ‖k e‖ ≤ βH
  further_ball : ∀ i, big i → ∀ j < m, ∀ e ∈ E, ¬ exc e → CrossesCut S (B i) ch j e →
    ClearBall A C E S ord H e
  /-- The reserve cut, with radius `h`. -/
  reserve_exc : ∀ i, big i → ∑ e ∈ E with exc e ∧ CrossesCut S (B i) ch (m + 1) e, ‖k e‖ ≤ βh
  reserve_ball : ∀ i, big i → ∀ e ∈ E, ¬ exc e → CrossesCut S (B i) ch (m + 1) e →
    ClearBall A C E S ord h e ∧ ∀ f ∈ E, WithinSteps E S h e f → ¬ CrossesCut S (B i) ch m f

end Definitions

section States
variable {V : Type} {ι I : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

open Classical in
/-- The neighborhood of the reserve crossings of the strip `i` without the exceptional ones. -/
def nb (E : Finset ι) (S : ι → Finset V) (exc : ι → Prop) (B : I → Finset V) (ch : V → ℕ) (m h : ℕ)
    (i : I) : Finset V :=
  univ.filter fun v => ∃ o ∈ E, ¬ exc o ∧ CrossesCut S (B i) ch (m + 1) o ∧
    ∃ f ∈ E, WithinSteps E S h o f ∧ v ∈ S f

open Classical in
/-- The left end after the change of the partition in the strips `i ∈ J`. -/
def leftEnd (A : Finset V) (B : I → Finset V) (ch : V → ℕ) (m : ℕ) (Nb : I → Finset V) (J : Set I) :
    Finset V :=
  univ.filter fun v => v ∈ A ∨ ∃ i ∈ J, v ∈ B i ∧ ch v ≤ m + 1 ∧ v ∉ Nb i

open Classical in
/-- The right end after the change of the partition in the strips `i ∈ J`. -/
def rightEnd (C : Finset V) (B : I → Finset V) (ch : V → ℕ) (m : ℕ) (Nb : I → Finset V) (J : Set I) :
    Finset V :=
  univ.filter fun v => v ∈ C ∨ ∃ i ∈ J, v ∈ B i ∧ m + 2 ≤ ch v ∧ v ∉ Nb i

open Classical in
/-- The part of the system to the left of the cuts in use. -/
def cutL (A : Finset V) (B : I → Finset V) (big : I → Prop) (ch : V → ℕ) (m : ℕ) (J : Set I) : Finset V :=
  univ.filter fun v => v ∈ A ∨ ∃ i, v ∈ B i ∧ ch v ≤ if big i then (if i ∈ J then m + 1 else m) else 0

/-- The deleted terms: the exceptional reserve crossings of the strips `i ∈ J`. -/
def delX (S : ι → Finset V) (exc : ι → Prop) (B : I → Finset V) (ch : V → ℕ) (m : ℕ) (J : Set I) (e : ι) :
    Prop := exc e ∧ ∃ i ∈ J, CrossesCut S (B i) ch (m + 1) e

variable {A C : Finset V} {E : Finset ι} {k : ι → Op V q} {S : ι → Finset V} {ord exc : ι → Prop}
  {B : I → Finset V} {big : I → Prop} {ch : V → ℕ} {κ m h H : ℕ} {d tot βh βH : ℝ} {J : Set I} {v : V}
  {e : ι} {i : I}

theorem mem_nb : v ∈ nb E S exc B ch m h i ↔
    ∃ o ∈ E, ¬ exc o ∧ CrossesCut S (B i) ch (m + 1) o ∧ ∃ f ∈ E, WithinSteps E S h o f ∧ v ∈ S f := by
  simp [nb]

theorem mem_leftEnd {Nb : I → Finset V} :
    v ∈ leftEnd A B ch m Nb J ↔ v ∈ A ∨ ∃ i ∈ J, v ∈ B i ∧ ch v ≤ m + 1 ∧ v ∉ Nb i := by simp [leftEnd]

theorem mem_rightEnd {Nb : I → Finset V} :
    v ∈ rightEnd C B ch m Nb J ↔ v ∈ C ∨ ∃ i ∈ J, v ∈ B i ∧ m + 2 ≤ ch v ∧ v ∉ Nb i := by simp [rightEnd]

open Classical in
theorem mem_cutL : v ∈ cutL A B big ch m J ↔
    v ∈ A ∨ ∃ i, v ∈ B i ∧ ch v ≤ if big i then (if i ∈ J then m + 1 else m) else 0 := by simp [cutL]

theorem leftEnd_subset_cutL (hJ : ∀ i ∈ J, big i) {Nb : I → Finset V} :
    leftEnd A B ch m Nb J ⊆ cutL A B big ch m J := by
  intro v hv
  rcases mem_leftEnd.mp hv with h1 | ⟨i, hi, h1, h2, -⟩
  · exact mem_cutL.mpr (Or.inl h1)
  · refine mem_cutL.mpr (Or.inr ⟨i, h1, ?_⟩)
    rwa [if_pos (hJ i hi), if_pos hi]

namespace StripSystem
variable [DecidablePred ord] [DecidablePred exc]
  (hs : StripSystem A C E k S ord exc B big ch κ m h H d tot βh βH)
include hs

theorem strip_unique {j : I} (hi : v ∈ B i) (hj : v ∈ B j) : i = j := by
  by_contra hij
  exact Finset.disjoint_left.mp (hs.disj_strips i j hij) hi hj

/-- A chain of terms that avoids the ends stays in one strip. -/
theorem ball_subset_strip {n : ℕ} (hc : ClearBall A C E S ord n e) (heB : S e ⊆ B i) {f : ι} (hf : f ∈ E)
    (hn : WithinSteps E S n e f) : S f ⊆ B i := by
  have key : ∀ n' ≤ n, ∀ f ∈ E, WithinSteps E S n' e f → S f ⊆ B i := by
    intro n'
    induction n' with
    | zero => rintro _ f _ rfl; exact heB
    | succ n' ih =>
      intro hn' f hf hnear
      rcases hnear with h1 | ⟨g, hg, h1, h2⟩
      · exact ih (by omega) f hf h1
      · have h3 := ih (by omega) g hg h1
        obtain ⟨v, hv, hv'⟩ := Finset.not_disjoint_iff.mp h2
        have h4 : WithinSteps E S (n' + 1) e f := Or.inr ⟨g, hg, h1, h2⟩
        obtain ⟨-, h5, h6⟩ := hc f hf (h4.mono hn')
        have h7 := hs.one_strip f hf i (Finset.not_disjoint_iff.mpr ⟨v, hv', h3 hv⟩)
        intro w hw
        rcases mem_union.mp (h7 hw) with h8 | h8
        · exact h8
        · rcases mem_union.mp h8 with h9 | h9
          · exact absurd h9 (Finset.disjoint_left.mp h5 hw)
          · exact absurd h9 (Finset.disjoint_left.mp h6 hw)
  exact key n le_rfl f hf hn

/-- The balls around the reserve crossings do not cross the central cut. -/
theorem le_of_reserve_ball (hi : big i) (he : e ∈ E) (hexc : ¬ exc e)
    (hcr : CrossesCut S (B i) ch (m + 1) e) {f : ι} (hf : f ∈ E) (hn : WithinSteps E S h e f) :
    ∀ v ∈ S f, m + 1 ≤ ch v := by
  obtain ⟨hc, hcen⟩ := hs.reserve_ball i hi e he hexc hcr
  have key : ∀ n ≤ h, ∀ f ∈ E, WithinSteps E S n e f → ∀ v ∈ S f, m + 1 ≤ ch v := by
    intro n
    induction n with
    | zero =>
      rintro _ f _ rfl v hv
      obtain ⟨hB, -, y, hy, hy'⟩ := hcr
      have := hs.step i hi f he hB y hy v hv
      omega
    | succ n ih =>
      intro hn' f hf hnear
      rcases hnear with h1 | ⟨g, hg, h1, h2⟩
      · exact ih (by omega) f hf h1
      · have h3 := ih (by omega) g hg h1
        obtain ⟨v, hv, hv'⟩ := Finset.not_disjoint_iff.mp h2
        have h4 : WithinSteps E S h e f := (h1.step hg h2).mono hn'
        have h5 := hs.ball_subset_strip hc hcr.1 hf h4
        intro w hw
        by_contra h6
        have h7 := hs.step i hi f hf h5 v hv' w hw
        have h8 := h3 v hv
        exact hcen f hf h4 ⟨h5, ⟨w, hw, by omega⟩, v, hv', by omega⟩
  exact key h le_rfl f hf hn

theorem nb_subset (hi : big i) : nb E S exc B ch m h i ⊆ B i := by
  intro v hv
  obtain ⟨o, ho, h1, h2, f, hf, h3, h4⟩ := mem_nb.mp hv
  exact hs.ball_subset_strip (hs.reserve_ball i hi o ho h1 h2).1 h2.1 hf h3 h4

theorem le_of_mem_nb (hi : big i) (hv : v ∈ nb E S exc B ch m h i) : m + 1 ≤ ch v := by
  obtain ⟨o, ho, h1, h2, f, hf, h3, h4⟩ := mem_nb.mp hv
  exact hs.le_of_reserve_ball hi ho h1 h2 hf h3 v h4

/-! ### The partition after changes at the reserve cuts -/

variable (hJ : ∀ i ∈ J, big i)
include hJ

theorem disjoint_rightEnd_cutL {Nb : I → Finset V} :
    Disjoint (rightEnd C B ch m Nb J) (cutL A B big ch m J) := by
  refine Finset.disjoint_left.mpr fun v hv hv' => ?_
  rcases mem_rightEnd.mp hv with h1 | ⟨i, hi, h1, h2, -⟩
  · rcases mem_cutL.mp hv' with h3 | ⟨j, h3, -⟩
    · exact Finset.disjoint_left.mp hs.disj_ends h3 h1
    · exact Finset.disjoint_left.mp (hs.disj_right j) h3 h1
  · rcases mem_cutL.mp hv' with h3 | ⟨j, h3, h4⟩
    · exact Finset.disjoint_left.mp (hs.disj_left i) h1 h3
    · obtain rfl := hs.strip_unique h1 h3
      rw [if_pos (hJ i hi), if_pos hi] at h4
      omega

theorem disjoint_ends {Nb : I → Finset V} : Disjoint (leftEnd A B ch m Nb J) (rightEnd C B ch m Nb J) :=
  ((hs.disjoint_rightEnd_cutL hJ).mono_right (leftEnd_subset_cutL hJ)).symm

/-- A term that meets the left end lies to the left of the cuts. -/
theorem left_closed (he : e ∈ E) (hX : ¬ delX S exc B ch m J e)
    (hd : ¬ Disjoint (S e) (leftEnd A B ch m (nb E S exc B ch m h) J)) : S e ⊆ cutL A B big ch m J := by
  obtain ⟨x, hx, hxA⟩ := Finset.not_disjoint_iff.mp hd
  intro y hy
  rcases mem_leftEnd.mp hxA with h1 | ⟨i, hi, h1, h2, h3⟩
  · -- the term meets `A`
    have hdA : ¬ Disjoint (S e) A := Finset.not_disjoint_iff.mpr ⟨x, hx, h1⟩
    have hdC := (hs.one_end e he).resolve_left hdA
    rcases hs.cover y with h4 | h4 | ⟨j, h4⟩
    · exact mem_cutL.mpr (Or.inl h4)
    · exact absurd h4 (Finset.disjoint_left.mp hdC hy)
    · exact mem_cutL.mpr (Or.inr ⟨j, h4, by rw [hs.left_end e he hdA j y hy h4]; exact Nat.zero_le _⟩)
  · -- the term meets the part of the strip `i` that has been moved to the left end
    have hbi := hJ i hi
    have h4 := hs.one_strip e he i (Finset.not_disjoint_iff.mpr ⟨x, hx, h1⟩)
    have hdC : Disjoint (S e) C := by
      by_contra h5
      have := (hs.right_end e he h5 i x hx h1).2 hbi
      omega
    rcases mem_union.mp (h4 hy) with h5 | h5
    · refine mem_cutL.mpr (Or.inr ⟨i, h5, ?_⟩)
      rw [if_pos hbi, if_pos hi]
      by_contra h6
      have hdA : Disjoint (S e) A := by
        by_contra h7
        have := hs.left_end e he h7 i y hy h5
        omega
      have h7 : S e ⊆ B i := fun w hw => by
        rcases mem_union.mp (h4 hw) with h8 | h8
        · exact h8
        · rcases mem_union.mp h8 with h9 | h9
          · exact absurd h9 (Finset.disjoint_left.mp hdA hw)
          · exact absurd h9 (Finset.disjoint_left.mp hdC hw)
      have h8 := hs.step i hbi e he h7 y hy x hx
      have hcr : CrossesCut S (B i) ch (m + 1) e := ⟨h7, ⟨x, hx, by omega⟩, y, hy, by omega⟩
      by_cases h9 : exc e
      · exact hX ⟨h9, i, hi, hcr⟩
      · exact h3 (mem_nb.mpr ⟨e, he, h9, hcr, e, he, WithinSteps.refl _ _, hx⟩)
    · rcases mem_union.mp h5 with h6 | h6
      · exact mem_cutL.mpr (Or.inl h6)
      · exact absurd h6 (Finset.disjoint_left.mp hdC hy)

/-- A term that crosses the cuts has an ordinary ball that avoids the new ends, or it crosses the central cut
of a strip with large terms in which the partition is unchanged. -/
theorem crossing (he : e ∈ E) (hX : ¬ delX S exc B ch m J e) (hd : ¬ Disjoint (S e) (cutL A B big ch m J))
    (hL : ¬ S e ⊆ cutL A B big ch m J) :
    ord e ∧ Disjoint (S e) (leftEnd A B ch m (nb E S exc B ch m h) J) ∧ ∃ i, S e ⊆ B i ∧
      ((∀ f ∈ E, WithinSteps E S h e f → ord f ∧ Disjoint (S f) (leftEnd A B ch m (nb E S exc B ch m h) J) ∧
        Disjoint (S f) (rightEnd C B ch m (nb E S exc B ch m h) J)) ∨
      (big i ∧ i ∉ J ∧ CrossesCut S (B i) ch m e)) := by
  classical
  have hdA' : Disjoint (S e) (leftEnd A B ch m (nb E S exc B ch m h) J) := by
    by_contra h1; exact hL (hs.left_closed hJ he hX h1)
  have hdA : Disjoint (S e) A := hdA'.mono_right fun v hv => mem_leftEnd.mpr (Or.inl hv)
  obtain ⟨x, hx, hxL⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨y, hy, hyL⟩ := Finset.not_subset.mp hL
  obtain ⟨i, hxi, hxc⟩ : ∃ i, x ∈ B i ∧ ch x ≤ if big i then (if i ∈ J then m + 1 else m) else 0 := by
    rcases mem_cutL.mp hxL with h1 | h1
    · exact absurd h1 (Finset.disjoint_left.mp hdA hx)
    · exact h1
  have h4 := hs.one_strip e he i (Finset.not_disjoint_iff.mpr ⟨x, hx, hxi⟩)
  have hdC : Disjoint (S e) C := by
    by_contra h5
    obtain ⟨h6, h6'⟩ := hs.right_end e he h5 i x hx hxi
    split_ifs at hxc with hb
    · have := h6' hb; omega
    · have := h6' hb; omega
    · omega
  have h7 : S e ⊆ B i := fun w hw => by
    rcases mem_union.mp (h4 hw) with h8 | h8
    · exact h8
    · rcases mem_union.mp h8 with h9 | h9
      · exact absurd h9 (Finset.disjoint_left.mp hdA hw)
      · exact absurd h9 (Finset.disjoint_left.mp hdC hw)
  have hyc : ¬ ch y ≤ if big i then (if i ∈ J then m + 1 else m) else 0 := fun h8 =>
    hyL (mem_cutL.mpr (Or.inr ⟨i, h7 hy, h8⟩))
  by_cases hbi : big i
  · rw [if_pos hbi] at hxc hyc
    have h8 := hs.step i hbi e he h7 y hy x hx
    by_cases hi : i ∈ J
    · -- a crossing at the reserve cut
      rw [if_pos hi] at hxc hyc
      have hcr : CrossesCut S (B i) ch (m + 1) e := ⟨h7, ⟨x, hx, by omega⟩, y, hy, by omega⟩
      have hexc : ¬ exc e := fun h9 => hX ⟨h9, i, hi, hcr⟩
      obtain ⟨hc, -⟩ := hs.reserve_ball i hbi e he hexc hcr
      refine ⟨hs.cross_ord i hbi e he _ hcr, hdA', i, h7, Or.inl fun f hf hn => ⟨(hc f hf hn).1, ?_, ?_⟩⟩
      · refine Finset.disjoint_left.mpr fun v hv hv' => ?_
        rcases mem_leftEnd.mp hv' with h9 | ⟨j, hj, h9, -, h10⟩
        · exact Finset.disjoint_left.mp (hc f hf hn).2.1 hv h9
        · obtain rfl := hs.strip_unique (hs.ball_subset_strip hc h7 hf hn hv) h9
          exact h10 (mem_nb.mpr ⟨e, he, hexc, hcr, f, hf, hn, hv⟩)
      · refine Finset.disjoint_left.mpr fun v hv hv' => ?_
        rcases mem_rightEnd.mp hv' with h9 | ⟨j, hj, h9, -, h10⟩
        · exact Finset.disjoint_left.mp (hc f hf hn).2.2 hv h9
        · obtain rfl := hs.strip_unique (hs.ball_subset_strip hc h7 hf hn hv) h9
          exact h10 (mem_nb.mpr ⟨e, he, hexc, hcr, f, hf, hn, hv⟩)
    · rw [if_neg hi] at hxc hyc
      have hcr : CrossesCut S (B i) ch m e := ⟨h7, ⟨x, hx, by omega⟩, y, hy, by omega⟩
      exact ⟨hs.cross_ord i hbi e he _ hcr, hdA', i, h7, Or.inr ⟨hbi, hi, hcr⟩⟩
  · rw [if_neg hbi] at hxc hyc
    have hc := hs.ordinary_cut i hbi e he h7 ⟨x, hx, by omega⟩ ⟨y, hy, by omega⟩
    refine ⟨(hc e he (WithinSteps.refl _ _)).1, hdA', i, h7, Or.inl fun f hf hn => ⟨(hc f hf hn).1, ?_, ?_⟩⟩
    · refine Finset.disjoint_left.mpr fun v hv hv' => ?_
      rcases mem_leftEnd.mp hv' with h9 | ⟨j, hj, h9, -, -⟩
      · exact Finset.disjoint_left.mp (hc f hf hn).2.1 hv h9
      · exact hbi (hs.strip_unique (hs.ball_subset_strip hc h7 hf hn hv) h9 ▸ hJ j hj)
    · refine Finset.disjoint_left.mpr fun v hv hv' => ?_
      rcases mem_rightEnd.mp hv' with h9 | ⟨j, hj, h9, -, -⟩
      · exact Finset.disjoint_left.mp (hc f hf hn).2.2 hv h9
      · exact hbi (hs.strip_unique (hs.ball_subset_strip hc h7 hf hn hv) h9 ▸ hJ j hj)

/-! ### One strip in which the partition is unchanged -/

variable (hbi : big i) (hi : i ∉ J)
include hbi hi

omit hJ in
theorem leftPart_subset : (B i).filter (fun v => ch v ≤ m) ⊆
    cutL A B big ch m J \ leftEnd A B ch m (nb E S exc B ch m h) J := by
  intro v hv
  obtain ⟨h1, h2⟩ := mem_filter.mp hv
  refine mem_sdiff.mpr ⟨mem_cutL.mpr (Or.inr ⟨i, h1, by rwa [if_pos hbi, if_neg hi]⟩), fun h3 => ?_⟩
  rcases mem_leftEnd.mp h3 with h4 | ⟨j, hj, h4, -, -⟩
  · exact Finset.disjoint_left.mp (hs.disj_left i) h1 h4
  · exact hi (hs.strip_unique h1 h4 ▸ hj)

/-- A term to the left of the cuts that meets the left part of the strip `i` lies in this part, or it is a
coupling to `A`. -/
theorem leftPart_term (he : e ∈ E) (hL : S e ⊆ cutL A B big ch m J)
    (hd : ¬ Disjoint (S e) ((B i).filter fun v => ch v ≤ m)) :
    S e ⊆ (B i).filter (fun v => ch v ≤ m) ∪ A := by
  obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨h1, h2⟩ := mem_filter.mp hx'
  have h4 := hs.one_strip e he i (Finset.not_disjoint_iff.mpr ⟨x, hx, h1⟩)
  intro y hy
  rcases mem_union.mp (h4 hy) with h5 | h5
  · refine mem_union_left _ (mem_filter.mpr ⟨h5, ?_⟩)
    rcases mem_cutL.mp (hL hy) with h6 | ⟨j, h6, h7⟩
    · exact absurd h6 (Finset.disjoint_left.mp (hs.disj_left i) h5)
    · obtain rfl := hs.strip_unique h5 h6
      rwa [if_pos hbi, if_neg hi] at h7
  · rcases mem_union.mp h5 with h6 | h6
    · exact mem_union_right _ h6
    · exact absurd (hL hy) (Finset.disjoint_left.mp (hs.disjoint_rightEnd_cutL hJ (Nb := fun _ => ∅))
        (mem_rightEnd.mpr (Or.inl h6)))

omit hJ hi in
/-- The left part of the strip `i` belongs to the left end after the change of the partition in this strip. -/
theorem leftPart_subset_leftEnd : (B i).filter (fun v => ch v ≤ m) ⊆
    leftEnd A B ch m (nb E S exc B ch m h) (insert i J) := by
  intro v hv
  obtain ⟨h1, h2⟩ := mem_filter.mp hv
  refine mem_leftEnd.mpr (Or.inr ⟨i, Set.mem_insert _ _, h1, by omega, fun h3 => ?_⟩)
  have := hs.le_of_mem_nb hbi h3
  omega

end StripSystem

theorem leftEnd_mono {Nb : I → Finset V} {J J' : Set I} (hJ : J ⊆ J') :
    leftEnd A B ch m Nb J ⊆ leftEnd A B ch m Nb J' := fun v hv => by
  rcases mem_leftEnd.mp hv with h1 | ⟨i, hi, h1⟩
  · exact mem_leftEnd.mpr (Or.inl h1)
  · exact mem_leftEnd.mpr (Or.inr ⟨i, hJ hi, h1⟩)

theorem rightEnd_mono {Nb : I → Finset V} {J J' : Set I} (hJ : J ⊆ J') :
    rightEnd C B ch m Nb J ⊆ rightEnd C B ch m Nb J' := fun v hv => by
  rcases mem_rightEnd.mp hv with h1 | ⟨i, hi, h1⟩
  · exact mem_rightEnd.mpr (Or.inl h1)
  · exact mem_rightEnd.mpr (Or.inr ⟨i, hJ hi, h1⟩)

omit [Fintype V] [DecidableEq V] in
theorem delX_insert : delX S exc B ch m (insert i J) e ↔
    delX S exc B ch m J e ∨ exc e ∧ CrossesCut S (B i) ch (m + 1) e := by
  simp only [delX, Set.mem_insert_iff, exists_eq_or_imp]
  rw [and_or_left, or_comm]

end States

/-! ## The bound on the ordered norm -/

section Local
variable {V : Type} {ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q : ℕ}
  {F : Frame V ι} {σ : Ends V ι}

/-- An operator on `Λ` does not notice the evolution of the parts of `R` that are not connected to `Λ`. -/
theorem localize {Λ R : Finset V} (hΛ : Λ ⊆ R) (hA : Disjoint Λ σ.A) (hC : Disjoint Λ σ.C)
    (h : ∀ e, ¬ σ.X e → F.S e ⊆ R → F.S e ⊆ Λ ∨ Disjoint (F.S e) Λ) :
    ∀ w : List (Letter V ι q), AdmW F σ w → ∀ X, SupportedOn Λ X →
      (ev F R w)ᴴ * X * ev F R w = (ev F Λ w)ᴴ * X * ev F Λ w := by
  intro w
  induction w with
  | nil => intro _ X _; simp
  | cons l w ih =>
    intro hw X hX
    rw [admW_cons] at hw
    obtain ⟨hl, hw⟩ := hw
    have e1 : ∀ Z, (ev F Z (l :: w))ᴴ * X * ev F Z (l :: w) =
        (ev F Z w)ᴴ * ((op F Z l)ᴴ * X * op F Z l) * ev F Z w := fun Z => by
      simp only [ev_cons, conjTranspose_mul, Matrix.mul_assoc]
    have h2 : (op F R l)ᴴ * X * op F R l = (op F Λ l)ᴴ * X * op F Λ l ∧
        SupportedOn Λ ((op F Λ l)ᴴ * X * op F Λ l) := by
      cases l with
      | pulse Z₀ p =>
        refine ⟨?_, pulse_conj_supportedOn hl hA hC subset_rfl hX⟩
        change (if Z₀ ⊆ R then p else 1)ᴴ * X * (if Z₀ ⊆ R then p else 1) =
          (if Z₀ ⊆ Λ then p else 1)ᴴ * X * (if Z₀ ⊆ Λ then p else 1)
        by_cases h3 : Z₀ ⊆ Λ
        · rw [if_pos h3, if_pos (h3.trans hΛ)]
        · rw [if_neg h3]
          split_ifs with h4
          · have h5 : Disjoint Λ Z₀ := by
              rcases hl.small with h | h | h
              · exact hA.mono_right h
              · exact hC.mono_right h
              · obtain ⟨y, hy, hyL⟩ := Finset.not_subset.mp h3
                exact Finset.disjoint_right.mpr fun z hz => by rwa [Finset.card_le_one.mp h z hz y hy]
            rw [Matrix.mul_assoc, hX.mul_comm hl.supp h5, ← Matrix.mul_assoc,
              show pᴴ * p = 1 from Unitary.star_mul_self_of_mem hl.unit]
            simp
          · rfl
      | evol τ k =>
        obtain ⟨-, hk⟩ := hl
        have h3 := supportedOn_ex (gen_supportedOn hk Λ) τ
        refine ⟨?_, (h3.conjTranspose.mul hX).mul h3⟩
        simp only [op_evol]
        set K' := ∑ e with F.S e ⊆ R ∧ ¬ F.S e ⊆ Λ, k e with hK'
        have h4 : gen F R k = gen F Λ k + K' := by
          rw [hK', gen, gen]
          simp only [sum_filter]
          rw [← sum_add_distrib]
          refine sum_congr rfl fun e _ => ?_
          by_cases h5 : F.S e ⊆ Λ
          · simp [h5, h5.trans hΛ]
          · by_cases h6 : F.S e ⊆ R <;> simp [h5, h6]
        have h5 : ∀ O : Op V q, SupportedOn Λ O → Commute O K' := fun O hO => by
          refine Commute.sum_right _ _ _ fun e he => ?_
          obtain ⟨h6, h7⟩ := (mem_filter.mp he).2
          by_cases hXe : σ.X e
          · rw [hk.del e hXe]; exact Commute.zero_right _
          · exact hO.commute (hk.supp e) ((h e hXe h6).resolve_left h7).symm
        have h6 : K'.IsHermitian := by
          rw [IsHermitian, hK', conjTranspose_sum]
          exact sum_congr rfl fun e _ => (hk.herm e).eq
        rw [h4, ex_add_of_commute (h5 _ (gen_supportedOn hk Λ))]
        have h7 : Commute ((ex (gen F Λ k) τ)ᴴ * X * ex (gen F Λ k) τ) (ex K' τ) :=
          commute_ex_right (h5 _ ((h3.conjTranspose.mul hX).mul h3)) τ
        have h8 : (ex K' τ)ᴴ * ex K' τ = 1 := Unitary.star_mul_self_of_mem (ex_mem_unitary h6 τ)
        calc (ex (gen F Λ k) τ * ex K' τ)ᴴ * X * (ex (gen F Λ k) τ * ex K' τ)
            = (ex K' τ)ᴴ * ((ex (gen F Λ k) τ)ᴴ * X * ex (gen F Λ k) τ * ex K' τ) := by
              simp only [conjTranspose_mul, Matrix.mul_assoc]
          _ = _ := by rw [h7.eq, ← Matrix.mul_assoc, h8, Matrix.one_mul]
    rw [e1, e1, h2.1]
    exact ih hw _ h2.2

variable [NeZero q]

/-- The rate at a crossing term with an ordinary ball of radius `h`. -/
def ballErr (q κ : ℕ) (d T : ℝ) (h : ℕ) : ℝ :=
  κ * (2 * Real.exp (-h) * (speed q κ d * Real.exp (speed q κ d * T)))

omit [NeZero q] in
theorem ballErr_nonneg {κ : ℕ} {d T : ℝ} (hd : 0 ≤ d) (h : ℕ) : 0 ≤ ballErr q κ d T h := by
  unfold ballErr speed; positivity

open Classical in
/-- **Eq. (386).** The contribution of a crossing term with an ordinary ball. -/
theorem ball_crossing (hdis : Disjoint σ.A σ.C) {L : Finset V} {T G d : ℝ} {κ h : ℕ} {e : ι}
    (hCL : Disjoint σ.C L) (hh : 1 ≤ h) (hd : 0 ≤ d)
    (hG : ∀ w, AdmW F σ w → dur w ≤ T → nuS q hdis (ev F univ w) ≤ G)
    (hclear : ∀ f, WithinSteps univ F.S h e f → F.S f ⊆ L → ¬ Disjoint (F.S f) (L \ σ.A) →
      F.ord f ∧ F.S f ⊆ L \ σ.A)
    (hcard : ∀ e, F.ord e → #(F.S e) ≤ κ)
    (hinc : ∀ x ∈ L \ σ.A, ∑ e with F.ord e ∧ x ∈ F.S e, F.wt e ≤ d)
    (hwt : ∀ e, F.ord e → 0 ≤ F.wt e) (he : F.ord e) (hA : Disjoint (F.S e) σ.A) {P : Op V q}
    (hP : ProdU (F.S e ∩ L) P) {w : List (Letter V ι q)} {W : Op V q} (hw : AdmW F σ w)
    (hW : Pre F σ T (dur w) W) :
    nuS q hdis (W * tw P (ev F L w) (ev F (L \ σ.A) w)) ≤ dur w * (ballErr q κ d T h * G) := by
  have hwT : dur w ≤ T := by
    obtain ⟨w', h1, h2, -⟩ := hW
    linarith [h1.dur_nonneg]
  have hw0 := hw.dur_nonneg
  have hs : 0 ≤ speed q κ d := by unfold speed; positivity
  have hG0 : 0 ≤ G := (apply_nonneg (nuS q hdis) _).trans (hG [] admW_nil (by simpa using hw0.trans hwT))
  have hsub : L \ σ.A ⊆ σ.Aᶜ := fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
  have h1 := lr_ball (nuS q hdis) (Φ := Pre F σ T) (Z := L) (Z' := L \ σ.A) (Y := 1) (G := G) (d := d)
    (κ := κ) (n := h) (e₀ := e) hh hG0 hd (fun l v W hl hW => hW.mul_op hl L)
    (fun v W u x _ hu hux hW => hW.mul_site hu hux)
    (fun w W R hw hW hR hRZ => by
      refine (nuS_mul_le (hRZ.mono hsub) hR).trans ?_
      rw [Matrix.mul_one]
      have h2 : Pre F σ T (dur w + 0) W := by rwa [add_zero]
      obtain ⟨w', h3, h4, h5⟩ := h2.mul_ev L hw
      rw [h5]
      exact hG w' h3 (by linarith))
    sdiff_subset disjoint_sdiff_self_left (hCL.symm.mono_left sdiff_subset) hclear hcard hinc hwt
    (fun x _ f _ _ u _ => Commute.one_right u) hP
    (fun x hx => by
      obtain ⟨h2, h3⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨h2, mem_sdiff.mpr ⟨h3, Finset.disjoint_left.mp hA h2⟩⟩)
    ((card_le_card inter_subset_left).trans (hcard e he)) hw hW (R := 1)
    (norm_le_one_of_unitary (one_mem _)) (SupportedOn.one _)
  rw [Matrix.mul_one, Matrix.mul_one] at h1
  refine h1.trans ?_
  set s := speed q κ d
  have h2 : Real.exp (s * dur w) - 1 ≤ dur w * (s * Real.exp (s * T)) := by
    have h3 := Real.add_one_le_exp (-(s * dur w))
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (s * dur w)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h4
    have h5 : Real.exp (s * dur w) ≤ Real.exp (s * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hwT hs)
    have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hs hw0)
    nlinarith
  calc κ * (2 * G * Real.exp (-h) * (Real.exp (s * dur w) - 1))
      ≤ κ * (2 * G * Real.exp (-h) * (dur w * (s * Real.exp (s * T)))) := by gcongr
    _ = _ := by rw [ballErr]; ring

end Local

section Assembly
variable {V : Type} {ι I : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q : ℕ}
  {A C : Finset V} {k : ι → Op V q} {S : ι → Finset V} {ord exc : ι → Prop} {B : I → Finset V}
  {big : I → Prop} {ch : V → ℕ} {κ m h H : ℕ} {d tot βh βH : ℝ} {J : Set I} {i : I}

omit [Fintype ι] in
/-- The supports, the ordinary terms that meet the strips, and their norms. -/
def frame (A C : Finset V) (k : ι → Op V q) (S : ι → Finset V) (ord : ι → Prop) : Frame V ι :=
  ⟨S, fun e => ord e ∧ ¬ S e ⊆ A ∪ C, fun e => ‖k e‖⟩

/-- The ends and the deleted terms after the change of the partition in the strips `i ∈ J`. -/
def state (A C : Finset V) (S : ι → Finset V) (exc : ι → Prop) (B : I → Finset V) (ch : V → ℕ) (m h : ℕ)
    (J : Set I) : Ends V ι :=
  ⟨leftEnd A B ch m (nb univ S exc B ch m h) J, rightEnd C B ch m (nb univ S exc B ch m h) J,
    delX S exc B ch m J⟩

/-- The rate at a central crossing in a strip with large terms. -/
def bigErr (q κ : ℕ) (d tot βh βH T : ℝ) (H m : ℕ) : ℝ :=
  (q : ℝ) ^ (2 * κ) * tot * (commErr q κ d βH tot T H m *
    (4 * Real.exp (2 * ((q : ℝ) ^ (2 * κ) * βh) * T)))

namespace StripSystem
variable [DecidablePred ord] [DecidablePred exc]
  (hs : StripSystem A C univ k S ord exc B big ch κ m h H d tot βh βH)
include hs

open Classical in
theorem frame_incident (v : V) (hA : v ∉ A) (hC : v ∉ C) :
    ∑ e with (frame A C k S ord).ord e ∧ v ∈ (frame A C k S ord).S e, (frame A C k S ord).wt e ≤ d := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun _ _ _ => norm_nonneg _)
    (hs.incident v hA hC)
  obtain ⟨-, h1, h2⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_univ e, h1.1, h2⟩

open Classical in
theorem frame_total : ∑ e with (frame A C k S ord).ord e, (frame A C k S ord).wt e ≤ tot := by
  refine le_trans (le_of_eq ?_) hs.total
  exact sum_congr (filter_congr fun e _ => Iff.rfl) fun _ _ => rfl

theorem frame_card (e : ι) (he : (frame A C k S ord).ord e) : #((frame A C k S ord).S e) ≤ κ :=
  hs.card_le e (mem_univ e) he.1 he.2

theorem tot_nonneg : 0 ≤ tot := (sum_nonneg fun _ _ => norm_nonneg _).trans hs.total

variable [NeZero q]

open Classical in
/-- **Eq. (384).** The contribution of a central crossing in a strip with large terms. -/
theorem big_crossing (hd : 0 ≤ d) (hH : 1 ≤ H) (hβH : 0 ≤ βH) (hJ : ∀ i ∈ J, big i) (hbi : big i)
    (hi : i ∉ J) {T G : ℝ}
    (hdis : Disjoint (state A C S exc B ch m h J).A (state A C S exc B ch m h J).C)
    (hdis' : Disjoint (state A C S exc B ch m h (insert i J)).A (state A C S exc B ch m h (insert i J)).C)
    (hG : ∀ w, AdmW (frame A C k S ord) (state A C S exc B ch m h (insert i J)) w → dur w ≤ T →
      nuS q hdis' (ev (frame A C k S ord) univ w) ≤ G) {e : ι} (hcr : CrossesCut S (B i) ch m e) {P : Op V q}
    (hP : ProdU (S e ∩ cutL A B big ch m J) P) {w : List (Letter V ι q)} {W : Op V q}
    (hw : AdmW (frame A C k S ord) (state A C S exc B ch m h J) w)
    (hW : Pre (frame A C k S ord) (state A C S exc B ch m h J) T (dur w) W) :
    nuS q hdis (W * tw P (ev (frame A C k S ord) (cutL A B big ch m J) w)
      (ev (frame A C k S ord) (cutL A B big ch m J \ (state A C S exc B ch m h J).A) w)) ≤
        dur w * (bigErr q κ d tot βh βH T H m * G) := by
  set F := frame A C k S ord with hF
  set σ := state A C S exc B ch m h J with hσ
  set L := cutL A B big ch m J with hL
  set Λ := (B i).filter fun v => ch v ≤ m with hΛ
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hwT : dur w ≤ T := by
    obtain ⟨w', h1, h2, -⟩ := hW
    linarith [h1.dur_nonneg]
  have hT : 0 ≤ T := hw.dur_nonneg.trans hwT
  have hG0 : 0 ≤ G := (apply_nonneg (nuS q hdis') _).trans (hG [] admW_nil (by simpa using hT))
  have htot0 := hs.tot_nonneg
  have hΛL : Λ ⊆ L \ σ.A := hs.leftPart_subset hbi hi
  have hΛA : Disjoint Λ σ.A := disjoint_sdiff_self_left.mono_left hΛL
  have hCL : Disjoint σ.C L := hs.disjoint_rightEnd_cutL hJ
  have hΛC : Disjoint Λ σ.C := (hCL.mono_right (hΛL.trans sdiff_subset)).symm
  have hΛB : Λ ⊆ B i := filter_subset _ _
  have hAσ : A ⊆ σ.A := fun v hv => mem_leftEnd.mpr (Or.inl hv)
  have hJ' : ∀ j ∈ insert i J, big j := fun j hj => by
    rcases Set.mem_insert_iff.mp hj with rfl | hj
    exacts [hbi, hJ j hj]
  -- the tested operator acts on the last chamber
  have hPs : SupportedOn (Λ.filter fun v => m ≤ ch v) P := by
    refine hP.supportedOn.mono fun v hv => ?_
    obtain ⟨hv1, hv2⟩ := mem_inter.mp hv
    obtain ⟨hB, -, y, hy, hy'⟩ := hcr
    have h1 := hs.step i hbi e (mem_univ e) hB y hy v hv1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hB hv1, ?_⟩, by omega⟩
    rcases mem_cutL.mp hv2 with h2 | ⟨j, h2, h3⟩
    · exact absurd h2 (Finset.disjoint_left.mp (hs.disj_left i) (hB hv1))
    · obtain rfl := hs.strip_unique (hB hv1) h2
      rwa [if_pos hbi, if_neg hi] at h3
  have hPΛ : SupportedOn Λ P := hPs.mono (filter_subset _ _)
  have hloc : ∀ e, ¬ σ.X e → F.S e ⊆ L \ σ.A → F.S e ⊆ Λ ∨ Disjoint (F.S e) Λ := by
    intro e _ he
    by_cases h1 : Disjoint (F.S e) Λ
    · exact Or.inr h1
    · left
      have h2 := hs.leftPart_term hJ hbi hi (mem_univ e) (he.trans sdiff_subset) h1
      intro v hv
      rcases mem_union.mp (h2 hv) with h3 | h3
      · exact h3
      · exact absurd (hAσ h3) (mem_sdiff.mp (he hv)).2
  set μ := (q : ℝ) ^ (2 * κ) * βh with hμ
  set b := commErr q κ d βH tot T H m * (4 * G * Real.exp (2 * μ * T)) with hb
  have hce : 0 ≤ commErr q κ d βH tot T H m := by
    have : 0 ≤ speed q κ d := by unfold speed; positivity
    unfold commErr; positivity
  have hb0 : 0 ≤ b := by positivity
  -- the exceptional reserve crossings of this strip
  obtain ⟨D, hD⟩ : ∃ D : ι → Prop, ∀ e, D e ↔ exc e ∧ CrossesCut S (B i) ch (m + 1) e := ⟨_, fun _ => Iff.rfl⟩
  have key := big_cross (F := F) (σ := σ) (nuS q hdis) (L := L) (T := T)
    (ζ := (q : ℝ) ^ (2 * κ) * tot * b) hCL (hPΛ.mono hΛL) (fun w₁ w₂ W k' hw₁ hw₂ hk' hdur hW => by
      rw [localize hΛL hΛA hΛC hloc w₁ hw₁ P hPΛ]
      set X₁ := (ev F Λ w₁)ᴴ * P * ev F Λ w₁ with hX₁
      have hX₁s : SupportedOn Λ X₁ :=
        ((hw₁.ev_supportedOn Λ).conjTranspose.mul hPΛ).mul (hw₁.ev_supportedOn Λ)
      have hw₁T : dur w₁ ≤ T := by linarith [hw₂.dur_nonneg]
      have hK : gen F L k' - gen F (L \ σ.A) k' =
          ∑ e, if F.S e ⊆ L ∧ ¬ F.S e ⊆ L \ σ.A then k' e else 0 := by
        simp only [gen, sum_filter]
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun e _ => ?_
        by_cases h1 : F.S e ⊆ L \ σ.A
        · rw [if_pos h1, if_pos (h1.trans sdiff_subset), sub_self, if_neg fun h => h.2 h1]
        · by_cases h2 : F.S e ⊆ L <;> simp [h1, h2]
      have hsum : W * ((gen F L k' - gen F (L \ σ.A) k') * X₁ - X₁ * (gen F L k' - gen F (L \ σ.A) k')) *
          ev F L w₂ = ∑ e, W * ((if F.S e ⊆ L ∧ ¬ F.S e ⊆ L \ σ.A then k' e else 0) * X₁ -
            X₁ * (if F.S e ⊆ L ∧ ¬ F.S e ⊆ L \ σ.A then k' e else 0)) * ev F L w₂ := by
        rw [hK, sum_mul, mul_sum, ← sum_sub_distrib, mul_sum, sum_mul]
      rw [hsum]
      refine (seminorm_sum_le _ _ _).trans ?_
      have hterm : ∀ e, nuS q hdis (W * ((if F.S e ⊆ L ∧ ¬ F.S e ⊆ L \ σ.A then k' e else 0) * X₁ -
            X₁ * (if F.S e ⊆ L ∧ ¬ F.S e ⊆ L \ σ.A then k' e else 0)) * ev F L w₂) ≤
          if F.ord e then (q : ℝ) ^ (2 * κ) * F.wt e * b else 0 := by
        intro e
        have hrhs : 0 ≤ if F.ord e then (q : ℝ) ^ (2 * κ) * F.wt e * b else 0 := by
          split_ifs
          · have : 0 ≤ F.wt e := norm_nonneg _
            positivity
          · exact le_rfl
        have hz : nuS q hdis (W * ((0 : Op V q) * X₁ - X₁ * 0) * ev F L w₂) = 0 := by simp
        by_cases h1 : F.S e ⊆ L ∧ ¬ F.S e ⊆ L \ σ.A
        swap
        · rw [if_neg h1, hz]; exact hrhs
        rw [if_pos h1]
        by_cases hX : σ.X e
        · rw [hk'.del e hX, hz]; exact hrhs
        by_cases h2 : Disjoint (F.S e) Λ
        · rw [((hk'.supp e).commute hX₁s h2).eq, sub_self, Matrix.mul_zero, Matrix.zero_mul, map_zero]
          exact hrhs
        -- the term couples the strip to the end `A`
        have h3 : S e ⊆ Λ ∪ A := hs.leftPart_term hJ hbi hi (mem_univ e) h1.1 h2
        obtain ⟨a, ha, haA⟩ : ∃ a ∈ S e, a ∈ A := by
          obtain ⟨a, ha, ha'⟩ := Finset.not_subset.mp h1.2
          refine ⟨a, ha, (mem_union.mp (h3 ha)).resolve_left fun h4 => ha' (hΛL h4)⟩
        obtain ⟨x, hx, hxΛ⟩ := Finset.not_disjoint_iff.mp h2
        have hdA : ¬ Disjoint (S e) A := Finset.not_disjoint_iff.mpr ⟨a, ha, haA⟩
        have hord : F.ord e := by
          refine ⟨hs.coupling e (mem_univ e) i (Finset.not_disjoint_iff.mpr ⟨x, hx, hΛB hxΛ⟩) fun h4 => ?_,
            fun h4 => ?_⟩
          · exact Finset.disjoint_left.mp (hs.disj_left i) (h4 ha) haA
          · rcases mem_union.mp (h4 hx) with h5 | h5
            · exact Finset.disjoint_left.mp (hs.disj_left i) (hΛB hxΛ) h5
            · exact Finset.disjoint_left.mp (hs.disj_right i) (hΛB hxΛ) h5
        rw [if_pos hord]
        have h4 := seminorm_expand (nuS q hdis) (hk'.supp e) (hs.frame_card e hord)
          (T := fun O => W * (O * X₁ - X₁ * O) * ev F L w₂)
          ⟨fun O O' => by simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul]; abel,
            fun c O => by simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]⟩
          (b := b) fun P' hP' => by
            obtain ⟨P₁, P₂, h5, h6, rfl⟩ := hP'.split Λ
            have h7 : S e \ Λ ⊆ A := fun v hv =>
              (mem_union.mp (h3 (mem_sdiff.mp hv).1)).resolve_left (mem_sdiff.mp hv).2
            have h8 : Commute P₂ X₁ :=
              h6.supportedOn.commute hX₁s (disjoint_sdiff_self_left : Disjoint (S e \ Λ) Λ)
            have h9 : P₁ * P₂ * X₁ - X₁ * (P₁ * P₂) = (P₁ * X₁ - X₁ * P₁) * P₂ := by
              rw [Matrix.mul_assoc, h8.eq, Matrix.sub_mul]
              simp only [Matrix.mul_assoc]
            beta_reduce
            rw [h9]
            -- the commutator is small
            have h10 := commutator_bound (F := F) (σ := σ) (Λ := Λ) (ch := ch) (M := m) (H := H) (κ := κ)
              (d := d) (β := βH) (tot := tot) (T := T) (exc := exc) (Y := P₁) (X₀ := P) (f₀ := e) hH hd hβH
              hΛA hΛC hs.frame_card (fun _ _ => norm_nonneg _)
              (fun v hv => hs.frame_incident v
                (Finset.disjoint_left.mp (hs.disj_left i) (hΛB hv))
                (Finset.disjoint_left.mp (hs.disj_right i) (hΛB hv)))
              hs.frame_total
              (fun e _ he v hv w hw => hs.step i hbi e (mem_univ e) (he.trans hΛB) v hv w hw)
              (fun j hj e' _ hcr' => by
                have hcr2 : CrossesCut S (B i) ch j e' := ⟨hcr'.1.trans hΛB, hcr'.2⟩
                have hne : ∀ f, S f ⊆ Λ → (S f).Nonempty → ¬ S f ⊆ A ∪ C := fun f hf ⟨v, hv⟩ h11 => by
                  rcases mem_union.mp (h11 hv) with h12 | h12
                  · exact Finset.disjoint_left.mp (hs.disj_left i) (hΛB (hf hv)) h12
                  · exact Finset.disjoint_left.mp (hs.disj_right i) (hΛB (hf hv)) h12
                obtain ⟨v, hv, -⟩ := hcr'.2.1
                refine ⟨⟨hs.cross_ord i hbi e' (mem_univ e') j hcr2, hne e' hcr'.1 ⟨v, hv⟩⟩,
                  fun hexc => ⟨fun f hf hfΛ hfn => ⟨?_, hne f hfΛ hfn⟩, fun hf => ?_⟩⟩
                · exact (hs.further_ball i hbi j hj e' (mem_univ e') hexc hcr2 f (mem_univ f) hf).1
                · exact hdA (hs.further_ball i hbi j hj e' (mem_univ e') hexc hcr2 e (mem_univ e) hf).2.1)
              (fun j hj => by
                refine le_trans (sum_le_sum_of_subset_of_nonneg (fun e' he' => ?_)
                  fun _ _ _ => norm_nonneg _) (hs.further_exc i hbi j hj)
                obtain ⟨-, -, h11, h12⟩ := mem_filter.mp he'
                exact mem_filter.mpr ⟨mem_univ e', h11, h12.1.trans hΛB, h12.2⟩)
              (h5.supportedOn.mono inter_subset_left)
              (h5.supportedOn.mono fun v hv => by
                obtain ⟨hv1, hv2⟩ := mem_inter.mp hv
                exact mem_filter.mpr ⟨hv2, hs.left_end e (mem_univ e) hdA i v hv1 (hΛB hv2)⟩)
              (norm_le_one_of_unitary h5.mem_unitary) hPs (norm_le_one_of_unitary hP.mem_unitary) hw₁ hw₁T
            have h11 : ‖(P₁ * X₁ - X₁ * P₁) * P₂‖ ≤ commErr q κ d βH tot T H m := by
              rw [CStarRing.norm_mul_mem_unitary _ h6.mem_unitary, norm_sub_rev]
              exact h10
            have h12 : SupportedOn (state A C S exc B ch m h (insert i J)).A
                ((P₁ * X₁ - X₁ * P₁) * P₂) := by
              have h13 : Λ ⊆ (state A C S exc B ch m h (insert i J)).A := hs.leftPart_subset_leftEnd hbi
              have h14 : A ⊆ (state A C S exc B ch m h (insert i J)).A :=
                fun v hv => mem_leftEnd.mpr (Or.inl hv)
              have h15 := h5.supportedOn.mono (inter_subset_right.trans h13)
              have h16 := hX₁s.mono h13
              exact ((h15.mul h16).sub (h16.mul h15)).mul (h6.supportedOn.mono (h7.trans h14))
            have h17 := insertion (F := F) (σ := σ) hdis hdis' (leftEnd_mono (Set.subset_insert i J))
              (rightEnd_mono (Set.subset_insert i J)) (D := D) (T := T) (G := G) (β := βh) (κ := κ) hG0
              (fun e' he' _ => by
                have he'' := ((hD e').mp he').2
                obtain ⟨v, hv, -⟩ := he''.2.1
                have hvB := he''.1 hv
                refine ⟨hs.cross_ord i hbi e' (mem_univ e') _ he'', fun h18 => ?_⟩
                rcases mem_union.mp (h18 hv) with h19 | h19
                · exact Finset.disjoint_left.mp (hs.disj_left i) hvB h19
                · exact Finset.disjoint_left.mp (hs.disj_right i) hvB h19)
              hs.frame_card (fun _ _ => norm_nonneg _)
              (by
                refine le_trans (sum_le_sum_of_subset_of_nonneg (fun e' he' => ?_)
                  fun _ _ _ => norm_nonneg _) (hs.reserve_exc i hbi)
                exact mem_filter.mpr ⟨mem_univ e', (hD e').mp (mem_filter.mp he').2.2⟩)
              (fun w' hw' hw'T => by
                refine hG w' ?_ hw'T
                have h18 : (state A C S exc B ch m h (insert i J)).X = fun e => σ.X e ∨ D e :=
                  funext fun e => propext (delX_insert.trans (or_congr Iff.rfl (hD e).symm))
                have h19 : state A C S exc B ch m h (insert i J) =
                    ⟨(state A C S exc B ch m h (insert i J)).A, (state A C S exc B ch m h (insert i J)).C,
                      fun e => σ.X e ∨ D e⟩ := by
                  rw [← h18]
                rwa [h19])
              (L := L) h12 hW hw₂
            refine h17.trans ?_
            rw [hb]
            exact mul_le_mul_of_nonneg_right h11 (by positivity)
        refine h4.trans ?_
        have := hk'.le e hord
        gcongr
      refine (sum_le_sum fun e _ => hterm e).trans ?_
      rw [← sum_filter, ← sum_mul, ← mul_sum]
      gcongr
      exact hs.frame_total) w hw [] W admW_nil (by simpa using hwT) hW
  simp only [ev_nil, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at key
  refine key.trans_eq ?_
  rw [hb, bigErr]
  ring

end StripSystem

end Assembly

section Bound
variable {V : Type} {ι I : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q : ℕ} [NeZero q]
  {A C : Finset V} {k : ι → Op V q} {S : ι → Finset V} {ord exc : ι → Prop} {B : I → Finset V}
  {big : I → Prop} {ch : V → ℕ} {κ m h H : ℕ} {d tot βh βH : ℝ} {J : Set I} {i : I}

/-- The constant in the quadratic bound (387). -/
def stripErr (q κ : ℕ) (d tot βh βH T : ℝ) (h H m : ℕ) : ℝ :=
  (q : ℝ) ^ (2 * κ) * tot * (ballErr q κ d T h + bigErr q κ d tot βh βH T H m)

omit [NeZero q] in
theorem bigErr_nonneg (hd : 0 ≤ d) (htot : 0 ≤ tot) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ bigErr q κ d tot βh βH T H m := by
  have : 0 ≤ speed q κ d := by unfold speed; positivity
  unfold bigErr commErr; positivity

namespace StripSystem
variable [DecidablePred ord] [DecidablePred exc]
  (hs : StripSystem A C univ k S ord exc B big ch κ m h H d tot βh βH)
include hs

omit [NeZero q] in
theorem state_disjoint (hJ : ∀ i ∈ J, big i) :
    Disjoint (state A C S exc B ch m h J).A (state A C S exc B ch m h J).C := hs.disjoint_ends hJ

/-- **Eq. (387), one step.** -/
theorem strip_step (hd : 0 ≤ d) (hh : 1 ≤ h) (hH : 1 ≤ H) (hβH : 0 ≤ βH) {T G : ℝ}
    (hG : ∀ (J : Set I) (hJ : ∀ i ∈ J, big i) (w : List (Letter V ι q)),
      AdmW (frame A C k S ord) (state A C S exc B ch m h J) w → dur w ≤ T →
        nuS q (hs.state_disjoint hJ) (ev (frame A C k S ord) univ w) ≤ G)
    (hJ : ∀ i ∈ J, big i) {w : List (Letter V ι q)}
    (hw : AdmW (frame A C k S ord) (state A C S exc B ch m h J) w) (hwT : dur w ≤ T) :
    nuS q (hs.state_disjoint hJ) (ev (frame A C k S ord) univ w) ≤
      1 + dur w ^ 2 * (stripErr q κ d tot βh βH T h H m * G) := by
  set F := frame A C k S ord with hF
  set σ := state A C S exc B ch m h J with hσ
  set L := cutL A B big ch m J with hL
  have hT : 0 ≤ T := hw.dur_nonneg.trans hwT
  have hG0 : 0 ≤ G := (apply_nonneg (nuS q (hs.state_disjoint hJ)) _).trans
    (hG J hJ [] admW_nil (by simpa using hT))
  have hAσ : A ⊆ σ.A := fun v hv => mem_leftEnd.mpr (Or.inl hv)
  have hCσ : C ⊆ σ.C := fun v hv => mem_rightEnd.mpr (Or.inl hv)
  have hAL : σ.A ⊆ L := leftEnd_subset_cutL hJ
  have hCL : Disjoint σ.C L := hs.disjoint_rightEnd_cutL hJ
  have hc0 := ballErr_nonneg (q := q) (κ := κ) (T := T) hd h
  have hb0 := bigErr_nonneg (q := q) (κ := κ) (βh := βh) (βH := βH) (H := H) (m := m) hd hs.tot_nonneg hT
  have hordF : ∀ e, ¬ σ.X e → ¬ Disjoint (F.S e) L → ¬ F.S e ⊆ L → F.ord e := by
    intro e hX h1 h2
    obtain ⟨h3, -, i, h4, -⟩ := hs.crossing hJ (mem_univ e) hX h1 h2
    obtain ⟨v, hv, -⟩ := Finset.not_disjoint_iff.mp h1
    refine ⟨h3, fun h5 => ?_⟩
    rcases mem_union.mp (h5 hv) with h6 | h6
    · exact Finset.disjoint_left.mp (hs.disj_left i) (h4 hv) h6
    · exact Finset.disjoint_left.mp (hs.disj_right i) (h4 hv) h6
  have h1 := one_step (F := F) (σ := σ) (hs.state_disjoint hJ) (L := L) (T := T)
    (η := (ballErr q κ d T h + bigErr q κ d tot βh βH T H m) * G) (tot := tot) (κ := κ) hAL hCL
    (fun e hX => hs.left_closed hJ (mem_univ e) hX) hordF hs.frame_card (fun _ _ => norm_nonneg _)
    hs.frame_total (by positivity)
    (fun e hX h1 h2 P hP w W hw hW => by
      have hw0 := hw.dur_nonneg
      obtain ⟨h3, h4, i, h5, h6⟩ := hs.crossing hJ (mem_univ e) hX h1 h2
      rcases h6 with h6 | ⟨hbi, hi, hcr⟩
      · -- an ordinary ball
        have h7 := ball_crossing (F := F) (σ := σ) (hs.state_disjoint hJ) (L := L) (T := T) (G := G)
          (d := d) (κ := κ) (h := h) (e := e) hCL hh hd (hG J hJ)
          (fun f hf hfL hfd => by
            obtain ⟨h8, h9, h10⟩ := h6 f (mem_univ f) hf
            refine ⟨⟨h8, fun h11 => ?_⟩, fun v hv => mem_sdiff.mpr ⟨hfL hv, Finset.disjoint_left.mp h9 hv⟩⟩
            obtain ⟨v, hv, -⟩ := Finset.not_disjoint_iff.mp hfd
            rcases mem_union.mp (h11 hv) with h12 | h12
            · exact Finset.disjoint_left.mp h9 hv (hAσ h12)
            · exact Finset.disjoint_left.mp h10 hv (hCσ h12))
          hs.frame_card
          (fun x hx => by
            obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
            exact hs.frame_incident x (fun h8 => hx2 (hAσ h8))
              fun h8 => Finset.disjoint_left.mp hCL (hCσ h8) hx1)
          (fun _ _ => norm_nonneg _) (hordF e hX h1 h2) h4 hP hw hW
        refine h7.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hG0) hw0)
        linarith
      · -- a strip with large terms
        have hJ' : ∀ j ∈ insert i J, big j := fun j hj => by
          rcases Set.mem_insert_iff.mp hj with rfl | hj
          exacts [hbi, hJ j hj]
        have h7 := hs.big_crossing hd hH hβH hJ hbi hi (hs.state_disjoint hJ) (hs.state_disjoint hJ')
          (hG (insert i J) hJ') hcr hP hw hW
        refine h7.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hG0) hw0)
        linarith) hw hwT
  refine h1.trans_eq ?_
  rw [stripErr]
  ring

/-- **Eq. (387).** The ordered norm of all evolutions up to the time `T`. The number of strips does not
enter. -/
theorem strip_bound (hd : 0 ≤ d) (hh : 1 ≤ h) (hH : 1 ≤ H) (hβH : 0 ≤ βH) {T : ℝ}
    (hsmall : T ^ 2 * stripErr q κ d tot βh βH T h H m ≤ 1 / 2) (hJ : ∀ i ∈ J, big i)
    {w : List (Letter V ι q)} (hw : AdmW (frame A C k S ord) (state A C S exc B ch m h J) w)
    (hwT : dur w ≤ T) : nuS q (hs.state_disjoint hJ) (ev (frame A C k S ord) univ w) ≤
      1 + 2 * stripErr q κ d tot βh βH T h H m * dur w ^ 2 := by
  set ε := stripErr q κ d tot βh βH T h H m with hε
  have hT : 0 ≤ T := hw.dur_nonneg.trans hwT
  have hε0 : 0 ≤ ε := by
    have h1 := ballErr_nonneg (q := q) (κ := κ) (T := T) hd h
    have h2 := bigErr_nonneg (q := q) (κ := κ) (βh := βh) (βH := βH) (H := H) (m := m) hd hs.tot_nonneg hT
    have h3 := hs.tot_nonneg
    rw [hε, stripErr]; positivity
  obtain ⟨M₀, hM₀, hM₁⟩ := exists_nuS_le V q
  let α := {p : Set I × List (Letter V ι q) // (∀ i ∈ p.1, big i) ∧
    AdmW (frame A C k S ord) (state A C S exc B ch m h p.1) p.2 ∧ dur p.2 ≤ T}
  have h1 := absorb (α := α)
    (f := fun p => nuS q (hs.state_disjoint p.2.1) (ev (frame A C k S ord) univ p.1.2))
    (g := fun _ => 1) (a := 1) zero_le_one (fun _ => zero_le_one)
    ⟨M₀, fun p => by
      refine (hM₁ _ _ _ _).trans ?_
      have := norm_le_one_of_unitary (p.2.2.1.ev_mem_unitary univ)
      gcongr⟩
    (fun M hM hMb p => by
      have h2 := hs.strip_step hd hh hH hβH (T := T) (G := M)
        (fun J hJ w hw hwT => by simpa using hMb ⟨(J, w), hJ, hw, hwT⟩) p.2.1 p.2.2.1 p.2.2.2
      rw [mul_one]
      refine h2.trans (add_le_add_right ?_ 1)
      have h3 : dur p.1.2 ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ p.2.2.1.dur_nonneg p.2.2.2 2
      calc dur p.1.2 ^ 2 * (ε * M) ≤ T ^ 2 * (ε * M) := by gcongr
        _ = T ^ 2 * ε * M := by ring
        _ ≤ 1 / 2 * M := by gcongr
        _ = M / 2 := by ring)
  have h2 := hs.strip_step hd hh hH hβH (T := T) (G := 2)
    (fun J hJ w hw hwT => by simpa using h1 ⟨(J, w), hJ, hw, hwT⟩) hJ hw hwT
  refine h2.trans_eq ?_
  ring

omit [NeZero q] in
/-- The Hamiltonian and its negative as words with one letter. -/
theorem exists_word (σ : Ends V ι) (hX : ∀ e, ¬ σ.X e) (t : ℝ) : ∃ w : List (Letter V ι q),
    AdmW (frame A C k S ord) σ w ∧ dur w = |t| ∧ ev (frame A C k S ord) univ w = ex (∑ e, k e) t := by
  have hgen : ∀ k' : ι → Op V q, gen (frame A C k S ord) univ k' = ∑ e, k' e := fun k' => by
    rw [gen]
    exact sum_congr (filter_true_of_mem fun e _ => subset_univ _) fun _ _ => rfl
  rcases le_total 0 t with ht | ht
  · refine ⟨[.evol t k], ?_, by simp [Letter.time, abs_of_nonneg ht], ?_⟩
    · rw [admW_cons]
      exact ⟨⟨ht, fun e => hs.herm e (mem_univ e), fun e => hs.supp e (mem_univ e), fun e _ => le_rfl,
        fun e he => absurd he (hX e)⟩, admW_nil⟩
    · rw [ev_cons, ev_nil, Matrix.mul_one, op_evol, hgen]
  · refine ⟨[.evol (-t) fun e => -k e], ?_, by simp [Letter.time, abs_of_nonpos ht], ?_⟩
    · rw [admW_cons]
      exact ⟨⟨neg_nonneg.mpr ht, fun e => (hs.herm e (mem_univ e)).neg,
        fun e => (hs.supp e (mem_univ e)).neg, fun e _ => (norm_neg _).le,
        fun e he => absurd he (hX e)⟩, admW_nil⟩
    · rw [ev_cons, ev_nil, Matrix.mul_one, op_evol, hgen, sum_neg_distrib, ex, ex]
      congr 1
      push_cast
      rw [smul_neg, ← neg_smul]
      congr 1
      ring

/-- **Eq. (388) for short times.** -/
theorem short_times (hd : 0 ≤ d) (hh : 1 ≤ h) (hH : 1 ≤ H) (hβH : 0 ≤ βH) {T : ℝ}
    (hsmall : T ^ 2 * stripErr q κ d tot βh βH T h H m ≤ 1 / 2) {t : ℝ} (ht : |t| ≤ T) :
    nuS q hs.disj_ends (ex (∑ e, k e) t) ≤ 1 + 2 * stripErr q κ d tot βh βH T h H m * t ^ 2 := by
  have hJ : ∀ i ∈ (∅ : Set I), big i := fun i hi => absurd hi (Set.notMem_empty i)
  obtain ⟨w, h1, h2, h3⟩ := hs.exists_word (state A C S exc B ch m h ∅)
    (fun e he => by obtain ⟨-, i, hi, -⟩ := he; exact absurd hi (Set.notMem_empty i)) t
  have h4 := hs.strip_bound hd hh hH hβH hsmall hJ h1 (h2.trans_le ht)
  rw [h3, h2, sq_abs] at h4
  exact (nuS_mono (h' := hs.state_disjoint hJ) (fun v hv => mem_leftEnd.mpr (Or.inl hv))
    (fun v hv => mem_rightEnd.mpr (Or.inl hv)) _).trans h4

omit hs [NeZero q] in
/-- Without the couplings between `A` and the rest the evolution is a product. -/
theorem decoupled {F : Frame V ι} {σ : Ends V ι} (hdis : Disjoint σ.A σ.C)
    (hX : ∀ e, ¬ σ.X e → F.S e ⊆ σ.A ∨ Disjoint (F.S e) σ.A) :
    ∀ w : List (Letter V ι q), AdmW F σ w → ∃ U₁ U₂ : Op V q, U₁ ∈ unitary (Op V q) ∧
      U₂ ∈ unitary (Op V q) ∧ SupportedOn σ.A U₁ ∧ SupportedOn σ.Aᶜ U₂ ∧ ev F univ w = U₁ * U₂ := by
  intro w
  induction w with
  | nil =>
    intro _
    exact ⟨1, 1, one_mem _, one_mem _, SupportedOn.one _, SupportedOn.one _, by simp⟩
  | cons l w ih =>
    intro hw
    rw [admW_cons] at hw
    obtain ⟨hl, hw⟩ := hw
    obtain ⟨U₁, U₂, h1, h2, h3, h4, h5⟩ := ih hw
    obtain ⟨u₁, u₂, h6, h7, h8, h9, h10⟩ : ∃ u₁ u₂ : Op V q, u₁ ∈ unitary (Op V q) ∧
        u₂ ∈ unitary (Op V q) ∧ SupportedOn σ.A u₁ ∧ SupportedOn σ.Aᶜ u₂ ∧ op F univ l = u₁ * u₂ := by
      cases l with
      | pulse Z₀ p =>
        have e1 : op F univ (.pulse Z₀ p : Letter V ι q) = p := if_pos (subset_univ _)
        by_cases h6 : Z₀ ⊆ σ.A
        · exact ⟨p, 1, hl.unit, one_mem _, hl.supp.mono h6, SupportedOn.one _, by rw [e1, Matrix.mul_one]⟩
        · refine ⟨1, p, one_mem _, hl.unit, SupportedOn.one _, hl.supp.mono fun x hx => ?_,
            by rw [e1, Matrix.one_mul]⟩
          rw [mem_compl]
          rcases hl.small with h | h | h
          · exact absurd h h6
          · exact fun hA => Finset.disjoint_left.mp hdis hA (h hx)
          · obtain ⟨y, hy, hyL⟩ := Finset.not_subset.mp h6
            rwa [Finset.card_le_one.mp h x hx y hy]
      | evol τ k =>
        obtain ⟨-, hk⟩ := hl
        set K₂ := ∑ e with ¬ F.S e ⊆ σ.A, k e with hK₂
        have e1 : gen F univ k = gen F σ.A k + K₂ := by
          have h6 : gen F univ k = ∑ e, k e := by
            rw [gen]
            exact sum_congr (filter_true_of_mem fun e _ => subset_univ _) fun _ _ => rfl
          rw [h6, hK₂, gen, sum_filter_add_sum_filter_not]
        have h6 : SupportedOn σ.Aᶜ K₂ := by
          refine SupportedOn.sum fun e he => ?_
          have h7 := (mem_filter.mp he).2
          by_cases hXe : σ.X e
          · rw [hk.del e hXe]; exact supportedOn_zero _
          · exact (hk.supp e).compl_of_disjoint ((hX e hXe).resolve_left h7)
        have h7 : K₂.IsHermitian := by
          rw [IsHermitian, hK₂, conjTranspose_sum]
          exact sum_congr rfl fun e _ => (hk.herm e).eq
        have h8 := gen_supportedOn hk σ.A
        refine ⟨ex (gen F σ.A k) τ, ex K₂ τ, ex_mem_unitary (gen_isHermitian hk _) τ, ex_mem_unitary h7 τ,
          supportedOn_ex h8 τ, supportedOn_ex h6 τ, ?_⟩
        rw [op_evol, e1, ex_add_of_commute (h8.commute h6 disjoint_compl_right)]
    refine ⟨u₁ * U₁, u₂ * U₂, mul_mem h6 h1, mul_mem h7 h2, h8.mul h3, h9.mul h4, ?_⟩
    rw [ev_cons, h5, h10]
    calc u₁ * u₂ * (U₁ * U₂) = u₁ * (u₂ * U₁) * U₂ := by simp only [Matrix.mul_assoc]
      _ = u₁ * (U₁ * u₂) * U₂ := by rw [h9.mul_comm h3 disjoint_compl_left]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- **Eq. (388) for long times.** -/
theorem long_times (t : ℝ) : nuS q hs.disj_ends (ex (∑ e, k e) t) ≤
    2 * Real.exp (2 * ((q : ℝ) ^ (2 * κ) * tot) * |t|) := by
  set F := frame A C k S ord with hF
  let σ : Ends V ι := ⟨A, C, fun _ => False⟩
  obtain ⟨D, hD⟩ : ∃ D : ι → Prop, ∀ e, D e ↔ ¬ Disjoint (S e) A ∧ ¬ S e ⊆ A := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨w, h1, h2, h3⟩ := hs.exists_word σ (fun _ => not_false) t
  obtain ⟨M₀, hM₀, hM₁⟩ := exists_nuS_le V q
  have hDord : ∀ e, D e → F.ord e := by
    intro e he
    obtain ⟨h4, h5⟩ := (hD e).mp he
    obtain ⟨v, hv, hvA⟩ := Finset.not_subset.mp h5
    have h6 := (hs.one_end e (mem_univ e)).resolve_left h4
    have hvC : v ∉ C := Finset.disjoint_left.mp h6 hv
    obtain ⟨i, hi⟩ := ((hs.cover v).resolve_left hvA).resolve_left hvC
    obtain ⟨a, ha, haA⟩ := Finset.not_disjoint_iff.mp h4
    refine ⟨hs.coupling e (mem_univ e) i (Finset.not_disjoint_iff.mpr ⟨v, hv, hi⟩) fun h7 => ?_, fun h7 => ?_⟩
    · exact Finset.disjoint_left.mp (hs.disj_left i) (h7 ha) haA
    · rcases mem_union.mp (h7 hv) with h8 | h8
      exacts [hvA h8, hvC h8]
  have h4 := expand_terms (F := F) (σ := σ) (nuS q hs.disj_ends) ⟨M₀, hM₀, hM₁ _ _ hs.disj_ends⟩ (D := D)
    (T := |t|) (G := 1) (β := tot) (κ := κ) zero_le_one (fun e he _ => hDord e he) hs.frame_card
    (fun _ _ => norm_nonneg _)
    (by
      classical
      refine le_trans ?_ hs.frame_total
      refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg
        (filter_subset (fun e => D e) (univ.filter fun e => F.ord e)) fun _ _ _ => norm_nonneg _)
      rw [filter_filter])
    (fun w hw _ => by
      obtain ⟨U₁, U₂, h5, h6, h7, h8, h9⟩ := decoupled (F := F) (σ := σ.del D) hs.disj_ends (fun e he => by
        by_cases h10 : S e ⊆ A
        · exact Or.inl h10
        · right
          by_contra h11
          exact he (Or.inr ((hD e).mpr ⟨h11, h10⟩))) w hw
      rw [h9]
      refine (nuS_product_le (h7.compl_of_disjoint hs.disj_ends) h8).trans ?_
      exact mul_le_one₀ (norm_le_one_of_unitary h5) (norm_nonneg _) (norm_le_one_of_unitary h6))
    h1 h2.le
  rw [h3, h2, mul_one] at h4
  exact h4

open Gibbs (State)
open JointAreaLaws (left right)

/-- **Lemma 22 with explicit constants**, for terms indexed by a finite type. The time `T` separates the two
regimes of (388). -/
theorem pressure_bound (hd : 0 ≤ d) (hh : 1 ≤ h) (hH : 1 ≤ H) (hβH : 0 ≤ βH) {T : ℝ} (hT : 0 < T)
    (hsmall : T ^ 2 * stripErr q κ d tot βh βH T h H m ≤ 1 / 2)
    {KL : Matrix (Word A q × Word (BufferDecay.buffer A C) q) (Word A q × Word (BufferDecay.buffer A C) q) ℂ}
    {KR : Matrix (Word (BufferDecay.buffer A C) q × Word C q) (Word (BufferDecay.buffer A C) q × Word C q) ℂ}
    (hL : KL.IsHermitian) (hR : KR.IsHermitian)
    (hK : onAB (Word C q) KL + onBC (Word A q) KR = (∑ e, k e).submatrix
      (BufferDecay.spinTri A C hs.disj_ends q) (BufferDecay.spinTri A C hs.disj_ends q))
    (X : State (Word A q × Word (BufferDecay.buffer A C) q))
    (Y : State (Word (BufferDecay.buffer A C) q × Word C q)) (hXY : (right X).mat = (left Y).mat) :
    freeValue KL KR X Y - pressure (∑ e, k e) ≤
      6 * (2 * stripErr q κ d tot βh βH T h H m + (1 / T + 2 * ((q : ℝ) ^ (2 * κ) * tot)) / T *
        Real.exp (-(Real.pi / 4 * T))) := by
  set ε := stripErr q κ d tot βh βH T h H m with hε
  set e := BufferDecay.spinTri A C hs.disj_ends q with he
  have hT0 : 0 ≤ T := hT.le
  have htot := hs.tot_nonneg
  have hε0 : 0 ≤ ε := by
    have h1 := ballErr_nonneg (q := q) (κ := κ) (T := T) hd h
    have h2 := bigErr_nonneg (q := q) (κ := κ) (βh := βh) (βH := βH) (H := H) (m := m) hd htot hT0
    rw [hε, stripErr]; positivity
  haveI : Nonempty (Word A q) := ⟨fun _ => 0⟩
  haveI : Nonempty (Word C q) := ⟨fun _ => 0⟩
  haveI : Nonempty (Word (BufferDecay.buffer A C) q) := ⟨fun _ => 0⟩
  -- the ordered norm on the three systems
  have hnu : ∀ t : ℝ, nu (NormedSpace.exp (-(Complex.I * t) • (onAB (Word C q) KL + onBC (Word A q) KR))) ≤
      nuS q hs.disj_ends (ex (∑ e, k e) t) := by
    intro t
    have h1 : NormedSpace.exp (-(Complex.I * t) • (onAB (Word C q) KL + onBC (Word A q) KR)) =
        (ex (∑ e, k e) t).submatrix e e := by
      rw [hK, ex]
      have h2 := BufferDecay.exp_neg_submatrix e ((Complex.I * t) • ∑ e, k e)
      rw [neg_smul, neg_smul, ← h2]
      rfl
    rw [h1]
    exact nu_submatrix_le hs.disj_ends _
  have h1 := pressure_le_of_two_regimes hL hR X Y hXY (a := 2 * ε)
    (b := 1 / T + 2 * ((q : ℝ) ^ (2 * κ) * tot)) (T := T) (by positivity) (by positivity) hT
    (fun t ht => by
      have h2 := (PressureIntegral.exists_log_nu_le (C := Word C q) hL hR).1 t
      have h3 := (hnu t).trans (hs.short_times hd hh hH hβH hsmall ht)
      have h4 := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h2)
      linarith)
    (fun t ht => by
      have h2 := (PressureIntegral.exists_log_nu_le (C := Word C q) hL hR).1 t
      have h3 := (hnu t).trans (hs.long_times t)
      have h4 := Real.log_le_log (zero_lt_one.trans_le h2) h3
      rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h4
      have h5 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (x := 2) two_pos
        linarith
      have h6 : 1 ≤ 1 / T * |t| := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hT, one_mul]
        exact ht.le
      linarith)
  rwa [hK, pressure_submatrix] at h1

end StripSystem

end Bound

section Final
variable {V : Type} {ι I : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
  {A C : Finset V} {E : Finset ι} {k : ι → Op V q} {S : ι → Finset V} {ord exc : ι → Prop}
  {B : I → Finset V} {big : I → Prop} {ch : V → ℕ} {κ m h H : ℕ} {d tot βh βH : ℝ}

omit [Fintype V] [DecidableEq V] in
theorem withinSteps_coe {n : ℕ} {e f : E} (h : WithinSteps univ (fun e : E => S e) n e f) :
    WithinSteps E S n e f := by
  induction n generalizing f with
  | zero => exact congrArg Subtype.val (h : f = e)
  | succ n ih =>
    rcases h with h1 | ⟨g, -, h1, h2⟩
    · exact Or.inl (ih h1)
    · exact Or.inr ⟨g, g.2, ih h1, h2⟩

omit [Fintype V] [DecidableEq V] in
theorem clearBall_coe {n : ℕ} {e : E} (h : ClearBall A C E S ord n e) :
    ClearBall A C univ (fun e : E => S e) (fun e : E => ord e) n e :=
  fun f _ hf => h f f.2 (withinSteps_coe hf)

omit [Fintype V] [DecidableEq V] in
theorem sum_coe_filter (p : ι → Prop) [DecidablePred p] (f : ι → ℝ) :
    ∑ e ∈ (univ : Finset E).filter (fun e => p e.1), f e.1 = ∑ e ∈ E with p e, f e := by
  rw [sum_filter, sum_filter, ← sum_coe_sort E]

namespace StripSystem
variable [DecidablePred ord] [DecidablePred exc]

/-- The terms can be indexed by the members of `E`. -/
theorem coe (hs : StripSystem A C E k S ord exc B big ch κ m h H d tot βh βH) :
    StripSystem A C (univ : Finset E) (fun e => k e) (fun e => S e) (fun e => ord e) (fun e => exc e) B big
      ch κ m h H d tot βh βH where
  herm e _ := hs.herm e e.2
  supp e _ := hs.supp e e.2
  disj_ends := hs.disj_ends
  disj_left := hs.disj_left
  disj_right := hs.disj_right
  disj_strips := hs.disj_strips
  cover := hs.cover
  one_end e _ := hs.one_end e e.2
  one_strip e _ := hs.one_strip e e.2
  coupling e _ := hs.coupling e e.2
  card_le e _ := hs.card_le e e.2
  incident v hA hC :=
    (sum_coe_filter (fun e => ord e ∧ v ∈ S e) fun e => ‖k e‖).trans_le (hs.incident v hA hC)
  total := (sum_coe_filter (fun e => ord e ∧ ¬ S e ⊆ A ∪ C) fun e => ‖k e‖).trans_le hs.total
  left_end e _ := hs.left_end e e.2
  right_end e _ := hs.right_end e e.2
  ordinary_cut i hi e _ h1 h2 h3 := clearBall_coe (hs.ordinary_cut i hi e e.2 h1 h2 h3)
  step i hi e _ := hs.step i hi e e.2
  cross_ord i hi e _ := hs.cross_ord i hi e e.2
  further_exc i hi j hj :=
    (sum_coe_filter (fun e => exc e ∧ CrossesCut S (B i) ch j e) fun e => ‖k e‖).trans_le
      (hs.further_exc i hi j hj)
  further_ball i hi j hj e _ h1 h2 := clearBall_coe (hs.further_ball i hi j hj e e.2 h1 h2)
  reserve_exc i hi :=
    (sum_coe_filter (fun e => exc e ∧ CrossesCut S (B i) ch (m + 1) e) fun e => ‖k e‖).trans_le
      (hs.reserve_exc i hi)
  reserve_ball i hi e _ h1 h2 := by
    obtain ⟨h3, h4⟩ := hs.reserve_ball i hi e e.2 h1 h2
    exact ⟨clearBall_coe h3, fun f _ hf => h4 f f.2 (withinSteps_coe hf)⟩

/-- The bounds on the sums of norms can be weakened. -/
theorem mono (hs : StripSystem A C E k S ord exc B big ch κ m h H d tot βh βH) {tot' βh' βH' : ℝ}
    (h1 : tot ≤ tot') (h2 : βh ≤ βh') (h3 : βH ≤ βH') :
    StripSystem A C E k S ord exc B big ch κ m h H d tot' βh' βH' :=
  { hs with
    total := hs.total.trans h1
    further_exc := fun i hi j hj => (hs.further_exc i hi j hj).trans h3
    reserve_exc := fun i hi => (hs.reserve_exc i hi).trans h2 }

variable [NeZero q]

open BufferDecay in
/-- The Hamiltonian splits into a part on `AB` and a part on `BC`. -/
theorem exists_split (hs : StripSystem A C E k S ord exc B big ch κ m h H d tot βh βH) :
    ∃ (KL : Matrix (Word A q × Word (buffer A C) q) (Word A q × Word (buffer A C) q) ℂ)
      (KR : Matrix (Word (buffer A C) q × Word C q) (Word (buffer A C) q × Word C q) ℂ),
      KL.IsHermitian ∧ KR.IsHermitian ∧ onAB (Word C q) KL + onBC (Word A q) KR =
        (∑ e ∈ E, k e).submatrix (spinTri A C hs.disj_ends q) (spinTri A C hs.disj_ends q) := by
  obtain ⟨KL, KR, hL, hR, hK⟩ := BufferDecay.exists_split (E := E)
    (k := fun e => toGroups (endGroup A C) q (k e)) (Sp := fun e => (S e).image (endGroup A C))
    (R := Fib (endGroup A C) q) ends_ne (fun e he => Gibbs.embed_hermitian _ (hs.herm e he))
    (fun e he => localOn_toGroups _ (hs.supp e he)) (fun e he => by
      rintro ⟨h1, h2⟩
      obtain ⟨v, hv, h3⟩ := mem_image.mp h1
      obtain ⟨u, hu, h4⟩ := mem_image.mp h2
      rcases hs.one_end e he with h5 | h5
      · exact Finset.disjoint_left.mp h5 hv (endGroup_eq_none.mp h3)
      · exact Finset.disjoint_left.mp h5 hu (endGroup_eq_some_none.mp h4).2)
  let eA := endA (A := A) (C := C) q
  let eB := endB (A := A) (C := C) q
  let eC := endC hs.disj_ends q
  refine ⟨KL.submatrix (eA.prodCongr eB) (eA.prodCongr eB), KR.submatrix (eB.prodCongr eC) (eB.prodCongr eC),
    hL.submatrix _, hR.submatrix _, ?_⟩
  rw [onAB_relabel eA eB eC, onBC_relabel eA eB eC, submatrix_spinTri, map_sum, ← hK]
  rfl

end StripSystem

end Final

/-! ## The dimensions of the paper -/

section Numerics
variable {q κ : ℕ} {a b c d tot βh βH : ℝ} {h H m : ℕ}

/-- The sum of the constants that enter the exponents. -/
def expSum (q κ : ℕ) (a b : ℝ) : ℝ :=
  3 * (q : ℝ) ^ (2 * κ) + 3 * a + 2 * (q : ℝ) ^ (2 * κ) * b + 2 * Real.exp 1 * b + κ +
    2 * (2 * (κ + 1) * (q : ℝ) ^ (2 * κ) * Real.exp 1) + 13

/-- The constant in (387) at the time `T = d⁵`. The three exponents are dominated by `c d⁸`, `c d²⁰` and
`c d³²`. -/
theorem stripErr_le [NeZero q] (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 1 ≤ d) (hc : expSum q κ a b ≤ c * d)
    (hh : c * d ^ 8 ≤ h) (hH : c * d ^ 20 ≤ H) (hm : c * d ^ 32 ≤ m) :
    stripErr q κ d (Real.exp (a * d ^ 4)) (b * d ^ 9) (b * d ^ 21) (d ^ 5) h H m ≤
      3 * Real.exp (-(2 * d ^ 5) - 6) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  set Q : ℝ := (q : ℝ) ^ (2 * κ) with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ hq
  have hd0 : 0 ≤ d := by linarith
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  set s₀ : ℝ := 2 * (κ + 1) * Q * Real.exp 1 with hs₀
  have hs0 : 0 ≤ s₀ := by positivity
  have hK : expSum q κ a b = 3 * Q + 3 * a + 2 * Q * b + 2 * Real.exp 1 * b + κ + 2 * s₀ + 13 := rfl
  have hspeed : speed q κ d = s₀ * d := by rw [speed, hs₀]; ring
  have hx : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  -- monomials
  have p : ∀ (x : ℝ) (i j : ℕ), 0 ≤ x → i ≤ j → x * d ^ i ≤ x * d ^ j := fun x i j hx hij =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd hij) hx
  have hKd : ∀ n : ℕ, expSum q κ a b * d ^ n ≤ c * d ^ (n + 1) := fun n => by
    calc expSum q κ a b * d ^ n ≤ c * d * d ^ n := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  have hQb : 0 ≤ Q * b := by positivity
  have heb : 0 ≤ Real.exp 1 * b := by positivity
  -- the three exponents
  have e1 : Q + a * d ^ 4 + (κ + (1 + -(c * d ^ 8) + (s₀ * d + s₀ * d ^ 6))) ≤ -(2 * d ^ 5) - 6 := by
    have : expSum q κ a b * d ^ 7 ≤ c * d ^ 8 := hKd 7
    rw [hK] at this
    linarith [p Q 0 7 (by linarith) (by norm_num), p a 4 7 ha (by norm_num), p κ 0 7 hκ (by norm_num),
      p s₀ 1 7 hs0 (by norm_num), p s₀ 6 7 hs0 (by norm_num), p 2 5 7 (by norm_num) (by norm_num),
      p 1 0 7 (by norm_num) (by norm_num), p a 0 7 ha (by norm_num), p Q 0 7 (by linarith) (by norm_num),
      mul_nonneg hQb (pow_nonneg hd0 7), mul_nonneg heb (pow_nonneg hd0 7),
      mul_nonneg ha (pow_nonneg hd0 7), mul_nonneg (by linarith : 0 ≤ Q) (pow_nonneg hd0 7)]
  have e2 : Q + a * d ^ 4 + (Q + a * d ^ 4 + ((1 + (d ^ 5 + (Q + a * d ^ 4 + (κ + (1 + -(c * d ^ 20) +
      s₀ * d ^ 6))))) + (2 + 2 * (Q * b) * d ^ 14))) ≤ -(2 * d ^ 5) - 6 := by
    have : expSum q κ a b * d ^ 19 ≤ c * d ^ 20 := hKd 19
    rw [hK] at this
    linarith [p Q 0 19 (by linarith) (by norm_num), p a 4 19 ha (by norm_num), p κ 0 19 hκ (by norm_num),
      p s₀ 6 19 hs0 (by norm_num), p 3 5 19 (by norm_num) (by norm_num),
      p 1 0 19 (by norm_num) (by norm_num), p (Q * b) 14 19 hQb (by norm_num),
      mul_nonneg heb (pow_nonneg hd0 19), mul_nonneg hs0 (pow_nonneg hd0 19)]
  have e3 : Q + a * d ^ 4 + (Q + a * d ^ 4 + (1 + -(c * d ^ 32) + 2 * (Real.exp 1 * b) * d ^ 26 +
      (2 + 2 * (Q * b) * d ^ 14))) ≤ -(2 * d ^ 5) - 6 := by
    have : expSum q κ a b * d ^ 31 ≤ c * d ^ 32 := hKd 31
    rw [hK] at this
    linarith [p Q 0 31 (by linarith) (by norm_num), p a 4 31 ha (by norm_num),
      p 2 5 31 (by norm_num) (by norm_num), p 1 0 31 (by norm_num) (by norm_num),
      p (Q * b) 14 31 hQb (by norm_num), p (Real.exp 1 * b) 26 31 heb (by norm_num),
      mul_nonneg hs0 (pow_nonneg hd0 31), mul_nonneg hκ (pow_nonneg hd0 31),
      mul_nonneg ha (pow_nonneg hd0 31), mul_nonneg (by linarith : 0 ≤ Q) (pow_nonneg hd0 31)]
  -- the factors
  have t1 : speed q κ d * d ^ 5 = s₀ * d ^ 6 := by rw [hspeed]; ring
  have t2 : 2 * (Q * (b * d ^ 9)) * d ^ 5 = 2 * (Q * b) * d ^ 14 := by ring
  have t3 : 2 * Real.exp 1 * (b * d ^ 21) * d ^ 5 = 2 * (Real.exp 1 * b) * d ^ 26 := by ring
  have x1 : Real.exp (-(h : ℝ)) ≤ Real.exp (-(c * d ^ 8)) := Real.exp_le_exp.mpr (neg_le_neg hh)
  have x2 : Real.exp (-(H : ℝ)) ≤ Real.exp (-(c * d ^ 20)) := Real.exp_le_exp.mpr (neg_le_neg hH)
  have x3 : Real.exp (-(m : ℝ)) ≤ Real.exp (-(c * d ^ 32)) := Real.exp_le_exp.mpr (neg_le_neg hm)
  have b1 : Q * Real.exp (a * d ^ 4) * ballErr q κ d (d ^ 5) h ≤ Real.exp (-(2 * d ^ 5) - 6) := by
    rw [ballErr, t1, hspeed]
    calc Q * Real.exp (a * d ^ 4) * (κ * (2 * Real.exp (-h) * (s₀ * d * Real.exp (s₀ * d ^ 6))))
        ≤ Real.exp Q * Real.exp (a * d ^ 4) * (Real.exp κ * (Real.exp 1 * Real.exp (-(c * d ^ 8)) *
          (Real.exp (s₀ * d) * Real.exp (s₀ * d ^ 6)))) := by
          gcongr
          exacts [hx _, hx _, hx _]
      _ = Real.exp (Q + a * d ^ 4 + (κ + (1 + -(c * d ^ 8) + (s₀ * d + s₀ * d ^ 6)))) := by
          simp only [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr e1
  have b2 : Q * Real.exp (a * d ^ 4) * (Q * Real.exp (a * d ^ 4) *
      ((2 * (d ^ 5 * (Q * Real.exp (a * d ^ 4) * (κ * (2 * Real.exp (-H) * Real.exp (s₀ * d ^ 6)))))) *
        (4 * Real.exp (2 * (Q * b) * d ^ 14)))) ≤ Real.exp (-(2 * d ^ 5) - 6) := by
    calc _ ≤ Real.exp Q * Real.exp (a * d ^ 4) * (Real.exp Q * Real.exp (a * d ^ 4) *
          ((Real.exp 1 * (Real.exp (d ^ 5) * (Real.exp Q * Real.exp (a * d ^ 4) * (Real.exp κ *
            (Real.exp 1 * Real.exp (-(c * d ^ 20)) * Real.exp (s₀ * d ^ 6)))))) *
              (Real.exp 2 * Real.exp (2 * (Q * b) * d ^ 14)))) := by
          gcongr
          exacts [hx _, hx _, hx _, hx _, hx _]
      _ = Real.exp (Q + a * d ^ 4 + (Q + a * d ^ 4 + ((1 + (d ^ 5 + (Q + a * d ^ 4 + (κ +
          (1 + -(c * d ^ 20) + s₀ * d ^ 6))))) + (2 + 2 * (Q * b) * d ^ 14)))) := by
          simp only [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr e2
  have b3 : Q * Real.exp (a * d ^ 4) * (Q * Real.exp (a * d ^ 4) *
      ((2 * Real.exp (-m) * Real.exp (2 * (Real.exp 1 * b) * d ^ 26)) *
        (4 * Real.exp (2 * (Q * b) * d ^ 14)))) ≤ Real.exp (-(2 * d ^ 5) - 6) := by
    calc _ ≤ Real.exp Q * Real.exp (a * d ^ 4) * (Real.exp Q * Real.exp (a * d ^ 4) *
          ((Real.exp 1 * Real.exp (-(c * d ^ 32)) * Real.exp (2 * (Real.exp 1 * b) * d ^ 26)) *
            (Real.exp 2 * Real.exp (2 * (Q * b) * d ^ 14)))) := by
          gcongr
          exacts [hx _, hx _]
      _ = Real.exp (Q + a * d ^ 4 + (Q + a * d ^ 4 + (1 + -(c * d ^ 32) + 2 * (Real.exp 1 * b) * d ^ 26 +
          (2 + 2 * (Q * b) * d ^ 14)))) := by
          simp only [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr e3
  rw [stripErr, bigErr, commErr, t1, t2, t3]
  linarith

theorem exp_bounds : (72 : ℝ) ≤ Real.exp 6 ∧ (36 : ℝ) ≤ Real.exp 4 := by
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  constructor
  · calc (72 : ℝ) ≤ 2.7 ^ 6 := by norm_num
      _ ≤ Real.exp 1 ^ 6 := by gcongr
      _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
  · calc (36 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := by gcongr
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num

/-- The scale above which the bound of Lemma 22 holds with the constant one. -/
def stripScale (q κ : ℕ) (C₀ C₁ c : ℝ) : ℝ :=
  max 1 (max (expSum q κ |C₀| |C₁| / c) (4 * (4 + (q : ℝ) ^ (2 * κ) + |C₀|)))

end Numerics

section Constants
variable {q κ : ℕ} {a b d d₀ T : ℝ} {h H m : ℕ}

/-- A bound on the error (387) for all `d ≤ d₀` and all times up to one. -/
def smallErr (q κ : ℕ) (a b d₀ : ℝ) : ℝ :=
  (q : ℝ) ^ (2 * κ) * Real.exp (a * d₀ ^ 4) * (κ * (2 * (speed q κ d₀ * Real.exp (speed q κ d₀))) +
    (q : ℝ) ^ (2 * κ) * Real.exp (a * d₀ ^ 4) * ((2 * ((q : ℝ) ^ (2 * κ) * Real.exp (a * d₀ ^ 4) *
      (κ * (2 * Real.exp (speed q κ d₀)))) + 2 * Real.exp (2 * Real.exp 1 * (b * d₀ ^ 21))) *
        (4 * Real.exp (2 * ((q : ℝ) ^ (2 * κ) * (b * d₀ ^ 9))))))

/-- The constant of Lemma 22. It depends only on the dimension `q` of a spin, the number `κ` of spins in an
ordinary term, and the constants `C₀`, `C₁`, `c` in the dimensions. -/
def stripConst (q κ : ℕ) (C₀ C₁ c : ℝ) : ℝ :=
  1 + 6 * (2 * smallErr q κ |C₀| |C₁| (stripScale q κ C₀ C₁ c) +
    (2 * (smallErr q κ |C₀| |C₁| (stripScale q κ C₀ C₁ c) + 1) +
      2 * ((q : ℝ) ^ (2 * κ) * Real.exp (|C₀| * stripScale q κ C₀ C₁ c ^ 4))) *
        (2 * (smallErr q κ |C₀| |C₁| (stripScale q κ C₀ C₁ c) + 1))) *
          Real.exp (stripScale q κ C₀ C₁ c ^ 5 / 2)

theorem speed_nonneg (hd : 0 ≤ d) : 0 ≤ speed q κ d := by unfold speed; positivity

theorem smallErr_nonneg (hd : 0 ≤ d₀) : 0 ≤ smallErr q κ a b d₀ := by
  have := speed_nonneg (q := q) (κ := κ) hd
  unfold smallErr; positivity

theorem stripConst_pos (q κ : ℕ) (C₀ C₁ c : ℝ) : 0 < stripConst q κ C₀ C₁ c := by
  have h1 : 0 ≤ stripScale q κ C₀ C₁ c := zero_le_one.trans (le_max_left _ _)
  have h2 := smallErr_nonneg (q := q) (κ := κ) (a := |C₀|) (b := |C₁|) h1
  unfold stripConst; positivity

theorem stripErr_le_smallErr (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hd₀ : d ≤ d₀) (hT : 0 ≤ T)
    (hT1 : T ≤ 1) : stripErr q κ d (Real.exp (a * d ^ 4)) (b * d ^ 9) (b * d ^ 21) T h H m ≤
      smallErr q κ a b d₀ := by
  have hs := speed_nonneg (q := q) (κ := κ) hd
  have hd₀0 := hd.trans hd₀
  have hs₀ := speed_nonneg (q := q) (κ := κ) hd₀0
  have h1 : speed q κ d ≤ speed q κ d₀ := by unfold speed; gcongr
  have hexp : ∀ n : ℕ, Real.exp (-(n : ℝ)) ≤ 1 := fun n =>
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))
  have h2 : speed q κ d * T ≤ speed q κ d₀ := by
    calc speed q κ d * T ≤ speed q κ d₀ * 1 := by gcongr
      _ = _ := mul_one _
  have h3 : ballErr q κ d T h ≤ κ * (2 * (speed q κ d₀ * Real.exp (speed q κ d₀))) := by
    unfold ballErr
    calc κ * (2 * Real.exp (-h) * (speed q κ d * Real.exp (speed q κ d * T)))
        ≤ κ * (2 * 1 * (speed q κ d₀ * Real.exp (speed q κ d₀))) := by
          gcongr
          exact hexp h
      _ = _ := by ring
  have h4 : 2 * ((q : ℝ) ^ (2 * κ) * (b * d ^ 9)) * T ≤ 2 * ((q : ℝ) ^ (2 * κ) * (b * d₀ ^ 9)) := by
    calc 2 * ((q : ℝ) ^ (2 * κ) * (b * d ^ 9)) * T ≤ 2 * ((q : ℝ) ^ (2 * κ) * (b * d₀ ^ 9)) * 1 := by gcongr
      _ = _ := mul_one _
  have h5 : 2 * Real.exp 1 * (b * d ^ 21) * T ≤ 2 * Real.exp 1 * (b * d₀ ^ 21) := by
    calc 2 * Real.exp 1 * (b * d ^ 21) * T ≤ 2 * Real.exp 1 * (b * d₀ ^ 21) * 1 := by gcongr
      _ = _ := mul_one _
  have h6 : commErr q κ d (b * d ^ 21) (Real.exp (a * d ^ 4)) T H m ≤
      2 * ((q : ℝ) ^ (2 * κ) * Real.exp (a * d₀ ^ 4) * (κ * (2 * Real.exp (speed q κ d₀)))) +
        2 * Real.exp (2 * Real.exp 1 * (b * d₀ ^ 21)) := by
    unfold commErr
    calc 2 * (T * ((q : ℝ) ^ (2 * κ) * Real.exp (a * d ^ 4) *
          (κ * (2 * Real.exp (-H) * Real.exp (speed q κ d * T))))) +
          2 * Real.exp (-m) * Real.exp (2 * Real.exp 1 * (b * d ^ 21) * T)
        ≤ 2 * (1 * ((q : ℝ) ^ (2 * κ) * Real.exp (a * d₀ ^ 4) *
          (κ * (2 * 1 * Real.exp (speed q κ d₀))))) +
          2 * 1 * Real.exp (2 * Real.exp 1 * (b * d₀ ^ 21)) := by
          gcongr
          exacts [hexp H, hexp m]
      _ = _ := by ring
  have h7 : 0 ≤ commErr q κ d (b * d ^ 21) (Real.exp (a * d ^ 4)) T H m := by
    unfold commErr; positivity
  have h8 := ballErr_nonneg (q := q) (κ := κ) (T := T) hd h
  unfold stripErr bigErr smallErr
  gcongr

end Constants

section Main
open Gibbs (State)
open JointAreaLaws (left right)
open BufferDecay (buffer spinTri)

variable {V : Type} {ι I : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
  {A C : Finset V} {E : Finset ι} {k : ι → Op V q} {S : ι → Finset V} {ord exc : ι → Prop}
  [DecidablePred ord] [DecidablePred exc] {B : I → Finset V} {big : I → Prop} {ch : V → ℕ}
  {κ m h H : ℕ} {d tot βh βH C₀ C₁ c : ℝ}

/-- **Lemma 22 above the scale `stripScale`**, with the constant one. -/
theorem _root_.GibbsDepth.many_strips_decay_of_scale
    (hs : StripSystem A C E k S ord exc B big ch κ m h H d tot βh βH)
    (hc : 0 < c) (hd : stripScale q κ C₀ C₁ c ≤ d) (hh : c * d ^ 8 ≤ h) (hH : c * d ^ 20 ≤ H)
    (hm : c * d ^ 32 ≤ m) (htot : tot ≤ Real.exp (C₀ * d ^ 4)) (hβh : βh ≤ C₁ * d ^ 9)
    (hβH : βH ≤ C₁ * d ^ 21)
    {KL : Matrix (Word A q × Word (buffer A C) q) (Word A q × Word (buffer A C) q) ℂ}
    {KR : Matrix (Word (buffer A C) q × Word C q) (Word (buffer A C) q × Word C q) ℂ}
    (hL : KL.IsHermitian) (hR : KR.IsHermitian)
    (hK : onAB (Word C q) KL + onBC (Word A q) KR =
      (∑ e ∈ E, k e).submatrix (spinTri A C hs.disj_ends q) (spinTri A C hs.disj_ends q))
    (X : State (Word A q × Word (buffer A C) q)) (Y : State (Word (buffer A C) q × Word C q))
    (hXY : (right X).mat = (left Y).mat) :
    freeValue KL KR X Y - pressure (∑ e ∈ E, k e) ≤ Real.exp (-(d ^ 5 / 2)) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hd1 : 1 ≤ d := (le_max_left _ _).trans hd
  have hd2 : expSum q κ |C₀| |C₁| ≤ c * d := by
    have := (le_max_left _ _).trans ((le_max_right 1 _).trans hd)
    rwa [div_le_iff₀ hc, mul_comm] at this
  have hd3 : 4 * (4 + (q : ℝ) ^ (2 * κ) + |C₀|) ≤ d :=
    (le_max_right _ _).trans ((le_max_right 1 _).trans hd)
  have hd0 : 0 < d := by linarith
  have hC₀ := abs_nonneg C₀
  have hC₁ := abs_nonneg C₁
  set Q : ℝ := (q : ℝ) ^ (2 * κ) with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ hq
  have hs' := (hs.mono (tot' := Real.exp (|C₀| * d ^ 4)) (βh' := |C₁| * d ^ 9) (βH' := |C₁| * d ^ 21)
    (htot.trans (Real.exp_le_exp.mpr (by gcongr; exact le_abs_self _)))
    (hβh.trans (by gcongr; exact le_abs_self _)) (hβH.trans (by gcongr; exact le_abs_self _))).coe
  set ε := stripErr q κ d (Real.exp (|C₀| * d ^ 4)) (|C₁| * d ^ 9) (|C₁| * d ^ 21) (d ^ 5) h H m with hε
  have h1 : ε ≤ 3 * Real.exp (-(2 * d ^ 5) - 6) := stripErr_le hC₀ hC₁ hd1 hd2 hh hH hm
  obtain ⟨h72, h36⟩ := exp_bounds
  have hx : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have h2 : 3 * Real.exp (-(2 * d ^ 5) - 6) ≤ 1 / 24 * Real.exp (-(2 * d ^ 5)) := by
    have h3 : Real.exp (-(2 * d ^ 5) - 6) = Real.exp (-(2 * d ^ 5)) * (Real.exp 6)⁻¹ := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg 6]
    have h4 : (Real.exp 6)⁻¹ ≤ (72 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h72
    rw [h3]
    nlinarith [Real.exp_pos (-(2 * d ^ 5))]
  have hT : 0 < d ^ 5 := by positivity
  have hsmall : (d ^ 5) ^ 2 * ε ≤ 1 / 2 := by
    have h3 : (d ^ 5) ^ 2 ≤ Real.exp (2 * d ^ 5) := by
      calc (d ^ 5) ^ 2 ≤ Real.exp (d ^ 5) ^ 2 := by gcongr; exact hx _
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    calc (d ^ 5) ^ 2 * ε ≤ (d ^ 5) ^ 2 * (1 / 24 * Real.exp (-(2 * d ^ 5))) := by gcongr; linarith
      _ ≤ Real.exp (2 * d ^ 5) * (1 / 24 * Real.exp (-(2 * d ^ 5))) := by gcongr
      _ = 1 / 24 * (Real.exp (2 * d ^ 5) * Real.exp (-(2 * d ^ 5))) := by ring
      _ = 1 / 24 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 / 2 := by norm_num
  have hh1 : 1 ≤ h := by
    have : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) hh
    exact_mod_cast this
  have hH1 : 1 ≤ H := by
    have : (0 : ℝ) < H := lt_of_lt_of_le (by positivity) hH
    exact_mod_cast this
  have h3 := hs'.pressure_bound hd0.le hh1 hH1 (by positivity) hT hsmall hL hR
    (by rw [hK, ← sum_coe_sort E]) X Y hXY
  rw [sum_coe_sort E fun e => k e] at h3
  refine h3.trans ?_
  -- the two contributions
  have h4 : Real.exp (-(2 * d ^ 5)) ≤ Real.exp (-(d ^ 5 / 2)) := Real.exp_le_exp.mpr (by linarith)
  have h5 : (1 / d ^ 5 + 2 * (Q * Real.exp (|C₀| * d ^ 4))) / d ^ 5 * Real.exp (-(Real.pi / 4 * d ^ 5)) ≤
      1 / 12 * Real.exp (-(d ^ 5 / 2)) := by
    have hd5 : 1 ≤ d ^ 5 := one_le_pow₀ hd1
    have h6 : 1 ≤ Q * Real.exp (|C₀| * d ^ 4) := by
      have := Real.one_le_exp (by positivity : 0 ≤ |C₀| * d ^ 4)
      nlinarith
    have h7 : (1 / d ^ 5 + 2 * (Q * Real.exp (|C₀| * d ^ 4))) / d ^ 5 ≤
        3 * (Real.exp Q * Real.exp (|C₀| * d ^ 4)) := by
      have h8 : 1 / d ^ 5 ≤ 1 := (div_le_one hT).mpr hd5
      calc (1 / d ^ 5 + 2 * (Q * Real.exp (|C₀| * d ^ 4))) / d ^ 5 ≤
            (1 / d ^ 5 + 2 * (Q * Real.exp (|C₀| * d ^ 4))) / 1 := by gcongr
        _ ≤ 3 * (Q * Real.exp (|C₀| * d ^ 4)) := by rw [div_one]; linarith
        _ ≤ _ := by gcongr; exact hx _
    have h8 : Real.exp (-(Real.pi / 4 * d ^ 5)) ≤ Real.exp (-(3 / 4 * d ^ 5)) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      have := Real.pi_gt_three
      gcongr
    have h9 : 4 + (Q + |C₀| * d ^ 4 + -(3 / 4 * d ^ 5)) ≤ -(d ^ 5 / 2) := by
      have h10 : (4 * (4 + Q + |C₀|)) * d ^ 4 ≤ d * d ^ 4 := by gcongr
      have h11 : 1 ≤ d ^ 4 := one_le_pow₀ hd1
      have h12 : d * d ^ 4 = d ^ 5 := by ring
      nlinarith
    have h10 : 36 * Real.exp (Q + |C₀| * d ^ 4 + -(3 / 4 * d ^ 5)) ≤ Real.exp (-(d ^ 5 / 2)) := by
      calc 36 * Real.exp (Q + |C₀| * d ^ 4 + -(3 / 4 * d ^ 5)) ≤
            Real.exp 4 * Real.exp (Q + |C₀| * d ^ 4 + -(3 / 4 * d ^ 5)) := by gcongr
        _ = Real.exp (4 + (Q + |C₀| * d ^ 4 + -(3 / 4 * d ^ 5))) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr h9
    calc _ ≤ 3 * (Real.exp Q * Real.exp (|C₀| * d ^ 4)) * Real.exp (-(3 / 4 * d ^ 5)) := by gcongr
      _ = 3 * Real.exp (Q + |C₀| * d ^ 4 + -(3 / 4 * d ^ 5)) := by rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ _ := by linarith
  linarith

/-- **Lemma 22 (many strips with long interactions), Eq. (376).** For a system of strips as in `StripSystem`
with the dimensions of the paper, up to constants: the ordinary balls have radii at least `c d⁸` and `c d²⁰`,
there are at least `c d³²` further cuts, the exceptional terms at a cut have total norm at most `C₁ d⁹` or
`C₁ d²¹`, and the ordinary terms have total norm at most `exp(C₀ d⁴)`. The states `X` on `AB` and `Y` on `BC`
only have the same reduction to `B`. The number of strips does not enter. -/
theorem _root_.GibbsDepth.many_strips_decay
    (hs : StripSystem A C E k S ord exc B big ch κ m h H d tot βh βH)
    (hc : 0 < c) (hd : 1 ≤ d) (hh : c * d ^ 8 ≤ h) (hH : c * d ^ 20 ≤ H)
    (hm : c * d ^ 32 ≤ m) (htot : tot ≤ Real.exp (C₀ * d ^ 4)) (hβh : βh ≤ C₁ * d ^ 9)
    (hβH : βH ≤ C₁ * d ^ 21)
    {KL : Matrix (Word A q × Word (buffer A C) q) (Word A q × Word (buffer A C) q) ℂ}
    {KR : Matrix (Word (buffer A C) q × Word C q) (Word (buffer A C) q × Word C q) ℂ}
    (hL : KL.IsHermitian) (hR : KR.IsHermitian)
    (hK : onAB (Word C q) KL + onBC (Word A q) KR =
      (∑ e ∈ E, k e).submatrix (spinTri A C hs.disj_ends q) (spinTri A C hs.disj_ends q))
    (X : State (Word A q × Word (buffer A C) q)) (Y : State (Word (buffer A C) q × Word C q))
    (hXY : (right X).mat = (left Y).mat) :
    freeValue KL KR X Y - pressure (∑ e ∈ E, k e) ≤ stripConst q κ C₀ C₁ c * Real.exp (-(d ^ 5 / 2)) := by
  have hC₀ := abs_nonneg C₀
  have hC₁ := abs_nonneg C₁
  set d₀ := stripScale q κ C₀ C₁ c with hd₀
  set r := smallErr q κ |C₀| |C₁| d₀ with hr
  have hd₀1 : 1 ≤ d₀ := le_max_left _ _
  have hr0 : 0 ≤ r := smallErr_nonneg (by linarith)
  set Q : ℝ := (q : ℝ) ^ (2 * κ) with hQ
  set r₁ := 6 * (2 * r + (2 * (r + 1) + 2 * (Q * Real.exp (|C₀| * d₀ ^ 4))) * (2 * (r + 1))) with hr₁
  have hr₁0 : 0 ≤ r₁ := by positivity
  have hconst : stripConst q κ C₀ C₁ c = 1 + r₁ * Real.exp (d₀ ^ 5 / 2) := rfl
  rw [hconst]
  rcases le_total d₀ d with h0 | h0
  · refine (many_strips_decay_of_scale hs hc h0 hh hH hm htot hβh hβH hL hR hK X Y hXY).trans ?_
    refine le_mul_of_one_le_left (Real.exp_pos _).le ?_
    have : 0 ≤ r₁ * Real.exp (d₀ ^ 5 / 2) := by positivity
    linarith
  · -- small dimensions
    have hd0 : 0 < d := by linarith
    have hs' := (hs.mono (tot' := Real.exp (|C₀| * d ^ 4)) (βh' := |C₁| * d ^ 9) (βH' := |C₁| * d ^ 21)
      (htot.trans (Real.exp_le_exp.mpr (by gcongr; exact le_abs_self _)))
      (hβh.trans (by gcongr; exact le_abs_self _)) (hβH.trans (by gcongr; exact le_abs_self _))).coe
    have hh1 : 1 ≤ h := by
      have : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) hh
      exact_mod_cast this
    have hH1 : 1 ≤ H := by
      have : (0 : ℝ) < H := lt_of_lt_of_le (by positivity) hH
      exact_mod_cast this
    set T : ℝ := 1 / (2 * (r + 1)) with hT
    have hT0 : 0 < T := by positivity
    have hT1 : T ≤ 1 := by
      rw [hT, div_le_one (by positivity)]; linarith
    have h1 := stripErr_le_smallErr (q := q) (κ := κ) (h := h) (H := H) (m := m) hC₀ hC₁ hd0.le h0 hT0.le hT1
    rw [← hr] at h1
    have hsmall : T ^ 2 * stripErr q κ d (Real.exp (|C₀| * d ^ 4)) (|C₁| * d ^ 9) (|C₁| * d ^ 21) T h H m ≤
        1 / 2 := by
      calc _ ≤ T ^ 2 * r := by gcongr
        _ ≤ T * 1 * r := by rw [sq]; gcongr
        _ = r / (2 * (r + 1)) := by rw [hT]; ring
        _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h3 := hs'.pressure_bound hd0.le hh1 hH1 (by positivity) hT0 hsmall hL hR
      (by rw [hK, ← sum_coe_sort E]) X Y hXY
    rw [sum_coe_sort E fun e => k e] at h3
    have h4 : Real.exp (-(Real.pi / 4 * T)) ≤ 1 := by
      have := Real.pi_pos
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h5 : 1 / T = 2 * (r + 1) := by rw [hT, one_div_one_div]
    have h6 : freeValue KL KR X Y - pressure (∑ e ∈ E, k e) ≤ r₁ := by
      refine h3.trans ?_
      have h7 : (1 / T + 2 * (Q * Real.exp (|C₀| * d ^ 4))) / T * Real.exp (-(Real.pi / 4 * T)) ≤
          (2 * (r + 1) + 2 * (Q * Real.exp (|C₀| * d₀ ^ 4))) * (2 * (r + 1)) := by
        rw [div_eq_mul_one_div _ T, h5]
        calc _ ≤ (2 * (r + 1) + 2 * (Q * Real.exp (|C₀| * d₀ ^ 4))) * (2 * (r + 1)) * 1 := by gcongr
          _ = _ := mul_one _
      rw [hr₁]
      linarith
    refine h6.trans ?_
    have h7 : 1 ≤ Real.exp (d₀ ^ 5 / 2) * Real.exp (-(d ^ 5 / 2)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : d ^ 5 ≤ d₀ ^ 5 := by gcongr
      linarith
    calc r₁ = r₁ * 1 := (mul_one _).symm
      _ ≤ r₁ * (Real.exp (d₀ ^ 5 / 2) * Real.exp (-(d ^ 5 / 2))) := by gcongr
      _ ≤ _ := by
        have := Real.exp_pos (-(d ^ 5 / 2))
        nlinarith

/-- **Lemma 22 for the Gibbs state itself**: the conditional mutual information `I(A : C | B)` of the state
`e^{-K} / Tr e^{-K}` obeys the bound (376). -/
theorem _root_.GibbsDepth.many_strips_cmi_decay
    (hs : StripSystem A C E k S ord exc B big ch κ m h H d tot βh βH)
    (hc : 0 < c) (hd : 1 ≤ d) (hh : c * d ^ 8 ≤ h) (hH : c * d ^ 20 ≤ H)
    (hm : c * d ^ 32 ≤ m) (htot : tot ≤ Real.exp (C₀ * d ^ 4)) (hβh : βh ≤ C₁ * d ^ 9)
    (hβH : βH ≤ C₁ * d ^ 21) (σ : State (Word V q))
    (hσ : σ.mat = (trace (NormedSpace.exp (-∑ e ∈ E, k e)))⁻¹ • NormedSpace.exp (-∑ e ∈ E, k e)) :
    ThermalSeparability.conditional (σ.relabel (spinTri A C hs.disj_ends q)) ≤
      stripConst q κ C₀ C₁ c * Real.exp (-(d ^ 5 / 2)) := by
  obtain ⟨KL, KR, hL, hR, hK⟩ := hs.exists_split
  have h1 := conditional_eq_freeValue_sub_pressure hL hR (σ.relabel (spinTri A C hs.disj_ends q)) (by
      have h2 : trace ((NormedSpace.exp (-∑ e ∈ E, k e)).submatrix (spinTri A C hs.disj_ends q)
          (spinTri A C hs.disj_ends q)) = trace (NormedSpace.exp (-∑ e ∈ E, k e)) :=
        (spinTri A C hs.disj_ends q).sum_comp fun i => (NormedSpace.exp (-∑ e ∈ E, k e)) i i
      rw [State.relabel_mat, hσ, hK, BufferDecay.exp_neg_submatrix, h2]
      rfl)
  rw [h1, hK, pressure_submatrix]
  exact many_strips_decay hs hc hd hh hH hm htot hβh hβH hL hR hK _ _
    (ThermalSeparability.same_middle _).symm

end Main

/-! ## Criteria for the hypotheses on balls -/

section Criteria
variable {V ι : Type*} [DecidableEq V] {A C D : Finset V} {E : Finset ι} {S : ι → Finset V}
  {ord : ι → Prop} {e : ι} {n : ℕ}

omit [DecidableEq V] in
theorem ClearBall.mono {m : ℕ} (h : ClearBall A C E S ord n e) (hm : m ≤ n) : ClearBall A C E S ord m e :=
  fun f hf hn => h f hf (hn.mono hm)

omit [DecidableEq V] in
/-- Every term within `n` steps from `e` lies in the ball of radius `n r` around the support of `e`, if all
terms that meet this ball have diameter at most `r`. Terms of larger diameter are allowed elsewhere. -/
theorem WithinSteps.exists_dist_le {dist : V → V → ℕ} {r : ℕ} (h0 : ∀ v, dist v v = 0)
    (htri : ∀ u v w, dist u w ≤ dist u v + dist v w)
    (hr : ∀ f ∈ E, (∃ u ∈ S e, ∃ v ∈ S f, dist u v ≤ n * r) → ∀ v ∈ S f, ∀ w ∈ S f, dist v w ≤ r) {f : ι}
    (hf : f ∈ E) (h : WithinSteps E S n e f) : ∀ v ∈ S f, ∃ u ∈ S e, dist u v ≤ n * r := by
  have key : ∀ m ≤ n, ∀ f ∈ E, WithinSteps E S m e f → ∀ v ∈ S f, ∃ u ∈ S e, dist u v ≤ m * r := by
    intro m
    induction m with
    | zero =>
      rintro _ f _ rfl v hv
      exact ⟨v, hv, by rw [h0]; exact Nat.zero_le _⟩
    | succ m ih =>
      intro hm f hf hn v hv
      rcases hn with h1 | ⟨g, hg, h1, h2⟩
      · obtain ⟨u, hu, h3⟩ := ih (by omega) f hf h1 v hv
        exact ⟨u, hu, h3.trans (Nat.mul_le_mul_right r (Nat.le_succ m))⟩
      · obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp h2
        obtain ⟨u, hu, h3⟩ := ih (by omega) g hg h1 x hx
        have h4 := hr f hf ⟨u, hu, x, hx', h3.trans (Nat.mul_le_mul_right r (by omega))⟩ x hx' v hv
        refine ⟨u, hu, (htri u x v).trans ?_⟩
        rw [Nat.succ_mul]
        exact add_le_add h3 h4
  exact key n le_rfl f hf h

omit [DecidableEq V] in
theorem WithinSteps.nonempty (he : (S e).Nonempty) {f : ι} (h : WithinSteps E S n e f) : (S f).Nonempty := by
  induction n generalizing f with
  | zero => rw [show f = e from h]; exact he
  | succ n ih =>
    rcases h with h1 | ⟨g, -, -, h2⟩
    · exact ih h1
    · obtain ⟨x, -, hx⟩ := Finset.not_disjoint_iff.mp h2
      exact ⟨x, hx⟩

omit [DecidableEq V] in
/-- A ball in chains is ordinary and avoids the ends, if this holds for all terms that meet a ball of radius
`n r` for some distance, and these terms have diameter at most `r`. -/
theorem clearBall_of_dist {dist : V → V → ℕ} {r : ℕ} (h0 : ∀ v, dist v v = 0)
    (htri : ∀ u v w, dist u w ≤ dist u v + dist v w) (he : (S e).Nonempty)
    (h : ∀ f ∈ E, (∃ u ∈ S e, ∃ v ∈ S f, dist u v ≤ n * r) → (∀ v ∈ S f, ∀ w ∈ S f, dist v w ≤ r) ∧
      ord f ∧ Disjoint (S f) A ∧ Disjoint (S f) C) : ClearBall A C E S ord n e := by
  intro f hf hn
  obtain ⟨v, hv⟩ := hn.nonempty he
  obtain ⟨u, hu, h1⟩ := WithinSteps.exists_dist_le h0 htri (fun f hf h1 => (h f hf h1).1) hf hn v hv
  exact (h f hf ⟨u, hu, v, hv, h1⟩).2

/-- The condition on the cut of an ordinary strip `D` in the form of the paper: all terms that meet the strip
are ordinary, and no chain of at most `n` steps leads from `e` to a term that meets the strip and an end. -/
theorem clearBall_of_strip (hstrip : ∀ f ∈ E, ¬ Disjoint (S f) D → S f ⊆ D ∪ (A ∪ C))
    (hord : ∀ f ∈ E, ¬ Disjoint (S f) D → ord f) (he : (S e).Nonempty) (heD : S e ⊆ D)
    (hfar : ∀ f ∈ E, WithinSteps E S n e f → ¬ Disjoint (S f) D → Disjoint (S f) A ∧ Disjoint (S f) C) :
    ClearBall A C E S ord n e := by
  have key : ∀ m ≤ n, ∀ f ∈ E, WithinSteps E S m e f → S f ⊆ D := by
    intro m
    induction m with
    | zero => rintro _ f _ rfl; exact heD
    | succ m ih =>
      intro hm f hf hn
      have hn' := hn.mono hm
      rcases hn with h1 | ⟨g, hg, h1, h2⟩
      · exact ih (by omega) f hf h1
      · obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp h2
        have h3 : ¬ Disjoint (S f) D := Finset.not_disjoint_iff.mpr ⟨x, hx', ih (by omega) g hg h1 hx⟩
        obtain ⟨h4, h5⟩ := hfar f hf hn' h3
        intro v hv
        rcases mem_union.mp (hstrip f hf h3 hv) with h6 | h6
        · exact h6
        · rcases mem_union.mp h6 with h7 | h7
          · exact absurd h7 (Finset.disjoint_left.mp h4 hv)
          · exact absurd h7 (Finset.disjoint_left.mp h5 hv)
  intro f hf hn
  obtain ⟨v, hv⟩ := hn.nonempty he
  have h1 : ¬ Disjoint (S f) D := Finset.not_disjoint_iff.mpr ⟨v, hv, key n le_rfl f hf hn hv⟩
  exact ⟨hord f hf h1, hfar f hf hn h1⟩

end Criteria

end ManyStrips
end GibbsDepth
