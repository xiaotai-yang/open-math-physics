import GibbsDepth.ExecGeometryAux

/-!
# Geometry of the executor

A linear combination with exponentially many terms is executed as an average over a classical key. The key is
prepared once and copied to all regions of a box, and every region applies the operator that belongs to the
key on its own data, with a free circuit. At the end the copies and the preparation are undone. The depth of
the order of the side of the box comes from a bounded number of permutations of the box and from two passes
that copy the key.

**Programs.** `RegionProgram L q Z c R s d T`: a key with a law of preparation depth `d` (`KeyLaw`), at most
`c` rounds of at most `R` regions each, and for every region the family of its operators as a block of depth
`d` at scale one. The regions of one round have disjoint data, and all data lie in `Z`. Regions of different
rounds may overlap. A region has at most `s ^ 2` spins, with its copy of the key and its work, and all blank
spins together are at most `T`. `RegionProgram.op` is the average over the key of the products over all
regions.

**Main results**
* `RegionProgram.boxBlock`: a block of `P.op` at scale one by a nearest-neighbor circuit in a box of side
  `n`, of depth `execDepth c n s d d = (12 c + 48) n + (c + 2) d (8 s + 2)`. The blank sites are any `T` sites
  of the box.
* `RegionProgram.mono`, `RegionProgram.mul`, `RegionProgram.affine`: larger bounds, products, and linear
  combinations with the identity. `RegionProgram.work_le`: at most `(5 c R + 2) s ^ 2` blank sites are needed.
* `BoxBlock.amplify`: Proposition 4 in a box of the lattice. The reflections about the blank word are exact
  phases of depth `C N` with one further blank site (`exists_box_phase`), and one site adjusts the scale.
* `phaseCircuits_of_programs`: hypothesis (H1) of the local updates (`PhaseCircuits`) from programs for the
  phases.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open WordPhase Blocks LocalUpdates

/-- **Programs for regions.** A classical key with the digits `K` has the law `p`. The region `ρ` has the data
`Q ρ`, and it applies `G ρ κ` if the key is `κ`. The regions work in rounds: the regions of one round have
disjoint data, and regions of different rounds may overlap. The bounds `c`, `R`, `s`, `d`, `T` are explained
at the fields. -/
structure RegionProgram (L q : ℕ) [NeZero L] [NeZero q] (Z : Finset (Site L)) (c R s d T : ℕ) where
  /-- the digits of the key -/
  K : Type
  /-- the regions -/
  ι : Type
  [fintypeK : Fintype K]
  [decK : DecidableEq K]
  /-- the number of private blank spins of one region -/
  w : ℕ
  /-- the number of further spins for the preparation of the key -/
  w' : ℕ
  /-- the law of the key -/
  p : Word K q → ℝ
  /-- the data of a region -/
  Q : ι → Finset (Site L)
  /-- the operator of a region for every key -/
  G : ∀ ρ, Word K q → Op (Q ρ) q
  /-- the rounds, as lists of regions -/
  rounds : List (List ι)
  /-- the key is prepared in depth `d` -/
  law : KeyLaw d w' p
  /-- one circuit of depth `d` on the data, the key and `w` blank spins applies `G ρ κ` for the key `κ` -/
  block : ∀ ρ, HasBlock d w 1 (choice (G ρ))
  /-- every region is used at most once -/
  nodup : rounds.flatten.Nodup
  /-- there are at most `c` rounds -/
  length_le : rounds.length ≤ c
  /-- a round has at most `R` regions, and they have disjoint data -/
  disjoint : ∀ l ∈ rounds, l.length ≤ R ∧ l.Pairwise fun ρ ρ' => Disjoint (Q ρ) (Q ρ')
  /-- all data lie in `Z` -/
  data : ∀ ρ, Q ρ ⊆ Z
  /-- a region has at most `s ^ 2` spins, with its copy of the key and its blank spins -/
  area : ∀ ρ, #(Q ρ) + Fintype.card K + w ≤ s ^ 2
  /-- the preparation of the key uses at most `s ^ 2` spins -/
  area_key : Fintype.card K + w' ≤ s ^ 2
  /-- the copies of the key and all blank spins together are at most `T` -/
  work : (4 * rounds.flatten.length + 1) * Fintype.card K + rounds.flatten.length * w + w' ≤ T

attribute [instance] RegionProgram.fintypeK RegionProgram.decK

section Exec
variable {L q : ℕ} [NeZero L] [NeZero q] {Z A : Finset (Site L)} {c R s d T n : ℕ} {a b : ZMod L}

/-- The operator of a program: the average over the key of the products over all regions. -/
def RegionProgram.op (P : RegionProgram L q Z c R s d T) : Op (Site L) q :=
  ∑ κ, (P.p κ : ℂ) • (P.rounds.flatten.map fun ρ => embed (P.Q ρ) (P.G ρ κ)).prod

open ExecGeometry

namespace RegionProgram

/-- The operator of a program acts on the sites of `Z`. -/
theorem supportedOn_op (P : RegionProgram L q Z c R s d T) : SupportedOn Z P.op :=
  SupportedOn.sum fun κ _ => (SupportedOn.list_prod fun X hX => by
    obtain ⟨ρ, -, rfl⟩ := List.mem_map.mp hX
    exact (supportedOn_embed _ _).mono (P.data ρ)).smul _

/-- The number of blank sites of a program is at most `(5 c R + 2) s ^ 2`. -/
theorem work_le (P : RegionProgram L q Z c R s d T) : (4 * P.rounds.flatten.length + 1) * Fintype.card P.K +
    P.rounds.flatten.length * P.w + P.w' ≤ (5 * (c * R) + 2) * s ^ 2 := by
  refine work_bound (length_flatten_le P.length_le fun l hl => (P.disjoint l hl).1) P.area_key ?_
  rcases P.rounds.flatten.eq_nil_or_concat with h | ⟨l, ρ, -⟩
  · exact .inl (by rw [h]; rfl)
  · have := P.area ρ
    exact .inr (by omega)

/-- All bounds may be enlarged. -/
theorem mono (P : RegionProgram L q Z c R s d T) {Z' : Finset (Site L)} {c' R' s' d' T' : ℕ} (hZ : Z ⊆ Z')
    (hc : c ≤ c') (hR : R ≤ R') (hs : s ≤ s') (hd : d ≤ d') (hT : T ≤ T') :
    ∃ P' : RegionProgram L q Z' c' R' s' d' T', P'.op = P.op := by
  have hs2 : s ^ 2 ≤ s' ^ 2 := Nat.pow_le_pow_left hs 2
  exact ⟨{ K := P.K, ι := P.ι, w := P.w, w' := P.w', p := P.p, Q := P.Q, G := P.G, rounds := P.rounds
           law := P.law.mono hd le_rfl
           block := fun ρ => (P.block ρ).mono hd le_rfl
           nodup := P.nodup
           length_le := P.length_le.trans hc
           disjoint := fun l hl => ⟨(P.disjoint l hl).1.trans hR, (P.disjoint l hl).2⟩
           data := fun ρ => (P.data ρ).trans hZ
           area := fun ρ => (P.area ρ).trans hs2
           area_key := P.area_key.trans hs2
           work := P.work.trans hT }, rfl⟩

/-- The private blank spins of the regions, or zero if there is no region. -/
theorem exists_work (P : RegionProgram L q Z c R s d T) : ∃ w₀ : ℕ, Fintype.card P.K + w₀ ≤ s ^ 2 ∧
    ∀ ρ, HasBlock d w₀ 1 (choice (P.G ρ)) ∧ #(P.Q ρ) + Fintype.card P.K + w₀ ≤ s ^ 2 := by
  rcases isEmpty_or_nonempty P.ι with h | ⟨⟨ρ⟩⟩
  · exact ⟨0, by have := P.area_key; omega, fun ρ => (h.false ρ).elim⟩
  · exact ⟨P.w, by have := P.area ρ; omega, fun ρ => ⟨P.block ρ, P.area ρ⟩⟩

/-- **Products of programs.** The keys are independent, and the rounds are done one after the other. -/
theorem mul {c₁ c₂ T₁ T₂ : ℕ} (P₁ : RegionProgram L q Z c₁ R s d T₁) (P₂ : RegionProgram L q Z c₂ R s d T₂) :
    ∃ P : RegionProgram L q Z (c₁ + c₂) R (2 * s) d ((5 * ((c₁ + c₂) * R) + 2) * (2 * s) ^ 2),
      P.op = P₁.op * P₂.op := by
  obtain ⟨w₁, hw₁, h₁⟩ := P₁.exists_work
  obtain ⟨w₂, hw₂, h₂⟩ := P₂.exists_work
  have hs2 : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
  have hk₁ := P₁.area_key
  have hk₂ := P₂.area_key
  let Q : P₁.ι ⊕ P₂.ι → Finset (Site L) := Sum.elim P₁.Q P₂.Q
  let G : ∀ ρ, Word (P₁.K ⊕ P₂.K) q → Op (Q ρ) q := fun ρ => match ρ with
    | Sum.inl ρ => fun κ => P₁.G ρ fun i => κ (Sum.inl i)
    | Sum.inr ρ => fun κ => P₂.G ρ fun i => κ (Sum.inr i)
  let rounds : List (List (P₁.ι ⊕ P₂.ι)) :=
    P₁.rounds.map (List.map Sum.inl) ++ P₂.rounds.map (List.map Sum.inr)
  have hfl : rounds.flatten = P₁.rounds.flatten.map Sum.inl ++ P₂.rounds.flatten.map Sum.inr := by
    simp only [rounds, List.flatten_append, List.map_flatten]
  have hlen : rounds.length ≤ c₁ + c₂ := by
    simp only [rounds, List.length_append, List.length_map]
    exact Nat.add_le_add P₁.length_le P₂.length_le
  have hdis : ∀ l ∈ rounds, l.length ≤ R ∧ l.Pairwise fun ρ ρ' => Disjoint (Q ρ) (Q ρ') := by
    intro l hl
    rcases List.mem_append.mp hl with hl | hl <;> obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    · have h := P₁.disjoint l' hl'
      exact ⟨by rw [List.length_map]; exact h.1, List.pairwise_map.mpr h.2⟩
    · have h := P₂.disjoint l' hl'
      exact ⟨by rw [List.length_map]; exact h.1, List.pairwise_map.mpr h.2⟩
  have hkey : Fintype.card (P₁.K ⊕ P₂.K) + (P₁.w' + P₂.w') ≤ (2 * s) ^ 2 := by
    rw [Fintype.card_sum, hs2]; omega
  have harea : ∀ ρ, #(Q ρ) + Fintype.card (P₁.K ⊕ P₂.K) + max w₁ w₂ ≤ (2 * s) ^ 2 := by
    intro ρ
    rw [Fintype.card_sum, hs2]
    have hm : max w₁ w₂ ≤ s ^ 2 := max_le (by omega) (by omega)
    rcases ρ with ρ | ρ
    · have := (h₁ ρ).2
      change #(P₁.Q ρ) + _ + _ ≤ _
      omega
    · have := (h₂ ρ).2
      change #(P₂.Q ρ) + _ + _ ≤ _
      omega
  refine ⟨{ K := P₁.K ⊕ P₂.K, ι := P₁.ι ⊕ P₂.ι, w := max w₁ w₂, w' := P₁.w' + P₂.w'
            p := fun κ => P₁.p (fun i => κ (Sum.inl i)) * P₂.p fun i => κ (Sum.inr i)
            Q := Q, G := G, rounds := rounds
            law := P₁.law.prod P₂.law
            block := fun ρ => ?_
            nodup := ?_
            length_le := hlen
            disjoint := hdis
            data := fun ρ => by
              rcases ρ with ρ | ρ
              · exact P₁.data ρ
              · exact P₂.data ρ
            area := harea
            area_key := hkey
            work := ?_ }, ?_⟩
  · rcases ρ with ρ | ρ
    · have h := ((h₁ ρ).1.extend ((Function.Embedding.refl (P₁.Q ρ)).sumMap (Function.Embedding.inl :
        P₁.K ↪ P₁.K ⊕ P₂.K))).mono le_rfl (le_max_left w₁ w₂)
      rwa [← choice_comp] at h
    · have h := ((h₂ ρ).1.extend ((Function.Embedding.refl (P₂.Q ρ)).sumMap (Function.Embedding.inr :
        P₂.K ↪ P₁.K ⊕ P₂.K))).mono le_rfl (le_max_right w₁ w₂)
      rwa [← choice_comp] at h
  · rw [hfl, List.nodup_append]
    refine ⟨P₁.nodup.map Sum.inl_injective, P₂.nodup.map Sum.inr_injective, fun x hx y hy e => ?_⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hy
    cases e
  · refine work_bound (length_flatten_le hlen fun l hl => (hdis l hl).1) hkey ?_
    rcases rounds.flatten.eq_nil_or_concat with h | ⟨l, ρ, -⟩
    · exact .inl (by rw [h]; rfl)
    · have := harea ρ
      exact .inr (by omega)
  · change ∑ κ : Word (P₁.K ⊕ P₂.K) q,
      ((P₁.p (fun i => κ (Sum.inl i)) * P₂.p fun i => κ (Sum.inr i) : ℝ) : ℂ) •
        (rounds.flatten.map fun ρ => embed (Q ρ) (G ρ κ)).prod = _
    rw [KeyPreparation.sum_word, op, op, Finset.sum_mul_sum]
    refine sum_congr rfl fun κ₁ _ => sum_congr rfl fun κ₂ _ => ?_
    rw [hfl, List.map_append, List.prod_append, List.map_map, List.map_map, smul_mul_smul_comm,
      Complex.ofReal_mul]
    rfl

/-- The depth of the circuits of a program that is run under the condition of a flag. -/
def controlDepth (q s d : ℕ) : ℕ := d * synthDepth q 3 + 2 * (synthDepth q 2 + (2 * Nat.log 2 s + 2)) + 1

/-- **A linear combination with the identity.** One more digit of the key decides if the program is run. -/
theorem affine (hq : 2 ≤ q) (P : RegionProgram L q Z c R s d T) (hR : 1 ≤ R) (hs : 1 ≤ s) {u v : ℂ}
    (huv : ‖u‖ + ‖v‖ ≤ 1) :
    ∃ P' : RegionProgram L q Z (c + 1) R (2 * s) (controlDepth q s d) ((5 * ((c + 1) * R) + 2) * (2 * s) ^ 2),
      P'.op = u • 1 + v • P.op := by
  classical
  obtain ⟨w₀, hw₀, h₀⟩ := P.exists_work
  have h10 := one_ne_zero_letter hq
  have hv1 : ‖v‖ ≤ 1 := by linarith [norm_nonneg u]
  have hs2 : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
  have hs3 : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ hs
  have hk := P.area_key
  -- the helper spins of the controlled circuits
  have hlog : s ^ 2 + 1 ≤ 2 ^ (2 * Nat.log 2 s + 2) := by
    have h1 : s < 2 ^ (Nat.log 2 s + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
    calc s ^ 2 + 1 ≤ (s + 1) ^ 2 := by nlinarith
      _ ≤ (2 ^ (Nat.log 2 s + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = _ := by rw [← pow_mul]; congr 1; ring
  -- the law of the flag, and the number that belongs to it
  let p₀ : Fin q → ℝ := fun a => if a = 1 then ‖v‖ else if a = 0 then 1 - ‖v‖ else 0
  let χ : Fin q → ℂ := fun a => if a = 1 then v / ‖v‖ else if a = 0 then u / ((1 - ‖v‖ : ℝ) : ℂ) else 0
  have hp0 (a) : 0 ≤ p₀ a := by
    simp only [p₀]
    split_ifs
    · exact norm_nonneg v
    · linarith
    · exact le_rfl
  have hsum {E : Type} [AddCommGroup E] [Module ℂ E] (F : Fin q → E) (hF : ∀ a, a ≠ 1 → a ≠ 0 → F a = 0) :
      ∑ a, F a = F 1 + F 0 := by
    rw [← sum_subset (subset_univ {1, 0}) fun a _ ha => ?_, sum_pair h10]
    simp only [mem_insert, mem_singleton, not_or] at ha
    exact hF a ha.1 ha.2
  have hp1 : ∑ a, p₀ a = 1 := by
    have h1 : ∑ a, ((p₀ a : ℝ) : ℂ) = ((p₀ 1 : ℝ) : ℂ) + ((p₀ 0 : ℝ) : ℂ) := hsum _ fun a h1 h0 => by
      simp [p₀, h1, h0]
    have h2 : p₀ 1 + p₀ 0 = 1 := by simp [p₀, h10.symm]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_add] at h1
    rw [Complex.ofReal_injective h1, h2]
  have hχ (a) : ‖χ a‖ ≤ 1 := by
    simp only [χ]
    split_ifs
    · rw [norm_div, Complex.norm_real, norm_norm]; exact div_self_le_one _
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact div_le_one_of_le₀ (by linarith) (by linarith)
    · simp
  let Q : Option P.ι → Finset (Site L) := fun ρ => ρ.elim ∅ P.Q
  let G : ∀ ρ, Word (Option P.K) q → Op (Q ρ) q := fun ρ => match ρ with
    | none => fun κ => χ (κ none) • 1
    | some ρ => fun κ => if κ none = 1 then P.G ρ (fun i => κ (some i)) else 1
  let rounds : List (List (Option P.ι)) := [none] :: P.rounds.map (List.map some)
  have hfl : rounds.flatten = none :: P.rounds.flatten.map some := by
    simp only [rounds, List.flatten_cons, List.map_flatten, List.singleton_append]
  have hlen : rounds.length ≤ c + 1 := by
    simp only [rounds, List.length_cons, List.length_map]
    exact Nat.succ_le_succ P.length_le
  have hdis : ∀ l ∈ rounds, l.length ≤ R ∧ l.Pairwise fun ρ ρ' => Disjoint (Q ρ) (Q ρ') := by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨by simpa using hR, List.pairwise_singleton _ _⟩
    · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
      have h := P.disjoint l' hl'
      exact ⟨by rw [List.length_map]; exact h.1, List.pairwise_map.mpr h.2⟩
  have hkey : Fintype.card (Option P.K) + P.w' ≤ (2 * s) ^ 2 := by
    rw [Fintype.card_option, hs2]; omega
  have harea : ∀ ρ, #(Q ρ) + Fintype.card (Option P.K) + (w₀ + (s ^ 2 + 1)) ≤ (2 * s) ^ 2 := by
    intro ρ
    rw [Fintype.card_option, hs2]
    rcases ρ with _ | ρ
    · change #(∅ : Finset (Site L)) + _ + _ ≤ _
      rw [card_empty]
      omega
    · have := (h₀ ρ).2
      change #(P.Q ρ) + _ + _ ≤ _
      omega
  have hlaw : KeyLaw (controlDepth q s d) P.w' fun κ : Word (Option P.K) q =>
      p₀ (κ none) * P.p fun i => κ (some i) := by
    have h1 : KeyLaw 1 0 fun κ : Word Unit q => ∏ i, p₀ (κ i) := .product (fun _ => hp0) fun _ => hp1
    have h2 := ((h1.mono (d' := controlDepth q s d) (by unfold controlDepth; omega) le_rfl).prod
      (P.law.mono (d' := controlDepth q s d) (by
        have : 1 ≤ synthDepth q 3 := Nat.one_le_pow _ _ (by have := NeZero.pos q; positivity)
        unfold controlDepth; nlinarith) le_rfl)).reindex
        ((Equiv.sumComm Unit P.K).trans (Equiv.optionEquivSumPUnit P.K).symm)
    rw [zero_add] at h2
    exact h2.congr fun κ => by rw [Fintype.prod_unique]; rfl
  refine ⟨{ K := Option P.K, ι := Option P.ι, w := w₀ + (s ^ 2 + 1), w' := P.w'
            p := fun κ => p₀ (κ none) * P.p fun i => κ (some i)
            Q := Q, G := G, rounds := rounds
            law := hlaw
            block := fun ρ => ?_
            nodup := ?_
            length_le := hlen
            disjoint := hdis
            data := fun ρ => by
              rcases ρ with _ | ρ
              · exact empty_subset _
              · exact P.data ρ
            area := harea
            area_key := hkey
            work := ?_ }, ?_⟩
  · rcases ρ with _ | ρ
    · exact (HasBlock.letter hq none hχ).mono (by unfold controlDepth; omega) (by omega)
    · have h1 := (h₀ ρ).2
      have h2 := controlled_block hq (h₀ ρ).1 (n := s ^ 2 + 1) (k := 2 * Nat.log 2 s + 2)
        (by rw [Fintype.card_coe]; omega) hlog
      exact h2.mono (by unfold controlDepth; omega) le_rfl
  · rw [hfl, List.nodup_cons]
    refine ⟨fun h => ?_, P.nodup.map (Option.some_injective _)⟩
    obtain ⟨x, -, h⟩ := List.mem_map.mp h
    cases h
  · refine work_bound (length_flatten_le hlen fun l hl => (hdis l hl).1) hkey (.inr ?_)
    have := harea none
    omega
  · change ∑ κ : Word (Option P.K) q, ((p₀ (κ none) * P.p fun i => κ (some i) : ℝ) : ℂ) •
      (rounds.flatten.map fun ρ => embed (Q ρ) (G ρ κ)).prod = _
    rw [sum_word_option]
    -- the operator that belongs to the letter `a` of the flag
    have hF (a : Fin q) (κ : Word P.K q) :
        (rounds.flatten.map fun ρ => embed (Q ρ) (G ρ fun o => o.elim a κ)).prod =
          χ a • if a = 1 then (P.rounds.flatten.map fun ρ => embed (P.Q ρ) (P.G ρ κ)).prod else 1 := by
      have h1 : embed (Q none) (G none fun o => o.elim a κ) = χ a • (1 : Op (Site L) q) := by
        change embed ∅ (χ a • 1) = _
        rw [map_smul, map_one]
      rw [hfl, List.map_cons, List.prod_cons, List.map_map, h1, Matrix.smul_mul, Matrix.one_mul]
      congr 1
      split_ifs with ha
      · refine congrArg List.prod (List.map_congr_left fun ρ _ => ?_)
        change embed (P.Q ρ) (if a = 1 then P.G ρ κ else 1) = _
        rw [if_pos ha]
      · refine List.prod_eq_one fun X hX => ?_
        obtain ⟨ρ, -, rfl⟩ := List.mem_map.mp hX
        change embed (P.Q ρ) (if a = 1 then P.G ρ κ else 1) = _
        rw [if_neg ha, map_one]
    rw [hsum _ fun a h1 h0 => sum_eq_zero fun κ _ => by
      rw [hF]
      simp [p₀, h1, h0]]
    rw [add_comm]
    congr 1
    · -- the flag is zero
      have h1 (κ : Word P.K q) : ((p₀ 0 * P.p κ : ℝ) : ℂ) • (χ 0 • if (0 : Fin q) = 1 then
          (P.rounds.flatten.map fun ρ => embed (P.Q ρ) (P.G ρ κ)).prod else 1) =
            (P.p κ : ℂ) • (u • (1 : Op (Site L) q)) := by
        rw [if_neg h10.symm, smul_smul, smul_smul]
        congr 1
        simp only [p₀, χ, if_neg h10.symm, if_true]
        push_cast
        by_cases hv : (1 : ℂ) - ‖v‖ = 0
        · have h2 : ‖v‖ = 1 := by
            have : (1 - ‖v‖ : ℝ) = 0 := by exact_mod_cast hv
            linarith
          have h3 : u = 0 := norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg u))
          rw [h3]; simp
        · field_simp
      refine (sum_congr rfl fun κ _ => (congrArg _ (hF 0 κ)).trans (h1 κ)).trans ?_
      rw [← sum_smul, ← Complex.ofReal_sum, P.law.sum_eq_one, Complex.ofReal_one, one_smul]
    · -- the flag is one
      have h1 (κ : Word P.K q) : ((p₀ 1 * P.p κ : ℝ) : ℂ) • (χ 1 • if (1 : Fin q) = 1 then
          (P.rounds.flatten.map fun ρ => embed (P.Q ρ) (P.G ρ κ)).prod else 1) =
            v • ((P.p κ : ℂ) • (P.rounds.flatten.map fun ρ => embed (P.Q ρ) (P.G ρ κ)).prod) := by
        rw [if_pos rfl, smul_smul, smul_smul]
        congr 1
        simp only [p₀, χ, if_true]
        push_cast
        by_cases hv : (‖v‖ : ℂ) = 0
        · have h2 : v = 0 := norm_eq_zero.mp (by exact_mod_cast hv)
          rw [h2]; simp
        · field_simp
      refine (sum_congr rfl fun κ _ => (congrArg _ (hF 1 κ)).trans (h1 κ)).trans ?_
      rw [← smul_sum]
      rfl

end RegionProgram

/-- **Execution of a program on the lattice.** A box of side `n` contains the data `Z` and a set `A` of at
least `T` other sites, and it has room for `R` squares of side `s`. Then a nearest-neighbor circuit of depth
`execDepth c n s d d` in the box is a block of the operator of the program at scale one, with the work sites
`A`. -/
theorem RegionProgram.boxBlock (P : RegionProgram L q Z c R s d T) (hn : n ≤ L) (hs : 0 < s) (hsn : s ≤ n)
    (hR : R ≤ (n / s) ^ 2) (hZ : Z ⊆ box a b n n) (hA : A ⊆ box a b n n) (hZA : Disjoint Z A) (hT : T ≤ #A) :
    BoxBlock a b n (execDepth c n s d d) 1 (Z ∪ A) A P.op :=
  ExecGeometry.exec_block hn hs hsn hR hZ hA hZA P.law P.block P.nodup P.length_le P.disjoint P.data P.area
    P.area_key (P.work.trans hT)

/-- **Amplification in a box of the lattice (Proposition 4).** Let `M` have a block of scale `α` in a box of
side `N`, with the work sites `A`, and let `M` be within `δ ≤ 1/4` of a unitary `U₀`. A circuit in the box
with `2 ⌈α⌉ + 1` uses of the block and `2 ⌈α⌉` phases about the blank word, each of depth `C N`, acts like
`U₀` with the relative error `11 δ` on all vectors that are blank on `A` and at two more sites `x` and `y`.
The site `x` adjusts the scale, and the site `y` is used by the phases. -/
theorem BoxBlock.amplify (hq : 2 ≤ q) {N d₁ : ℕ} {α δ : ℝ} {Λ : Finset (Site L)} {M U₀ : Op (Site L) q}
    (h : BoxBlock a b N d₁ α Λ A M) (hN : N ≤ L) {x y : Site L} (hx : x ∈ box a b N N) (hy : y ∈ box a b N N)
    (hxΛ : x ∉ Λ) (hyΛ : y ∉ Λ) (hxy : x ≠ y) (hM : SupportedOn (Λ \ A) M)
    (hU₀ : U₀ ∈ unitary (Op (Site L) q)) (hU₀' : SupportedOn (Λ \ A) U₀) (hδ : ‖M - U₀‖ ≤ δ)
    (hδ' : δ ≤ 1 / 4) :
    ∃ U : Op (Site L) q, DepthOn (box a b N N) (amplifyDepth α d₁ (ctlConst q * N)) U ∧
      SupportedOn (insert x (insert y Λ)) U ∧ ∀ ψ : Word (Site L) q → ℂ, Blank (insert x (insert y A)) ψ →
        vnorm (U *ᵥ ψ - U₀ *ᵥ ψ) ≤ 11 * δ * vnorm ψ := by
  classical
  obtain ⟨hα, hAΛ, hΛ, W, hWd, hWs, hW⟩ := h
  have h1N : 1 ≤ N := by
    obtain ⟨i, hi, -⟩ := mem_box.mp hx
    omega
  -- the scale
  obtain ⟨hs0, hs1⟩ := scale_bound hα
  set j := ⌈α⌉₊ with hj
  have hj1 : 1 ≤ j := Nat.one_le_ceil_iff.mpr hα
  set σ := Real.sin (Real.pi / (4 * (j : ℝ) + 2)) with hσ
  have hr1 : α * σ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hs1 hs0.le
    rwa [inv_mul_cancel₀ hs0.ne'] at this
  obtain ⟨G₀, hG₀d, hG₀s, hG₀⟩ := exists_site_rotation (q := q) hq hx (mul_nonneg hα.le hs0.le) hr1
  -- the blank sites `A` and `x`
  set A₁ : Finset (Site L) := insert x A with hA₁
  have hxA : x ∉ A := fun h => hxΛ (hAΛ h)
  have hyA₁ : y ∉ A₁ := fun h => (mem_insert.mp h).elim (fun e => hxy e.symm) fun h => hyΛ (hAΛ h)
  have hA₁box : A₁ ⊆ box a b N N := insert_subset hx (hAΛ.trans hΛ)
  have hPs (S : Finset (Site L)) : SupportedOn S (letterProj S (0 : Word (Site L) q)) :=
    FreeCircuits.supportedOn_letterProj S 0
  have hPA : letterProj A₁ (0 : Word (Site L) q) = letterProj {x} 0 * letterProj A 0 := by
    rw [hA₁, insert_eq, letterProj_union]
  have c1 : letterProj {x} (0 : Word (Site L) q) * letterProj A 0 = letterProj A 0 * letterProj {x} 0 := by
    rw [← letterProj_union, ← letterProj_union, union_comm]
  have c2 : G₀ * letterProj A 0 = letterProj A 0 * G₀ :=
    hG₀s.mul_comm (hPs A) (disjoint_singleton_left.mpr hxA)
  have c3 : letterProj {x} 0 * M = M * letterProj {x} 0 :=
    (hPs _).mul_comm hM (disjoint_singleton_left.mpr fun h => hxΛ (mem_sdiff.mp h).1)
  set W₁ : Op (Site L) q := W * G₀ with hW₁
  have hW₁d : DepthOn (box a b N N) (d₁ + 1) W₁ := hWd.mul hG₀d
  have hW₁s : SupportedOn (insert x Λ) W₁ :=
    (hWs.mono (subset_insert _ _)).mul (hG₀s.mono (singleton_subset_iff.mpr (mem_insert_self _ _)))
  have hblock : letterProj A₁ 0 * W₁ * letterProj A₁ 0 = (σ : ℂ) • (M * letterProj A₁ 0) := by
    have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    calc letterProj A₁ 0 * W₁ * letterProj A₁ 0
        = letterProj {x} 0 * (letterProj A 0 * W * (G₀ * letterProj A 0)) * letterProj {x} 0 := by
          rw [hW₁]; nth_rewrite 2 [hPA]; rw [c1, hPA]; simp only [Matrix.mul_assoc]
      _ = letterProj {x} 0 * (letterProj A 0 * W * letterProj A 0) * G₀ * letterProj {x} 0 := by
          rw [c2]; simp only [Matrix.mul_assoc]
      _ = (α : ℂ)⁻¹ • ((letterProj {x} 0 * M) * (letterProj A 0 * G₀) * letterProj {x} 0) := by
          rw [hW, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      _ = (α : ℂ)⁻¹ • (M * (letterProj {x} 0 * G₀ * (letterProj A 0 * letterProj {x} 0))) := by
          rw [c3, ← c2]; simp only [Matrix.mul_assoc]
      _ = (α : ℂ)⁻¹ • (M * ((letterProj {x} 0 * G₀ * letterProj {x} 0) * letterProj A 0)) := by
          rw [← c1]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hG₀, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← hPA]
          congr 1
          push_cast
          rw [← mul_assoc, inv_mul_cancel₀ hα', one_mul]
  clear_value W₁
  -- the inclusion of the vectors that are blank on `A` and `x`
  let e : {v // v ∉ A₁} ↪ Site L := Function.Embedding.subtype _
  have he : univ.map e = A₁ᶜ := by ext v; simp [e]
  set E : Matrix (Word (Site L) q) (Word {v // v ∉ A₁} q) ℂ := addWord e 0 with hE
  have hEE : Eᴴ * E = 1 := addWord_star_mul_self _ _
  have hEP : E * Eᴴ = letterProj A₁ 0 := by rw [hE, addWord_mul_star, he, compl_compl]
  have hsub : Λ \ A ⊆ univ.map e := by
    rw [he]
    intro v hv
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hv
    exact mem_compl.mpr fun h => (mem_insert.mp h).elim (fun e => hxΛ (e ▸ h1)) h2
  obtain ⟨m, -, hm⟩ := exists_extendOp e (Z := univ) (hM.mono hsub)
  obtain ⟨u, -, hu⟩ := exists_extendOp e (Z := univ) (hU₀'.mono hsub)
  have huu : u ∈ unitary (Op {v // v ∉ A₁} q) := (extendOp_mem_unitary_iff e).mp (hu ▸ hU₀)
  have hME : M * E = E * m := by rw [← hm]; exact extendOp_mul_addWord e 0 m
  have hUE : U₀ * E = E * u := by rw [← hu]; exact extendOp_mul_addWord e 0 u
  have hdist : ‖m - u‖ ≤ δ := by rwa [← norm_extendOp e, map_sub, hm, hu]
  have hel : Eᴴ * W₁ * E = (σ : ℂ) • m := element_of_projected hEE hEP hblock hME
  have hamp := amplification hW₁d.unitary hEE hEE hj1 hel (Unitary.mem_iff.mp huu).1 hdist hδ'
  -- the reflection about the blank letters
  have hneg : ‖(-1 : ℂ)‖ = 1 := by rw [norm_neg, norm_one]
  obtain ⟨G, hGd, hGs, hG⟩ := exists_box_phase (q := q) hq h1N hN hy hA₁box hyA₁ 0 hneg
  have hrefl : refl E = -phase (letterProj A₁ 0) (-1) := by rw [hE, refl_addWord, he, compl_compl]
  have hyb {R : Op (Site L) q} (hR : SupportedOn (insert x Λ) R) {ψ : Word (Site L) q → ℂ}
      (hψ : Blank {y} ψ) : Blank {y} (R *ᵥ ψ) := hψ.mulVec hR (disjoint_singleton_right.mpr fun h =>
    (mem_insert.mp h).elim (fun e => hxy e.symm) hyΛ)
  have hA₁Λ : A₁ ⊆ insert x Λ := insert_subset_insert x hAΛ
  have hround {ψ : Word (Site L) q → ℂ} (hψ : Blank {y} ψ) : (W₁ * G * W₁ᴴ * G) *ᵥ ψ =
      (W₁ * refl E * W₁ᴴ * refl E) *ᵥ ψ ∧ Blank {y} ((W₁ * refl E * W₁ᴴ * refl E) *ᵥ ψ) := by
    have hph := supportedOn_phase ((hPs A₁).mono hA₁Λ) (-1 : ℂ)
    have b1 := hyb hph hψ
    have b2 := hyb hW₁s.conjTranspose b1
    have b3 := hyb hph b2
    have e1 : W₁ * refl E * W₁ᴴ * refl E =
        W₁ * phase (letterProj A₁ 0) (-1) * W₁ᴴ * phase (letterProj A₁ 0) (-1) := by
      rw [hrefl]; simp only [Matrix.mul_neg, Matrix.neg_mul]; exact neg_neg _
    rw [e1]
    simp only [← mulVec_mulVec]
    rw [hG _ hψ, hG _ b2]
    exact ⟨rfl, hyb hW₁s b3⟩
  have hrounds (k : ℕ) {ψ : Word (Site L) q → ℂ} (hψ : Blank {y} ψ) := pow_mulVec_congr
    (p := fun ψ => Blank {y} ψ) (fun ψ hψ => hround hψ) k hψ
  refine ⟨((W₁ * G * W₁ᴴ * G) ^ j * W₁) * ((-1 : ℂ) ^ j • (1 : Op (Site L) q)), ?_, ?_, fun ψ hψ => ?_⟩
  · have h2 : DepthOn (box a b N N) (j * ((d₁ + 1) + ctlConst q * N + (d₁ + 1) + ctlConst q * N))
        ((W₁ * G * W₁ᴴ * G) ^ j) :=
      depthOn_pow (((hW₁d.mul hGd).mul hW₁d.conjTranspose).mul hGd) j
    refine ((h2.mul hW₁d).mul (depthOn_scalar hx (by rw [norm_pow, hneg, one_pow]))).mono_depth ?_
    rw [amplifyDepth, ← hj]
    apply le_of_eq
    ring
  · have i1 : insert x Λ ⊆ insert x (insert y Λ) := insert_subset_insert x (subset_insert y Λ)
    have i2 : insert y A₁ ⊆ insert x (insert y Λ) := by
      rw [hA₁, Finset.insert_comm]; exact insert_subset_insert x (insert_subset_insert y hAΛ)
    have i3 := (((hW₁s.mono i1).mul (hGs.mono i2)).mul (hW₁s.conjTranspose.mono i1)).mul (hGs.mono i2)
    exact ((i3.pow j).mul (hW₁s.mono i1)).mul ((SupportedOn.one _).smul _)
  · have hψy : Blank {y} ψ := fun v hv s hs => hψ v hv s (by rw [mem_singleton.mp hs]; simp)
    have hψ1 : letterProj A₁ 0 *ᵥ ψ = ψ := KnownWord.letterProj_mulVec_blank fun v hv s hs => hψ v hv s (by
      rcases mem_insert.mp hs with rfl | hs
      · simp
      · simp [hs])
    have hψ2 : E *ᵥ (Eᴴ *ᵥ ψ) = ψ := by rw [mulVec_mulVec, hEP, hψ1]
    have e1 : (((W₁ * G * W₁ᴴ * G) ^ j * W₁) * ((-1 : ℂ) ^ j • (1 : Op (Site L) q))) *ᵥ ψ - U₀ *ᵥ ψ =
        (((-1 : ℂ) ^ j) • ((W₁ * refl E * W₁ᴴ * refl E) ^ j * W₁ * E) - E * u) *ᵥ (Eᴴ *ᵥ ψ) := by
      have e2 : ((W₁ * refl E * W₁ᴴ * refl E) ^ j * W₁ * E) *ᵥ (Eᴴ *ᵥ ψ) =
          (W₁ * refl E * W₁ᴴ * refl E) ^ j *ᵥ (W₁ *ᵥ ψ) := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hψ2]
      have e3 : (U₀ * E) *ᵥ (Eᴴ *ᵥ ψ) = U₀ *ᵥ ψ := by rw [← mulVec_mulVec, hψ2]
      rw [sub_mulVec, ← hUE, smul_mulVec, e2, e3, Matrix.mul_smul, Matrix.mul_one, smul_mulVec,
        ← mulVec_mulVec, (hrounds j (hyb hW₁s hψy)).1]
    rw [e1]
    refine (vnorm_mulVec_le _ _).trans (mul_le_mul hamp ?_ (vnorm_nonneg _) (by
      have := (norm_nonneg _).trans hδ; positivity))
    refine (vnorm_mulVec_le _ _).trans (mul_le_of_le_one_left (vnorm_nonneg _) ?_)
    rw [Matrix.l2_opNorm_conjTranspose]
    exact norm_isometry_le hEE

end Exec

/-- A positive factor changes the scale. -/
theorem BoxBlock.smul_pos {L q : ℕ} [NeZero L] [NeZero q] {a b : ZMod L} {N d₁ : ℕ} {α : ℝ}
    {Λ A : Finset (Site L)} {M : Op (Site L) q} (h : BoxBlock a b N d₁ α Λ A M) {c : ℝ} (hc : 0 < c) :
    BoxBlock a b N d₁ (c * α) Λ A ((c : ℂ) • M) := by
  obtain ⟨hα, hA, hΛ, W, hWd, hWs, hW⟩ := h
  refine ⟨mul_pos hc hα, hA, hΛ, W, hWd, hWs, ?_⟩
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [hW, Matrix.smul_mul, smul_smul, Complex.ofReal_mul, mul_inv, mul_comm (c : ℂ)⁻¹, mul_assoc,
    inv_mul_cancel₀ hc', mul_one]

/-- The depth of the amplified program is linear in the side of the box and in `d s`. -/
theorem ExecGeometry.phase_depth_le {α : ℝ} (hα : α ≤ 4) {c X s d g : ℕ} (hs : 0 < s) :
    amplifyDepth α (execDepth c (2 * X + 1) s d d) (g * (2 * X + 1)) ≤
      (1100 + 16 * g) * ((c + 1) * (X + 1 + d * s)) := by
  have hj : ⌈α⌉₊ ≤ 4 := Nat.ceil_le.mpr (by exact_mod_cast hα)
  have h1 : amplifyDepth α (execDepth c (2 * X + 1) s d d) (g * (2 * X + 1)) ≤
      9 * (execDepth c (2 * X + 1) s d d + 1) + 8 * (g * (2 * X + 1)) + 1 := by
    unfold amplifyDepth
    gcongr <;> omega
  refine h1.trans ?_
  unfold execDepth
  have h2 : (12 * c + 48) * (2 * X + 1) ≤ 96 * ((c + 1) * (X + 1)) := by nlinarith
  have h3 : (c * d + 2 * d) * (8 * s + 2) ≤ 20 * ((c + 1) * (d * s)) := by
    calc (c * d + 2 * d) * (8 * s + 2) ≤ (2 * ((c + 1) * d)) * (10 * s) :=
          Nat.mul_le_mul (by nlinarith) (by omega)
      _ = _ := by ring
  have h4 : g * (2 * X + 1) ≤ 2 * (g * ((c + 1) * (X + 1))) := by
    have : 2 * X + 1 ≤ 2 * ((c + 1) * (X + 1)) := by nlinarith
    calc g * (2 * X + 1) ≤ g * (2 * ((c + 1) * (X + 1))) := Nat.mul_le_mul_left g this
      _ = _ := by ring
  have h5 : 1 ≤ (c + 1) * (X + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h6 : (1100 + 16 * g) * ((c + 1) * (X + 1 + d * s)) = 1100 * ((c + 1) * (X + 1)) +
      1100 * ((c + 1) * (d * s)) + 16 * (g * ((c + 1) * (X + 1))) + 16 * (g * ((c + 1) * (d * s))) := by ring
  rw [h6]
  have h7 : 0 ≤ g * ((c + 1) * (d * s)) := Nat.zero_le _
  omega

/-- **Circuits for the phases from programs (hypothesis H1).** Suppose that for every site `x` and every `z`
on the unit circle a program on the ball of radius `Xd` about `x`, multiplied by `α ≤ 4`, is within `δ ≤ 1/4`
of the phase `1 + (z - 1) P` about the kernel projection `P` of the rows near `x`. All programs have the same
bounds `c`, `R`, `s`, `d`, `T`. Then the phases have circuits with `T + 2` borrowed sites, the error `11 δ`,
and the depth `C (c + 1) (Xw + 1 + d s)`. The constant `C` depends only on `q`. The squares about `x` have the
side `2 Xw + 1 ≤ L`. -/
theorem phaseCircuits_of_programs (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C : ℕ, ∀ {L : ℕ} [NeZero L]
    {w : Word (Site L) q} {l : List (Gate (Site L) q)} {X₁ Xd Xw X₂ c R s d T D : ℕ} {α δ : ℝ},
    0 < α → α ≤ 4 → δ ≤ 1 / 4 → Xd ≤ Xw → 2 * Xw ≤ X₂ → 2 * Xw + 1 ≤ L → 0 < s → s ≤ 2 * Xw + 1 →
    R ≤ ((2 * Xw + 1) / s) ^ 2 →
    (∀ x : Site L, SupportedOn (nbhd {x} Xd) (rowProj (gateRow l w) (nbhd {x} X₁))) →
    (∀ (x : Site L) (z : ℂ), ‖z‖ = 1 → ∃ P : RegionProgram L q (nbhd {x} Xd) c R s d T,
      ‖(α : ℂ) • P.op - phase (rowProj (gateRow l w) (nbhd {x} X₁)) z‖ ≤ δ) →
    C * ((c + 1) * (Xw + 1 + d * s)) ≤ D → PhaseCircuits w X₁ Xd Xw X₂ (T + 2) D (11 * δ) l := by
  classical
  refine ⟨1100 + 16 * ctlConst q, ?_⟩
  intro L _ w l X₁ Xd Xw X₂ c R s d T D α δ hα hα4 hδ hdw hwX hL hs hsn hR hsupp hprog hD x z hz A hAT hAw hdA
  obtain ⟨a, b, h1, h2⟩ := exists_box_around x Xw
  -- two of the blank sites are used by the amplification
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy⟩ := one_lt_card.mp (by omega : 1 < #A)
  set A₀ : Finset (Site L) := A \ {x₀, y₀} with hA₀
  have hpair : ({x₀, y₀} : Finset (Site L)) ⊆ A := insert_subset hx₀ (singleton_subset_iff.mpr hy₀)
  have hA₀T : #A₀ = T := by rw [hA₀, card_sdiff_of_subset hpair, card_pair hxy, hAT]; omega
  have hA₀A : A₀ ⊆ A := sdiff_subset
  have hx₀' : x₀ ∉ A₀ := fun h => (mem_sdiff.mp h).2 (by simp)
  have hy₀' : y₀ ∉ A₀ := fun h => (mem_sdiff.mp h).2 (by simp)
  have hdA₀ : Disjoint (nbhd {x} Xd) A₀ := disjoint_of_subset_right hA₀A hdA
  have hAbox : A ⊆ box a b (2 * Xw + 1) (2 * Xw + 1) := hAw.trans h1
  have hZbox : nbhd {x} Xd ⊆ box a b (2 * Xw + 1) (2 * Xw + 1) := (nbhd_mono Subset.rfl hdw).trans h1
  obtain ⟨P, hP⟩ := hprog x z hz
  have hB := (P.boxBlock hL hs hsn hR hZbox (hA₀A.trans hAbox) hdA₀ hA₀T.ge).smul_pos hα
  rw [mul_one] at hB
  have hΛ : (nbhd {x} Xd ∪ A₀) \ A₀ = nbhd {x} Xd := union_sdiff_cancel_right hdA₀
  have hop : SupportedOn (nbhd {x} Xd) P.op := P.supportedOn_op
  have hU₀ := phase_mem_unitary (rowProj_isProj (gateRow l w) (nbhd {x} X₁)) hz
  obtain ⟨U, hU, -, hUψ⟩ := hB.amplify hq hL (hAbox hx₀) (hAbox hy₀)
    (fun h => (mem_union.mp h).elim (fun h => disjoint_left.mp hdA h hx₀) hx₀')
    (fun h => (mem_union.mp h).elim (fun h => disjoint_left.mp hdA h hy₀) hy₀') hxy
    (by rw [hΛ]; exact hop.smul _) hU₀ (by rw [hΛ]; exact supportedOn_phase (hsupp x) z) hP hδ
  refine ⟨U, (hU.mono_region (h2.trans (nbhd_mono Subset.rfl hwX))).mono_depth
    ((ExecGeometry.phase_depth_le hα4 hs).trans hD), fun ψ hψ => hUψ ψ fun v hv y hy => hψ v hv y ?_⟩
  rcases mem_insert.mp hy with rfl | hy
  · exact hx₀
  rcases mem_insert.mp hy with rfl | hy
  · exact hy₀
  · exact hA₀A hy

end GibbsDepth
