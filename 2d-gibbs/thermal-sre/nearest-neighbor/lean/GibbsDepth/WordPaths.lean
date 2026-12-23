import GibbsDepth.SparseCalculus

/-!
# Path sums of configurations

A sum over configurations `∑' x, c x • w x` is a path sum of `SparseExpansion.lean` if every configuration
`x` is written as a path `recs x` of records such that the word of the path is the operator `w x`, the
weighted coefficient `ζ ^ |recs x| * coef (recs x)` is `c x`, and every path with a nonzero coefficient and a
nonzero word is the path of exactly one configuration. Only the absolute convergence of the sum over the
configurations is needed; the path sum need not be `Bounded`.

* `hasSum_term_of_configs`, `total_eq_tsum_of_configs`, `summable_norm_term_of_configs`: all paths, the
  empty one included. `word_eq_of_perm` computes the word of a path from a sorted arrangement.
* `sum_eq_tsum_of_configs`, `sum_eq_zero_of_configs`: the nonempty paths, `PathSum.sum`.
* `sum_only_eq_tsum_of_configs`, `sum_only_eq_zero_of_configs`: the paths of one label, `PathSum.only`, as in
  the fields `value` and `rest` of `Expansion`.
* `norm_tsum_subtype_sub_le`, `norm_sum_only_sub_le_of_configs`: configurations that are dropped (for example
  because their numbers do not fit into the digits of a record) cost at most their total weight.
* `sum_only_encode_eq_tsum_of_configs`, `sum_only_encode_eq_zero_of_configs`,
  `norm_sum_only_encode_sub_le_of_configs`: the same for abstract records encoded into strings of digits
  (`PathSum.encode`), with all hypotheses on the abstract records.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

namespace WordPaths

open PathSum

/-! ### All paths -/

section Configs
variable {R V X : Type*} {q : ℕ} [Fintype V] [DecidableEq V] [LinearOrder R] {P : PathSum R V q} {ζ : ℝ}
  {c : X → ℂ} {w : X → Op V q} {recs : X → List R}

/-- The word of a path is the product of the operations in any sorted arrangement of its records. -/
theorem word_eq_of_perm {l m : List R} (h : l.Perm m) (hm : m.Pairwise (· ≤ ·)) :
    P.word l = (m.map P.op).prod := by
  rw [word, List.Perm.eq_of_pairwise' (List.pairwise_insertionSort (· ≤ ·) l) hm
    ((List.perm_insertionSort (· ≤ ·) l).trans h)]

/-- The term of the path of a configuration. -/
theorem term_recs (hword : ∀ x, P.word (recs x) = w x)
    (hcoef : ∀ x, (ζ : ℂ) ^ (recs x).length * P.coef (recs x) = c x) (x : X) :
    P.term P.word ζ (recs x) = c x • w x := by
  rw [term, hcoef, hword]

omit [LinearOrder R] in
theorem summable_smul (hs : Summable fun x => ‖c x‖ * ‖w x‖) : Summable fun x => c x • w x :=
  Summable.of_norm (hs.congr fun x => (norm_smul (c x) (w x)).symm)

theorem term_ne_zero {l : List R} (h : P.term P.word ζ l ≠ 0) : P.coef l ≠ 0 ∧ P.word l ≠ 0 :=
  ⟨fun h' => h (by simp [term, h']), fun h' => h (by simp [term, h'])⟩

/-- **A sum over configurations as a path sum**, all paths including the empty one. -/
theorem hasSum_term_of_configs (hword : ∀ x, P.word (recs x) = w x)
    (hcoef : ∀ x, (ζ : ℂ) ^ (recs x).length * P.coef (recs x) = c x)
    (hinj : ∀ x y, recs x = recs y → c x • w x ≠ 0 → x = y)
    (hsurj : ∀ l, P.coef l ≠ 0 → P.word l ≠ 0 → ∃ x, recs x = l)
    (hs : Summable fun x => ‖c x‖ * ‖w x‖) :
    HasSum (P.term P.word ζ) (∑' x, c x • w x) := by
  refine (hasSum_iff_hasSum_of_ne_zero_bij (g := fun x => c x • w x) (fun x => recs x.1)
    (fun x y h => Subtype.ext (hinj x.1 y.1 h x.2)) (fun l hl => ?_)
    (fun x => term_recs hword hcoef x.1)).mpr (summable_smul hs).hasSum
  obtain ⟨h₁, h₂⟩ := term_ne_zero hl
  obtain ⟨x, rfl⟩ := hsurj l h₁ h₂
  exact ⟨⟨x, by rw [Function.mem_support, ← term_recs hword hcoef x]; exact hl⟩, rfl⟩

theorem total_eq_tsum_of_configs (hword : ∀ x, P.word (recs x) = w x)
    (hcoef : ∀ x, (ζ : ℂ) ^ (recs x).length * P.coef (recs x) = c x)
    (hinj : ∀ x y, recs x = recs y → c x • w x ≠ 0 → x = y)
    (hsurj : ∀ l, P.coef l ≠ 0 → P.word l ≠ 0 → ∃ x, recs x = l)
    (hs : Summable fun x => ‖c x‖ * ‖w x‖) :
    P.total ζ = ∑' x, c x • w x :=
  (hasSum_term_of_configs hword hcoef hinj hsurj hs).tsum_eq

/-- The path sum converges absolutely. -/
theorem summable_norm_term_of_configs (hword : ∀ x, P.word (recs x) = w x)
    (hcoef : ∀ x, (ζ : ℂ) ^ (recs x).length * P.coef (recs x) = c x)
    (hinj : ∀ x y, recs x = recs y → c x • w x ≠ 0 → x = y)
    (hsurj : ∀ l, P.coef l ≠ 0 → P.word l ≠ 0 → ∃ x, recs x = l)
    (hs : Summable fun x => ‖c x‖ * ‖w x‖) :
    Summable fun l => ‖P.term P.word ζ l‖ := by
  have hs' : Summable fun x => ‖c x • w x‖ := hs.congr fun x => (norm_smul (c x) (w x)).symm
  refine ((hasSum_iff_hasSum_of_ne_zero_bij (f := fun l => ‖P.term P.word ζ l‖)
    (g := fun x => ‖c x • w x‖) (fun x => recs x.1)
    (fun x y h => Subtype.ext (hinj x.1 y.1 h (norm_ne_zero_iff.mp x.2))) (fun l hl => ?_)
    (fun x => by simp only [term_recs hword hcoef x.1])).mpr hs'.hasSum).summable
  have hl' : P.term P.word ζ l ≠ 0 := norm_ne_zero_iff.mp hl
  obtain ⟨h₁, h₂⟩ := term_ne_zero hl'
  obtain ⟨x, rfl⟩ := hsurj l h₁ h₂
  refine ⟨⟨x, ?_⟩, rfl⟩
  rw [Function.mem_support, ← term_recs hword hcoef x]
  exact hl

end Configs

/-! ### Nonempty paths -/

section Nonempty
variable {R V X : Type*} {q : ℕ} [Fintype V] [DecidableEq V] [LinearOrder R] [Fintype R]
  {P : PathSum R V q} {ζ : ℝ} {c : X → ℂ} {w : X → Op V q} {recs : X → List R}

/-- **A sum over configurations as a path sum**, the nonempty paths: `PathSum.sum`. -/
theorem sum_eq_tsum_of_configs (hword : ∀ x, P.word (recs x) = w x)
    (hcoef : ∀ x, (ζ : ℂ) ^ (recs x).length * P.coef (recs x) = c x)
    (hinj : ∀ x y, recs x = recs y → c x • w x ≠ 0 → x = y) (hne : ∀ x, recs x ≠ [])
    (hsurj : ∀ l, l ≠ [] → P.coef l ≠ 0 → P.word l ≠ 0 → ∃ x, recs x = l)
    (hs : Summable fun x => ‖c x‖ * ‖w x‖) :
    P.sum ζ = ∑' x, c x • w x := by
  set A := ∑' x, c x • w x
  let F : List R → Op V q := fun l => if l = [] then 0 else P.term P.word ζ l
  have hF : HasSum F A := by
    refine (hasSum_iff_hasSum_of_ne_zero_bij (g := fun x => c x • w x) (fun x => recs x.1)
      (fun x y h => Subtype.ext (hinj x.1 y.1 h x.2)) (fun l hl => ?_) (fun x => ?_)).mpr
      (summable_smul hs).hasSum
    · have hl₁ : l ≠ [] := fun h => hl (by simp [F, h])
      have hl₂ : P.term P.word ζ l ≠ 0 := fun h => hl (by simp [F, hl₁, h])
      obtain ⟨h₁, h₂⟩ := term_ne_zero hl₂
      obtain ⟨x, rfl⟩ := hsurj l hl₁ h₁ h₂
      exact ⟨⟨x, by rw [Function.mem_support, ← term_recs hword hcoef x]; exact hl₂⟩, rfl⟩
    · change (if recs x.1 = [] then 0 else P.term P.word ζ (recs x.1)) = c x.1 • w x.1
      rw [if_neg (hne x.1), term_recs hword hcoef x.1]
  have h₁ : HasSum (F ∘ List.equivSigmaTuple.symm) A := (List.equivSigmaTuple.symm.hasSum_iff).mpr hF
  have h₂ : HasSum (fun n : ℕ => ∑ v : Fin n → R, F (List.ofFn v)) A :=
    h₁.sigma fun n => hasSum_fintype (fun v : Fin n → R => F (List.ofFn v))
  have h₃ : (∑ i ∈ range 1, ∑ v : Fin i → R, F (List.ofFn v)) = 0 := by
    rw [sum_range_one, Fintype.sum_unique]
    simp [F]
  have h₄ := (hasSum_nat_add_iff' 1).mpr h₂
  rw [h₃, sub_zero] at h₄
  have h₅ : ∀ n : ℕ,
      ∑ v : Fin (n + 1) → R, F (List.ofFn v) = (ζ : ℂ) ^ (n + 1) • P.part (n + 1) := by
    intro n
    rw [PathSum.part, smul_sum]
    refine sum_congr rfl fun v _ => ?_
    have hv : List.ofFn v ≠ [] := by simp
    simp only [F, if_neg hv, term, List.length_ofFn, smul_smul]
  simp only [h₅] at h₄
  exact h₄.tsum_eq

/-- A path sum without nonempty paths with nonzero coefficients and words. -/
theorem sum_eq_zero_of_configs (h : ∀ l, l ≠ [] → P.coef l ≠ 0 → P.word l ≠ 0 → False) :
    P.sum ζ = 0 := by
  have h₁ := sum_eq_tsum_of_configs (P := P) (ζ := ζ) (c := fun x : Empty => 0) (w := fun _ => 0)
    (recs := fun x => x.elim) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim)
    (fun l hl h₁ h₂ => (h l hl h₁ h₂).elim) (by simp)
  rw [h₁, tsum_empty]

end Nonempty

/-! ### The paths of one label -/

section Labels
variable {R V X I : Type*} {q : ℕ} [Fintype V] [DecidableEq V] [LinearOrder R] [Fintype R]
  [DecidableEq I] {P : PathSum R V q} {ζ : ℝ} {c : X → ℂ} {w : X → Op V q} {recs : X → List R}
  {gid : R → I}

/-- **The sum over the configurations of one label**, as in the field `value` of `Expansion`. -/
theorem sum_only_eq_tsum_of_configs (hsame : ∀ r s, gid r ≠ gid s → P.nxt r s = 0) (γ : I)
    (hlab : ∀ x, ∀ r ∈ recs x, gid r = γ) (hword : ∀ x, P.word (recs x) = w x)
    (hcoef : ∀ x, (ζ : ℂ) ^ (recs x).length * P.coef (recs x) = c x)
    (hinj : ∀ x y, recs x = recs y → c x • w x ≠ 0 → x = y) (hne : ∀ x, recs x ≠ [])
    (hsurj : ∀ l, l ≠ [] → (∀ r ∈ l, gid r = γ) → P.coef l ≠ 0 → P.word l ≠ 0 →
      ∃ x, recs x = l)
    (hs : Summable fun x => ‖c x‖ * ‖w x‖) :
    (P.only gid γ).sum ζ = ∑' x, c x • w x := by
  refine sum_eq_tsum_of_configs (P := P.only gid γ) hword (fun x => ?_) hinj hne
    (fun l hl h₁ h₂ => ?_) hs
  · rw [only_coef hsame, if_pos (hlab x)]
    exact hcoef x
  · rw [only_coef hsame] at h₁
    split_ifs at h₁ with h
    · exact hsurj l hl h h₁ h₂
    · exact absurd rfl h₁

/-- **Labels without configurations**, as in the field `rest` of `Expansion`. -/
theorem sum_only_eq_zero_of_configs (hsame : ∀ r s, gid r ≠ gid s → P.nxt r s = 0) (γ : I)
    (h : ∀ l, l ≠ [] → (∀ r ∈ l, gid r = γ) → P.coef l ≠ 0 → P.word l ≠ 0 → False) :
    (P.only gid γ).sum ζ = 0 := by
  refine sum_eq_zero_of_configs fun l hl h₁ h₂ => ?_
  rw [only_coef hsame] at h₁
  split_ifs at h₁ with h'
  · exact h l hl h' h₁ h₂
  · exact h₁ rfl

end Labels

/-! ### Dropped configurations -/

section Dropped
variable {V X : Type*} {q : ℕ} [Fintype V] [DecidableEq V]

/-- The configurations outside `s` cost at most their total weight. -/
theorem norm_tsum_subtype_sub_le {g : X → Op V q} (hs : Summable fun x => ‖g x‖) (s : Set X) :
    ‖(∑' x : s, g x) - ∑' x, g x‖ ≤ ∑' x : ↑sᶜ, ‖g x‖ := by
  rw [← hs.of_norm.tsum_subtype_add_tsum_subtype_compl s, sub_add_cancel_left, norm_neg]
  exact norm_tsum_le_tsum_norm (hs.subtype sᶜ)

variable {R I : Type*} [LinearOrder R] [Fintype R] [DecidableEq I] {P : PathSum R V q} {ζ : ℝ}
  {c : X → ℂ} {w : X → Op V q} {recs : X → List R} {gid : R → I}

/-- **The sum over the kept configurations of one label.** The configurations that are not kept have no
path; they cost at most their total weight. -/
theorem norm_sum_only_sub_le_of_configs (hsame : ∀ r s, gid r ≠ gid s → P.nxt r s = 0) (γ : I)
    (keep : X → Prop) (hlab : ∀ x, keep x → ∀ r ∈ recs x, gid r = γ)
    (hword : ∀ x, keep x → P.word (recs x) = w x)
    (hcoef : ∀ x, keep x → (ζ : ℂ) ^ (recs x).length * P.coef (recs x) = c x)
    (hinj : ∀ x y, keep x → keep y → recs x = recs y → c x • w x ≠ 0 → x = y)
    (hne : ∀ x, keep x → recs x ≠ [])
    (hsurj : ∀ l, l ≠ [] → (∀ r ∈ l, gid r = γ) → P.coef l ≠ 0 → P.word l ≠ 0 →
      ∃ x, keep x ∧ recs x = l)
    (hs : Summable fun x => ‖c x‖ * ‖w x‖) :
    ‖(P.only gid γ).sum ζ - ∑' x, c x • w x‖ ≤
      ∑' x : {x // ¬ keep x}, ‖c x‖ * ‖w x‖ := by
  have hs' : Summable fun x => ‖c x • w x‖ := hs.congr fun x => (norm_smul (c x) (w x)).symm
  have h₁ := sum_only_eq_tsum_of_configs (X := {x // keep x}) (c := fun x => c x.1)
    (w := fun x => w x.1) (recs := fun x => recs x.1) hsame γ (fun x => hlab x.1 x.2)
    (fun x => hword x.1 x.2) (fun x => hcoef x.1 x.2)
    (fun x y h h' => Subtype.ext (hinj x.1 y.1 x.2 y.2 h h')) (fun x => hne x.1 x.2)
    (fun l hl h₁ h₂ h₃ => by
      obtain ⟨x, hx, rfl⟩ := hsurj l hl h₁ h₂ h₃
      exact ⟨⟨x, hx⟩, rfl⟩) (hs.subtype {x | keep x})
  rw [h₁]
  refine (norm_tsum_subtype_sub_le hs' {x | keep x}).trans (le_of_eq ?_)
  refine tsum_congr fun x => ?_
  exact norm_smul (c x.1) (w x.1)

end Dropped

/-! ### Abstract records encoded into strings -/

section Encode
variable {R V X I : Type*} {q b : ℕ} [Fintype V] [DecidableEq V] [LinearOrder R] [DecidableEq I]
  {P : PathSum R V q} {φ : R ↪o Rec b q} {ζ : ℝ} {c : X → ℂ} {w : X → Op V q}
  {recs : X → List R}
  {gid : Rec b q → I}

omit [DecidableEq I] in
theorem encode_word_map (l : List R) : (P.encode φ).word (l.map φ) = P.word l :=
  P.word_map φ.strictMono (P.encode φ) fun r _ => encode_op P φ r

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem encode_coef_map (l : List R) : (P.encode φ).coef (l.map φ) = P.coef l :=
  coef_map P φ (P.encode φ) (encode_ini P φ) (encode_nxt P φ) (encode_fin P φ) l

omit [DecidableEq I] in
/-- A path of strings with a nonzero word consists of encoded records. -/
theorem exists_map_of_word_ne_zero {l : List (Rec b q)} (h : (P.encode φ).word l ≠ 0) :
    ∃ l' : List R, l'.map φ = l := by
  have h₁ : l ∈ Set.range (List.map φ) := by
    rw [Set.range_list_map]
    intro ρ hρ
    by_contra h₂
    exact h ((P.encode φ).word_eq_zero hρ (encode_op_eq_zero P φ fun r hr => h₂ ⟨r, hr⟩))
  exact h₁

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem encode_hsame (hsame : ∀ r s, gid (φ r) ≠ gid (φ s) → P.nxt r s = 0) :
    ∀ ρ σ, gid ρ ≠ gid σ → (P.encode φ).nxt ρ σ = 0 := by
  intro ρ σ hρσ
  by_cases h : (∃ r, φ r = ρ) ∧ ∃ s, φ s = σ
  · obtain ⟨⟨r, rfl⟩, ⟨s, rfl⟩⟩ := h
    rw [encode_nxt]
    exact hsame r s hρσ
  · exact encode_nxt_eq_zero P φ h

/-- **The sum over the configurations of one label, for encoded records.** All hypotheses are on the
abstract records; the labels are read from the strings. -/
theorem sum_only_encode_eq_tsum_of_configs (hsame : ∀ r s, gid (φ r) ≠ gid (φ s) → P.nxt r s = 0)
    (γ : I)
    (hlab : ∀ x, ∀ r ∈ recs x, gid (φ r) = γ) (hword : ∀ x, P.word (recs x) = w x)
    (hcoef : ∀ x, (ζ : ℂ) ^ (recs x).length * P.coef (recs x) = c x)
    (hinj : ∀ x y, recs x = recs y → c x • w x ≠ 0 → x = y) (hne : ∀ x, recs x ≠ [])
    (hsurj : ∀ l, l ≠ [] → (∀ r ∈ l, gid (φ r) = γ) → P.coef l ≠ 0 → P.word l ≠ 0 →
      ∃ x, recs x = l)
    (hs : Summable fun x => ‖c x‖ * ‖w x‖) :
    ((P.encode φ).only gid γ).sum ζ = ∑' x, c x • w x := by
  refine sum_only_eq_tsum_of_configs (recs := fun x => (recs x).map φ) (encode_hsame hsame) γ
    (fun x ρ hρ => ?_) (fun x => (encode_word_map (recs x)).trans (hword x))
    (fun x => by rw [List.length_map, encode_coef_map]; exact hcoef x)
    (fun x y h => hinj x y ((List.map_injective_iff.mpr φ.injective) h))
    (fun x => by simpa using hne x) (fun l hl h₁ h₂ h₃ => ?_) hs
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hρ
    exact hlab x r hr
  · obtain ⟨l', rfl⟩ := exists_map_of_word_ne_zero h₃
    rw [encode_coef_map] at h₂
    rw [encode_word_map] at h₃
    obtain ⟨x, hx⟩ := hsurj l' (by simpa using hl) (fun r hr => h₁ (φ r) (List.mem_map_of_mem hr))
      h₂ h₃
    exact ⟨x, congrArg (List.map φ) hx⟩

/-- **Labels without configurations, for encoded records.** -/
theorem sum_only_encode_eq_zero_of_configs (hsame : ∀ r s, gid (φ r) ≠ gid (φ s) → P.nxt r s = 0)
    (γ : I)
    (h : ∀ l, l ≠ [] → (∀ r ∈ l, gid (φ r) = γ) → P.coef l ≠ 0 → P.word l ≠ 0 → False) :
    ((P.encode φ).only gid γ).sum ζ = 0 := by
  refine sum_only_eq_zero_of_configs (encode_hsame hsame) γ fun l hl h₁ h₂ h₃ => ?_
  obtain ⟨l', rfl⟩ := exists_map_of_word_ne_zero h₃
  rw [encode_coef_map] at h₂
  rw [encode_word_map] at h₃
  exact h l' (by simpa using hl) (fun r hr => h₁ (φ r) (List.mem_map_of_mem hr)) h₂ h₃

/-- **The sum over the kept configurations of one label, for encoded records.** -/
theorem norm_sum_only_encode_sub_le_of_configs
    (hsame : ∀ r s, gid (φ r) ≠ gid (φ s) → P.nxt r s = 0) (γ : I) (keep : X → Prop)
    (hlab : ∀ x, keep x → ∀ r ∈ recs x, gid (φ r) = γ)
    (hword : ∀ x, keep x → P.word (recs x) = w x)
    (hcoef : ∀ x, keep x → (ζ : ℂ) ^ (recs x).length * P.coef (recs x) = c x)
    (hinj : ∀ x y, keep x → keep y → recs x = recs y → c x • w x ≠ 0 → x = y)
    (hne : ∀ x, keep x → recs x ≠ [])
    (hsurj : ∀ l, l ≠ [] → (∀ r ∈ l, gid (φ r) = γ) → P.coef l ≠ 0 → P.word l ≠ 0 →
      ∃ x, keep x ∧ recs x = l)
    (hs : Summable fun x => ‖c x‖ * ‖w x‖) :
    ‖((P.encode φ).only gid γ).sum ζ - ∑' x, c x • w x‖ ≤
      ∑' x : {x // ¬ keep x}, ‖c x‖ * ‖w x‖ := by
  refine norm_sum_only_sub_le_of_configs (recs := fun x => (recs x).map φ) (encode_hsame hsame) γ
    keep
    (fun x hx ρ hρ => ?_) (fun x hx => (encode_word_map (recs x)).trans (hword x hx))
    (fun x hx => by rw [List.length_map, encode_coef_map]; exact hcoef x hx)
    (fun x y hx hy h => hinj x y hx hy ((List.map_injective_iff.mpr φ.injective) h))
    (fun x hx => by simpa using hne x hx) (fun l hl h₁ h₂ h₃ => ?_) hs
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hρ
    exact hlab x hx r hr
  · obtain ⟨l', rfl⟩ := exists_map_of_word_ne_zero h₃
    rw [encode_coef_map] at h₂
    rw [encode_word_map] at h₃
    obtain ⟨x, hx, hx'⟩ := hsurj l' (by simpa using hl)
      (fun r hr => h₁ (φ r) (List.mem_map_of_mem hr)) h₂ h₃
    exact ⟨x, hx, congrArg (List.map φ) hx'⟩

end Encode

end WordPaths

end GibbsDepth
