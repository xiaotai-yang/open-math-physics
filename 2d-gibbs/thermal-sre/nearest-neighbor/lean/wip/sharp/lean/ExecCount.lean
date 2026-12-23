import GibbsDepth.ExecSupport

/-!
# The executor: counting crossings and chunks

The window of a record crosses a wall for at most one translate per axis, since the walls are `D` apart
(`Setup.card_crosses_le`). Hence some translate has few crossing records, and `tr` finds one
(`Setup.shifts_mul_nCross_tr_le`). Every slot is an item of at most four cells, so there are few chunks
(`Setup.chunk_mul_nCutAll_le`). Both bounds together say that the exponent of the padding is exact
(`Setup.padExp_add`).
-/

noncomputable section
open Finset

namespace GibbsDepth
namespace Exec
namespace Setup
variable {L q a b S e : ℕ} [NeZero L] [NeZero q] (𝒟 : Setup L q a b S e) {n : ℕ}

/-- Along one axis, the window about a coordinate crosses a wall for at most one translate. -/
theorem crosses_axis_unique (hD : shifts S * stride S ≤ 𝒟.D) {u τ τ' : ℕ} (hτ : τ < shifts S)
    (hτ' : τ' < shifts S) (h : 𝒟.cellIdx τ (𝒟.lowEnd u) ≠ 𝒟.cellIdx τ (𝒟.highEnd u))
    (h' : 𝒟.cellIdx τ' (𝒟.lowEnd u) ≠ 𝒟.cellIdx τ' (𝒟.highEnd u)) : τ = τ' := by
  have key : ∀ τ τ', τ < τ' → τ' < shifts S → 𝒟.cellIdx τ (𝒟.lowEnd u) ≠ 𝒟.cellIdx τ (𝒟.highEnd u) →
      𝒟.cellIdx τ' (𝒟.lowEnd u) ≠ 𝒟.cellIdx τ' (𝒟.highEnd u) → False := by
    intro τ τ' hlt hτ' h h'
    have hs := mul_stride_le hD (hlt.trans hτ')
    have hs' := mul_stride_le hD hτ'
    rw [𝒟.cellIdx_lowEnd hs, 𝒟.cellIdx_highEnd hs] at h
    rw [𝒟.cellIdx_lowEnd hs', 𝒟.cellIdx_highEnd hs'] at h'
    obtain ⟨t, ht₁, ht₂, hw⟩ := Mesh.exists_wall (Ne.symm h)
    obtain ⟨t', ht₁', ht₂', hw'⟩ := Mesh.exists_wall (Ne.symm h')
    have hmul : τ * stride S + stride S ≤ τ' * stride S := by
      have := Nat.mul_le_mul_right (stride S) (show τ + 1 ≤ τ' by omega)
      rwa [add_mul, one_mul] at this
    have hM : τ' * stride S + stride S ≤ 𝒟.D := by
      have := Nat.mul_le_mul_right (stride S) (show τ' + 1 ≤ shifts S by omega)
      rw [add_mul, one_mul] at this
      omega
    have hst : stride S = 2 * S + 2 := rfl
    unfold wStart at ht₁ ht₂ ht₁' ht₂'
    have := Mesh.walls_far hw' hw (by omega)
    omega
  rcases lt_trichotomy τ τ' with hlt | heq | hgt
  · exact (key τ τ' hlt hτ' h h').elim
  · exact heq
  · exact (key τ' τ hgt hτ h' h).elim

/-- **A window crosses walls for at most two translates.** -/
theorem card_crosses_le (hD : shifts S * stride S ≤ 𝒟.D) (p : ℕ × ℕ) :
    #{τ ∈ range (shifts S) | 𝒟.Crosses τ p} ≤ 2 := by
  have h1 : {τ ∈ range (shifts S) | 𝒟.Crosses τ p} ⊆
      {τ ∈ range (shifts S) | 𝒟.cellIdx τ (𝒟.lowEnd p.1) ≠ 𝒟.cellIdx τ (𝒟.highEnd p.1)} ∪
        {τ ∈ range (shifts S) | 𝒟.cellIdx τ (𝒟.lowEnd p.2) ≠ 𝒟.cellIdx τ (𝒟.highEnd p.2)} := by
    intro τ hτ
    obtain ⟨hτ, hc⟩ := mem_filter.mp hτ
    rcases hc with hc | hc
    · exact mem_union_left _ (mem_filter.mpr ⟨hτ, hc⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hτ, hc⟩)
  have h2 : ∀ u, #{τ ∈ range (shifts S) | 𝒟.cellIdx τ (𝒟.lowEnd u) ≠ 𝒟.cellIdx τ (𝒟.highEnd u)} ≤ 1 :=
    fun u => card_le_one.mpr fun τ hτ τ' hτ' => by
      obtain ⟨hτ, hc⟩ := mem_filter.mp hτ
      obtain ⟨hτ', hc'⟩ := mem_filter.mp hτ'
      exact 𝒟.crosses_axis_unique hD (mem_range.mp hτ) (mem_range.mp hτ') hc hc'
  calc _ ≤ _ := card_le_card h1
    _ ≤ _ := card_union_le _ _
    _ ≤ 1 + 1 := add_le_add (h2 _) (h2 _)

/-- All translates together have at most `2 n` crossing slots. -/
theorem sum_nCross_le (hD : shifts S * stride S ≤ 𝒟.D) (s : Fin n → Slot b S q) :
    ∑ τ ∈ range (shifts S), 𝒟.nCross τ s ≤ 2 * n := by
  unfold nCross
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  calc _ ≤ ∑ _i : Fin n, 2 := sum_le_sum fun i _ => by
        have := 𝒟.card_crosses_le hD (𝒟.pos (s i))
        rwa [card_eq_sum_ones, sum_filter] at this
    _ = 2 * n := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Some translate has at most the fraction `2 / shifts S` of crossing slots. -/
theorem exists_translate (hD : shifts S * stride S ≤ 𝒟.D) (s : Fin n → Slot b S q) :
    ∃ τ ∈ List.range (shifts S), shifts S * 𝒟.nCross τ s ≤ 2 * n := by
  by_contra hc
  push Not at hc
  have h1 := 𝒟.sum_nCross_le hD s
  have h2 : ∑ τ ∈ range (shifts S), 2 * n < ∑ τ ∈ range (shifts S), shifts S * 𝒟.nCross τ s :=
    sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (one_le_shifts S)⟩ fun τ hτ =>
      hc τ (List.mem_range.mpr (mem_range.mp hτ))
  rw [sum_const, card_range, smul_eq_mul, ← mul_sum] at h2
  have := Nat.mul_le_mul_left (shifts S) h1
  linarith

/-- **The translate of the slots has at most the fraction `2 / shifts S` of crossing slots.** -/
theorem shifts_mul_nCross_tr_le (hD : shifts S * stride S ≤ 𝒟.D) (s : Fin n → Slot b S q) :
    shifts S * 𝒟.nCross (𝒟.tr s) s ≤ 2 * n := by
  obtain ⟨τ, hτ, h⟩ := 𝒟.exists_translate hD s
  unfold tr
  have hs : ((List.range (shifts S)).find? fun τ => decide (shifts S * 𝒟.nCross τ s ≤ 2 * n)).isSome :=
    List.find?_isSome.mpr ⟨τ, hτ, by simpa using h⟩
  obtain ⟨τ₀, h0⟩ := Option.isSome_iff_exists.mp hs
  rw [h0, Option.getD_some]
  simpa using List.find?_some h0

theorem winCard_mul_nCross_tr_le (hD : shifts S * stride S ≤ 𝒟.D) (s : Fin n → Slot b S q) :
    2 * winCard S * 𝒟.nCross (𝒟.tr s) s ≤ n := by
  have := 𝒟.shifts_mul_nCross_tr_le hD s
  unfold shifts at this
  nlinarith

/-! ### Chunks -/

theorem card_touched_le (τ : ℕ) (p : ℕ × ℕ) : #(𝒟.touched τ p) ≤ 4 := by
  unfold touched
  rw [card_product]
  have h1 := card_le_two (a := 𝒟.cellIdx τ (𝒟.lowEnd p.1)) (b := 𝒟.cellIdx τ (𝒟.highEnd p.1))
  have h2 := card_le_two (a := 𝒟.cellIdx τ (𝒟.lowEnd p.2)) (b := 𝒟.cellIdx τ (𝒟.highEnd p.2))
  nlinarith

theorem length_filter_ofFn {α : Type*} {m : ℕ} (F : Fin m → α) (p : α → Bool) :
    ((List.ofFn F).filter p).length = #{j | p (F j) = true} := by
  rw [List.ofFn_eq_map, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
  congr 1
  ext j
  simp

theorem card_filter_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (P : Fin m → Prop) [DecidablePred P] :
    #{j | P (σ j)} = #{i | P i} := by
  rw [← card_map σ.toEmbedding]
  congr 1
  ext i
  simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
  exact ⟨fun ⟨j, hj, h⟩ => h ▸ hj, fun h => ⟨σ.symm i, by simpa using h, by simp⟩⟩

theorem length_items (τ : ℕ) (c : ℕ × ℕ) (s : Fin n → Slot b S q) :
    (𝒟.items τ c s).length = #{i | c ∈ 𝒟.touched τ (𝒟.pos (s i))} := by
  unfold items srt
  rw [length_filter_ofFn]
  simp only [Function.comp_apply, decide_eq_true_eq]
  exact card_filter_perm (Tuple.sort fun i => recOf (s i)) fun i => c ∈ 𝒟.touched τ (𝒟.pos (s i))

/-- The cells that contain items. -/
theorem items_eq_nil {τ : ℕ} {c : ℕ × ℕ} (hc : c ∉ 𝒟.cells) (s : Fin n → Slot b S q) : 𝒟.items τ c s = [] :=
  List.filter_eq_nil_iff.mpr fun x _ => by
    simpa using fun h => hc (𝒟.mem_cells_of_mem_touched h)

/-- **Every slot is an item of at most four cells.** -/
theorem sum_length_items_le (τ : ℕ) (s : Fin n → Slot b S q) :
    ∑ c ∈ range 𝒟.nCells ×ˢ range 𝒟.nCells, (𝒟.items τ c s).length ≤ 4 * n := by
  simp only [𝒟.length_items, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  calc _ ≤ ∑ _i : Fin n, 4 := sum_le_sum fun i _ => by
        rw [← sum_filter, ← card_eq_sum_ones]
        exact (card_le_card fun c hc => (mem_filter.mp hc).2).trans (𝒟.card_touched_le τ _)
    _ = 4 * n := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- **There are few chunks.** -/
theorem chunk_mul_nCutAll_le (τ : ℕ) (s : Fin n → Slot b S q) : chunk 𝒟.D * 𝒟.nCutAll τ s ≤ 4 * n := by
  refine le_trans ?_ (𝒟.sum_length_items_le τ s)
  rw [nCutAll, mul_sum]
  refine sum_le_sum fun c _ => ?_
  unfold nCut
  rw [mul_comm]
  exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)

theorem cutExp_mul_nCutAll_le (τ : ℕ) (s : Fin n → Slot b S q) : cutExp 𝒟.D * 𝒟.nCutAll τ s ≤ n := by
  have := 𝒟.chunk_mul_nCutAll_le τ s
  unfold chunk at this
  unfold cutExp
  nlinarith

/-- **The padding is exact**: the exponents of all numbers add up to `2 n`. -/
theorem padExp_add (hD : shifts S * stride S ≤ 𝒟.D) (s : Fin n → Slot b S q) :
    𝒟.padExp (𝒟.tr s) s + 2 * winCard S * 𝒟.nCross (𝒟.tr s) s + cutExp 𝒟.D * 𝒟.nCutAll (𝒟.tr s) s = 2 * n := by
  have h1 := 𝒟.winCard_mul_nCross_tr_le hD s
  have h2 := 𝒟.cutExp_mul_nCutAll_le (𝒟.tr s) s
  unfold padExp
  omega

end Setup
end Exec
end GibbsDepth
