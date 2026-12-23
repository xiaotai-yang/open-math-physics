import GibbsDepth.ExecRegions

/-!
# The executor: the operator of the program

The key is an array of slots with flags. Its law is `slotLaw` with uniform slots. Averaged over the key, the product
of the operators of all regions is the sum over the paths (`Setup.sum_key_prod`): the region `(0, 0)` kills the keys
whose used slots are not the first ones, the used slots of the other keys are a path, and the sum over the labels is
the identity of `ExecIdentity.lean`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase

namespace Exec

/-! ### Keys whose used slots are the first ones -/

theorem filter_finRange_lt {m n : ℕ} (hn : n ≤ m) :
    (List.finRange m).filter (fun i : Fin m => decide ((i : ℕ) < n)) = (List.finRange m).take n := by
  conv_lhs => rw [← List.take_append_drop n (List.finRange m)]
  rw [List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simp only [List.getElem_drop, List.getElem_finRange, decide_eq_true_eq, not_lt]
    simp
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simp only [List.getElem_take, List.getElem_finRange, decide_eq_true_eq]
    simp only [List.length_take, List.length_finRange] at hj
    simp only [Fin.val_cast_of_lt, Fin.cast_mk]
    omega

section Keys
variable {m b S q : ℕ} [NeZero q]

theorem usedList_eq (hq : 2 ≤ q) {n : ℕ} (hn : n ≤ m) {κ : Word (KeyDigits m b S) q} (h : UsesFirst n κ) :
    usedList κ = (List.finRange m).take n := by
  unfold usedList
  rw [← filter_finRange_lt hn]
  refine List.filter_congr fun i _ => ?_
  rw [h i]
  by_cases hi : (i : ℕ) < n
  · simp [hi]
  · simp only [hi, if_false, decide_false, decide_eq_false_iff_not]
    exact (one_ne_zero_letter hq).symm

theorem nUsed_eq (hq : 2 ≤ q) {n : ℕ} (hn : n ≤ m) {κ : Word (KeyDigits m b S) q} (h : UsesFirst n κ) :
    nUsed κ = n := by
  rw [nUsed, usedList_eq hq hn h, List.length_take, List.length_finRange, min_eq_left hn]

theorem ofFn_usedSlots (hq : 2 ≤ q) {n : ℕ} (hn : n ≤ m) {κ : Word (KeyDigits m b S) q} (h : UsesFirst n κ) :
    List.ofFn (usedSlots κ) = (List.ofFn (slotRecord κ)).take n := by
  have e1 : List.ofFn (usedSlots κ) = (usedList κ).map (slotRecord κ) := by
    show List.ofFn (slotRecord κ ∘ (usedList κ).get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [e1, usedList_eq hq hn h, List.map_take, ← List.ofFn_eq_map]

end Keys

/-- A function of tuples is a function of the list of the tuple. -/
theorem eq_of_ofFn_eq {α β : Type*} (F : ∀ n : ℕ, (Fin n → α) → β) {n n' : ℕ} {s : Fin n → α}
    {s' : Fin n' → α} (h : List.ofFn s = List.ofFn s') : F n s = F n' s' := by
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.mp (List.ofFn_inj'.mp h)
  rw [eq_of_heq h']

/-- **Sums over slots** are sums over records and labels. -/
theorem sum_slots {b S q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M] {n : ℕ} (f : (Fin n → Slot b S q) → M) :
    ∑ x, f x = ∑ r : Fin n → Word (Fin b) q, ∑ l : Fin n → Word (Win S ⊕ Win S) q,
      f fun i => Setup.mkSlot (r i) (l i) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective
    (fun p : (Fin n → Word (Fin b) q) × (Fin n → Word (Win S ⊕ Win S) q) => fun i => Setup.mkSlot (p.1 i) (p.2 i))
    ⟨fun p p' hp => ?_, fun x => ?_⟩ _ _ fun p => rfl).symm
  · have h1 : ∀ i, Setup.mkSlot (p.1 i) (p.2 i) = Setup.mkSlot (p'.1 i) (p'.2 i) := fun i => congrFun hp i
    refine Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => funext fun j => ?_)
    · exact congrFun (h1 i) (.inl j)
    · exact congrFun (h1 i) (.inr j)
  · refine ⟨(fun i j => x i (.inl j), fun i j => x i (.inr j)), funext fun i => funext fun d => ?_⟩
    cases d <;> rfl

theorem real_smul_op {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (r : ℝ) (A : Op V q) :
    r • A = (r : ℂ) • A := by
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

namespace Setup
variable {L q a b S e : ℕ} [NeZero L] [NeZero q] (𝒟 : Setup L q a b S e)

theorem card_slotDigits : Fintype.card (SlotDigits b S) = b + 2 * winCard S := by
  simp only [SlotDigits, Win, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, winCard]
  ring

theorem nUsed_le {m : ℕ} (κ : Word (KeyDigits m b S) q) : nUsed κ ≤ m :=
  (List.length_filter_le _ _).trans (List.length_finRange).le

/-- **The sum over the paths of one length**: the paths of `n` slots with uniform records and labels, weighted
with the product of the operators of all regions. -/
theorem sum_slots_prod {T : ℕ} (hX : 𝒟.X.Small T S (digitBox q a 𝒟.o) (readSite 𝒟.o 𝒟.px 𝒟.py))
    (hD : shifts S * stride S ≤ 𝒟.D) (hJ : 𝒟.J ⊆ digitBox q a 𝒟.o) (hL : 2 * S + 1 ≤ L) {h : ℕ}
    {Rs : List (ℕ × ℕ)} (hR : 𝒟.Covers h Rs) (θ : ℝ) (n : ℕ) :
    ∑ x : Fin n → Slot b S q, (Rs.map fun ρ => 𝒟.regionOp θ h ρ x).prod =
      ((θ : ℂ) ^ n * (q : ℂ) ^ (2 * winCard S * n - 2 * n)) •
        𝒟.X.sepPart 𝒟.ep (q ^ e) (letterProj 𝒟.J 𝒟.w) n := by
  rw [sum_slots]
  simp only [𝒟.sum_labels_prod_regionOp hX hD hJ hL hR θ]
  rw [← Finset.smul_sum, PathSum.sepPart]
  congr 1

/-- **Averaged over the key, the product of the operators of all regions is the sum over the paths.** -/
theorem sum_key_prod (hq : 2 ≤ q) {T : ℕ} (hX : 𝒟.X.Small T S (digitBox q a 𝒟.o) (readSite 𝒟.o 𝒟.px 𝒟.py))
    (hD : shifts S * stride S ≤ 𝒟.D) (hJ : 𝒟.J ⊆ digitBox q a 𝒟.o) (hL : 2 * S + 1 ≤ L) {h : ℕ} (hh : 1 ≤ h)
    (θ lam : ℝ) {m : ℕ} (G : ∀ ρ : ℕ × ℕ, Word (KeyDigits m b S) q → Op (𝒟.base h ρ) q)
    (hG : ∀ ρ (κ : Word (KeyDigits m b S) q), (∀ i, κ (i, none) = 0 ∨ κ (i, none) = 1) →
      embed _ (G ρ κ) = if ρ = (0, 0) ∧ ¬ UsesFirst (nUsed κ) κ then 0 else 𝒟.regionOp θ h ρ (usedSlots κ)) :
    ∑ κ, ((slotLaw lam (fun _ : Word (SlotDigits b S) q => ((q : ℝ) ^ Fintype.card (SlotDigits b S))⁻¹) κ : ℝ) :
        ℂ) • ((𝒟.rounds h).flatten.map fun ρ => embed (𝒟.base h ρ) (G ρ κ)).prod =
      ((((1 + lam) ^ m)⁻¹ : ℝ) : ℂ) • 𝒟.X.run 𝒟.ep (q ^ e) (letterProj 𝒟.J 𝒟.w) (lam * θ / q ^ (b + 2)) m := by
  classical
  set p : Word (SlotDigits b S) q → ℝ := fun _ => ((q : ℝ) ^ Fintype.card (SlotDigits b S))⁻¹ with hp
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hp1 : ∑ r, p r = 1 := by
    rw [hp, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      mul_inv_cancel₀ (pow_ne_zero _ hq0.ne')]
  set Rs := (𝒟.rounds h).flatten with hRs
  have hR := 𝒟.covers_rounds hh
  set F : List (Slot b S q) → Op (Site L) q :=
    fun l => (Rs.map fun ρ => 𝒟.regionOp θ h ρ fun j : Fin l.length => l.get j).prod with hF
  have hW1 : ∀ n ≤ m, ∀ κ : Word (KeyDigits m b S) q, UsesFirst n κ →
      (Rs.map fun ρ => embed (𝒟.base h ρ) (G ρ κ)).prod = F ((List.ofFn (slotRecord κ)).take n) := by
    intro n hn κ hκ
    have hflags : ∀ i, κ (i, none) = 0 ∨ κ (i, none) = 1 := fun i => by
      rw [hκ i]
      split_ifs <;> simp
    have hU : UsesFirst (nUsed κ) κ := by rw [nUsed_eq hq hn hκ]; exact hκ
    have e1 : (Rs.map fun ρ => embed (𝒟.base h ρ) (G ρ κ)) = Rs.map fun ρ => 𝒟.regionOp θ h ρ (usedSlots κ) :=
      List.map_congr_left fun ρ _ => by rw [hG ρ κ hflags, if_neg fun h' => h'.2 hU]
    rw [e1]
    exact eq_of_ofFn_eq (fun n s => (Rs.map fun ρ => 𝒟.regionOp θ h ρ s).prod)
      (by rw [ofFn_usedSlots hq hn hκ, List.ofFn_get])
  have hW2 : ∀ κ : Word (KeyDigits m b S) q, (∀ i, κ (i, none) = 0 ∨ κ (i, none) = 1) →
      (∀ n ≤ m, ¬ UsesFirst n κ) → (Rs.map fun ρ => embed (𝒟.base h ρ) (G ρ κ)).prod = 0 := by
    intro κ hflags hnot
    refine List.prod_eq_zero (List.mem_map.mpr ⟨(0, 0), hR.root, ?_⟩)
    rw [hG (0, 0) κ hflags, if_pos ⟨rfl, hnot _ (nUsed_le κ)⟩]
  have key : ∑ κ : Word (KeyDigits m b S) q, slotLaw lam p κ • (Rs.map fun ρ => embed (𝒟.base h ρ) (G ρ κ)).prod =
      ((1 + lam) ^ m)⁻¹ • ∑ n ∈ range (m + 1), lam ^ n • ∑ r : Fin n → Word (SlotDigits b S) q,
        (∏ j, p (r j)) • F (List.ofFn r) :=
    sum_slotLaw (E := Op (Site L) q) hq lam hp1 hW1 hW2
  have e2 : ∀ κ : Word (KeyDigits m b S) q, ((slotLaw lam p κ : ℝ) : ℂ) •
      (Rs.map fun ρ => embed (𝒟.base h ρ) (G ρ κ)).prod =
        slotLaw lam p κ • (Rs.map fun ρ => embed (𝒟.base h ρ) (G ρ κ)).prod := fun κ =>
    (real_smul_op _ _).symm
  simp only [e2]
  rw [key]
  -- the sum over the paths of one length
  have hF : ∀ n (r : Fin n → Slot b S q), F (List.ofFn r) = (Rs.map fun ρ => 𝒟.regionOp θ h ρ r).prod :=
    fun n r => eq_of_ofFn_eq (fun n s => (Rs.map fun ρ => 𝒟.regionOp θ h ρ s).prod) (List.ofFn_get _)
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hw : 1 ≤ winCard S := Nat.one_le_pow _ _ (by omega)
  have hpow : ∀ n : ℕ, (((q : ℂ) ^ (b + 2 * winCard S))⁻¹) ^ n * (q : ℂ) ^ (2 * winCard S * n - 2 * n) =
      (((q : ℂ) ^ (b + 2))⁻¹) ^ n := fun n => by
    have e : (b + 2 * winCard S) * n = (b + 2) * n + (2 * winCard S * n - 2 * n) := by
      have h1 : 2 * n ≤ 2 * winCard S * n := Nat.mul_le_mul_right n (by omega)
      rw [add_mul, add_mul]
      omega
    rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, e, pow_add, mul_inv, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hq'), mul_one]
  have hinner : ∀ n, ∑ r : Fin n → Word (SlotDigits b S) q, (∏ j, p (r j)) • F (List.ofFn r) =
      (((((q : ℝ) ^ Fintype.card (SlotDigits b S))⁻¹ : ℝ) : ℂ) ^ n * ((θ : ℂ) ^ n *
        (q : ℂ) ^ (2 * winCard S * n - 2 * n))) • 𝒟.X.sepPart 𝒟.ep (q ^ e) (letterProj 𝒟.J 𝒟.w) n := by
    intro n
    simp only [hp, prod_const, card_univ, Fintype.card_fin, hF, real_smul_op]
    rw [← Finset.smul_sum, 𝒟.sum_slots_prod hX hD hJ hL hR θ n, smul_smul]
    push_cast
    rfl
  simp only [hinner]
  simp only [real_smul_op]
  rw [PathSum.run, Finset.smul_sum, Finset.smul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  rw [card_slotDigits]
  push_cast
  rw [div_pow, mul_pow, div_eq_mul_inv, ← inv_pow ((q : ℂ) ^ (b + 2)) n, ← hpow n]
  ring

end Setup

end Exec
end GibbsDepth
