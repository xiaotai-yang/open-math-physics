import GibbsDepth.LegWeights
import GibbsDepth.MainPropagator
import Mathlib.Data.Set.Finite.List

/-!
# The main legs

A leg of `LegWords.lean` is a main leg if it has no residual event and if its number of full steps, its
orders and its number of insertions are bounded. The main part of the generator of a step is the finite sum
over these legs.

* `Leg.IsMainLeg K N₀ m₀ nw`, `Leg.mainLegs ι K N₀ m₀ nw`: at most `K` full steps, the order of the partial
  frame at most `N₀`, insertions of order at most `m₀`, and at most `nw` of them. `Leg.mem_mainLegs` is the
  characterization.
* `Leg.MainIdx`, `Leg.mainLeg`: the main legs as the image of a finite type of explicit data.
  `Leg.sum_mainLegs` turns sums over the main legs into sums over this type.
* `TermLabels.mainCoeff`: the coefficient of the power `n` of the coupling in the main part of the generator
  of a step, the sum of `stepLeg` over the main legs with `n` insertions.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

namespace Leg
variable {ι : Type*}

/-- The events of the main part: insertions of order at most `m₀`. -/
def IsMainEv (m₀ : ℕ) : Ev ι → Prop
  | Sum.inl _ => False
  | Sum.inr m => m ≤ m₀

/-- **The main legs**: at most `K` full steps, the order of the partial frame at most `N₀`, no residual event,
insertions of order at most `m₀`, and at most `nw` of them. -/
def IsMainLeg (K N₀ m₀ nw : ℕ) (p : Bool × Σ k : ℕ, LegData ι k) : Prop :=
  p.2.1 ≤ K ∧ p.2.2.1 ≤ N₀ ∧ legIns p.2.2 ≤ nw ∧ (∀ e ∈ p.2.2.2.1, IsMainEv m₀ e) ∧
    ∀ j, ∀ e ∈ p.2.2.2.2 j, IsMainEv m₀ e

theorem filter_isRight_of_isMainEv {m₀ : ℕ} {c : List (Ev ι)} (h : ∀ e ∈ c, IsMainEv m₀ e) :
    c.filter Sum.isRight = c := List.filter_eq_self.mpr fun e he => by
  have := h e he
  rcases e with e | m
  · exact this.elim
  · rfl

theorem filter_isLeft_of_isMainEv {m₀ : ℕ} {c : List (Ev ι)} (h : ∀ e ∈ c, IsMainEv m₀ e) :
    c.filter Sum.isLeft = [] := List.filter_eq_nil_iff.mpr fun e he => by
  have := h e he
  rcases e with e | m
  · exact this.elim
  · simp

theorem IsMainLeg.length_part_le {K N₀ m₀ nw : ℕ} {p : Bool × Σ k : ℕ, LegData ι k}
    (h : IsMainLeg K N₀ m₀ nw p) :
    p.2.2.2.1.length ≤ nw := by
  have h1 := h.2.2.1
  rw [legIns, filter_isRight_of_isMainEv h.2.2.2.1] at h1
  omega

theorem IsMainLeg.length_full_le {K N₀ m₀ nw : ℕ} {p : Bool × Σ k : ℕ, LegData ι k}
    (h : IsMainLeg K N₀ m₀ nw p)
    (j : Fin p.2.1) : (p.2.2.2.2 j).length ≤ nw := by
  have h1 := h.2.2.1
  rw [legIns] at h1
  have h2 := single_le_sum (f := fun j => ((p.2.2.2.2 j).filter Sum.isRight).length)
      (fun _ _ => Nat.zero_le _)
    (mem_univ j)
  simp only [filter_isRight_of_isMainEv (h.2.2.2.2 j)] at h2
  omega

theorem IsMainLeg.legRes_eq_zero {K N₀ m₀ nw : ℕ} {p : Bool × Σ k : ℕ, LegData ι k}
    (h : IsMainLeg K N₀ m₀ nw p) :
    legRes p.2.2 = 0 := by
  rw [legRes, filter_isLeft_of_isMainEv h.2.2.2.1, List.length_nil, zero_add]
  exact sum_eq_zero fun j _ => by rw [filter_isLeft_of_isMainEv (h.2.2.2.2 j), List.length_nil]

/-! ### Explicit data -/

/-- A list of at most `nw` insertions of order at most `m₀`, in time order. -/
abbrev MainList (m₀ nw : ℕ) := Σ ℓ : Fin (nw + 1), Fin ℓ → Fin (m₀ + 1)

/-- The data of a main leg: the sign, the number of the full steps, the order of the partial frame, the
insertions of the partial step and of the full steps. -/
abbrev MainIdx (K N₀ m₀ nw : ℕ) := Bool × Σ k : Fin (K + 1), Fin (N₀ + 1) × MainList m₀ nw ×
    (Fin k → MainList m₀ nw)

/-- The events of a list of insertions. -/
def mainEvents {m₀ nw : ℕ} (d : MainList m₀ nw) : List (Ev ι) := List.ofFn fun i => Sum.inr (d.2 i : ℕ)

/-- The leg of the data. -/
def mainLeg (ι : Type*) {K N₀ m₀ nw : ℕ} (x : MainIdx K N₀ m₀ nw) : Bool × Σ k : ℕ, LegData ι k :=
  (x.1, ⟨x.2.1, ((x.2.2.1 : ℕ), mainEvents x.2.2.2.1, fun j => mainEvents (x.2.2.2.2 j))⟩)

theorem length_mainEvents {m₀ nw : ℕ} (d : MainList m₀ nw) : (mainEvents (ι := ι) d).length = d.1 := by
  rw [mainEvents, List.length_ofFn]

theorem mainEvents_injective {m₀ nw : ℕ} : Function.Injective (mainEvents (ι := ι) (m₀ := m₀) (nw := nw)) :=
    by
  rintro ⟨ℓ, d⟩ ⟨ℓ', d'⟩ h
  have h1 : (ℓ : ℕ) = ℓ' := by
    have := congrArg List.length h
    rwa [length_mainEvents, length_mainEvents] at this
  obtain rfl : ℓ = ℓ' := Fin.ext h1
  have h2 : ∀ i, d i = d' i := fun i => by
    have := congrArg (fun l : List (Ev ι) => l[(i : ℕ)]?) h
    simp only [mainEvents, List.getElem?_ofFn] at this
    exact Fin.ext (by simpa using this)
  rw [show d = d' from funext h2]

theorem mainLeg_injective (ι : Type*) {K N₀ m₀ nw : ℕ} : Function.Injective
    (mainLeg ι (K := K) (N₀ := N₀) (m₀ := m₀)
    (nw := nw)) := by
  rintro ⟨σ, k, ord, d, ds⟩ ⟨σ', k', ord', d', ds'⟩ h
  simp only [mainLeg, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have hk : (k : ℕ) = k' := congrArg Sigma.fst h
  obtain rfl : k = k' := Fin.ext hk
  have h' := eq_of_heq (Sigma.mk.inj h).2
  simp only [Prod.mk.injEq] at h'
  obtain ⟨h1, h2, h3⟩ := h'
  obtain rfl : ord = ord' := Fin.ext h1
  obtain rfl := mainEvents_injective h2
  obtain rfl : ds = ds' := funext fun j => mainEvents_injective (congrFun h3 j)
  rfl

theorem isMainEv_mainEvents {m₀ nw : ℕ} (d : MainList m₀ nw) : ∀ e ∈ mainEvents (ι := ι) d, IsMainEv m₀ e :=
    by
  intro e he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
  exact Nat.lt_succ_iff.mp (d.2 i).2

theorem legIns_mainLeg {K N₀ m₀ nw : ℕ} (x : MainIdx K N₀ m₀ nw) :
    legIns (mainLeg ι x).2.2 = x.2.2.2.1.1 + ∑ j, ((x.2.2.2.2 j).1 : ℕ) := by
  simp only [legIns, mainLeg, filter_isRight_of_isMainEv (isMainEv_mainEvents _), length_mainEvents]
  rfl

theorem legRes_mainLeg {K N₀ m₀ nw : ℕ} (x : MainIdx K N₀ m₀ nw) : legRes (mainLeg ι x).2.2 = 0 := by
  simp only [legRes, mainLeg, filter_isLeft_of_isMainEv (isMainEv_mainEvents _), List.length_nil, zero_add,
    sum_const_zero]

/-- A list of main events is a list of insertions. -/
theorem exists_mainEvents {m₀ nw : ℕ} {c : List (Ev ι)} (hc : ∀ e ∈ c, IsMainEv m₀ e) (hl : c.length ≤ nw) :
    ∃ d : MainList m₀ nw, mainEvents d = c := by
  have h1 (i : Fin c.length) : ∃ m : Fin (m₀ + 1), c[i] = Sum.inr (m : ℕ) := by
    have := hc c[i] (List.getElem_mem _)
    rcases h : c[i] with e | m
    · rw [h] at this; exact this.elim
    · rw [h] at this; exact ⟨⟨m, Nat.lt_succ_of_le this⟩, rfl⟩
  choose d hd using h1
  refine ⟨⟨⟨c.length, Nat.lt_succ_of_le hl⟩, d⟩, ?_⟩
  refine List.ext_get (by rw [length_mainEvents]) fun i h₁ h₂ => ?_
  simp only [mainEvents, List.get_eq_getElem, List.getElem_ofFn]
  exact (hd ⟨i, h₂⟩).symm

theorem mem_range_mainLeg {K N₀ m₀ nw : ℕ} {p : Bool × Σ k : ℕ, LegData ι k} (h : IsMainLeg K N₀ m₀ nw p) :
    ∃ x : MainIdx K N₀ m₀ nw, mainLeg ι x = p := by
  obtain ⟨d₀, hd₀⟩ := exists_mainEvents h.2.2.2.1 h.length_part_le
  have h2 (j : Fin p.2.1) : ∃ d : MainList m₀ nw, mainEvents d = p.2.2.2.2 j :=
    exists_mainEvents (h.2.2.2.2 j) (h.length_full_le j)
  choose ds hds using h2
  obtain ⟨σ, k, ord, c₀, cs⟩ := p
  obtain ⟨hk, hord, -, -, -⟩ := h
  refine ⟨(σ, ⟨⟨k, Nat.lt_succ_of_le hk⟩, (⟨ord, Nat.lt_succ_of_le hord⟩, d₀, ds)⟩), ?_⟩
  simp only [mainLeg]
  dsimp only at hd₀ hds
  rw [hd₀, show (fun j => mainEvents (ds j)) = cs from funext hds]

/-! ### The main legs -/

/-- The finite set of the main legs. -/
def mainLegs (ι : Type*) (K N₀ m₀ nw : ℕ) : Finset (Bool × Σ k : ℕ, LegData ι k) :=
  ((univ : Finset (MainIdx K N₀ m₀ nw)).map ⟨mainLeg ι, mainLeg_injective ι⟩).filter fun p => legIns p.2.2 ≤
      nw

theorem isMainLeg_mainLeg {K N₀ m₀ nw : ℕ} (x : MainIdx K N₀ m₀ nw) (h : legIns (mainLeg ι x).2.2 ≤ nw) :
    IsMainLeg K N₀ m₀ nw (mainLeg ι x) :=
  ⟨Nat.lt_succ_iff.mp x.2.1.2, Nat.lt_succ_iff.mp x.2.2.1.2, h, isMainEv_mainEvents _,
    fun _ => isMainEv_mainEvents _⟩

theorem mem_mainLegs {K N₀ m₀ nw : ℕ} {p : Bool × Σ k : ℕ, LegData ι k} :
    p ∈ mainLegs ι K N₀ m₀ nw ↔ IsMainLeg K N₀ m₀ nw p := by
  rw [mainLegs, mem_filter, mem_map]
  constructor
  · rintro ⟨⟨x, -, rfl⟩, h⟩
    exact isMainLeg_mainLeg x h
  · intro h
    obtain ⟨x, rfl⟩ := mem_range_mainLeg h
    exact ⟨⟨x, mem_univ _, rfl⟩, h.2.2.1⟩

/-- **Sums over the main legs** with a given number of insertions, as sums over the explicit data. -/
theorem sum_mainLegs {M : Type*} [AddCommMonoid M] {K N₀ m₀ nw n : ℕ} (hn : n ≤ nw)
    (F : (Bool × Σ k : ℕ, LegData ι k) → M) :
    ∑ p ∈ (mainLegs ι K N₀ m₀ nw).filter (fun p => legIns p.2.2 = n), F p =
      ∑ x : MainIdx K N₀ m₀ nw, if x.2.2.2.1.1 + ∑ j, ((x.2.2.2.2 j).1 : ℕ) = n then F (mainLeg ι x) else 0 :=
          by
  rw [mainLegs, filter_filter, sum_filter, sum_map]
  refine sum_congr rfl fun x _ => ?_
  simp only [Function.Embedding.coeFn_mk, legIns_mainLeg]
  refine if_congr ⟨fun h => h.2, fun h => ⟨h ▸ hn, h⟩⟩ rfl rfl

end Leg

namespace TermLabels
open Leg
variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q Λ : ℕ}

/-- **The main part of the generator of a step**: the coefficient of the power `n` of the coupling. -/
def mainCoeff (G : TermLabels V ι Λ) (h : ι → Op V q) (kS : ℕ) (Z : Finset V) (P : Op V q) (ν : ℝ → ℂ) (a : ℝ)
    (K N₀ m₀ nw : ℕ) (n : ℕ) : Op V q :=
  ∑ p ∈ (mainLegs ι K N₀ m₀ nw).filter fun p => legIns p.2.2 = n, G.stepLeg h kS Z P ν a p

/-- There are at most `nw` insertions. -/
theorem mainCoeff_eq_zero (G : TermLabels V ι Λ) (h : ι → Op V q) (kS : ℕ) (Z : Finset V) (P : Op V q)
    (ν : ℝ → ℂ)
    (a : ℝ) {K N₀ m₀ nw n : ℕ} (hn : nw < n) : G.mainCoeff h kS Z P ν a K N₀ m₀ nw n = 0 := by
  refine sum_eq_zero fun p hp => absurd (mem_filter.mp hp).2 ?_
  have := (mem_mainLegs.mp (mem_filter.mp hp).1).2.2.1
  omega

end TermLabels

end GibbsDepth
