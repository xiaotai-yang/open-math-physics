import LocalExpectations.Machine
import Mathlib.Algebra.BigOperators.Fin

/-!
# Functions of bits with few gates

This file defines the cost of computing bits from other bits, and proves the rules for such computations.
Costs are exact and additive. Everything is a function of an unknown input `x : X`, which can be any type,
for example the memory of the machine, or the set of all admissible data. So "a bit" is a function `X →
Bool`, and "a family of bits" is a function `F : X → κ → Bool`.

* `Source X` lists what a computation can read: single bits, and tables that can be read at a computed
  position.
* `HasSize S s F`: the bits `F x k` can be computed from the source `S` at the cost `s`. A gate (any function
  of two bits) costs one, and reading a table with `l` address bits costs `l + 1`. Constants and wiring are
  free.
* `BitSize S s g` is the same for a single bit `g`.

**How to use it.** The rules for composite expressions have the form `HasSize S s F → HasSize S t G → HasSize
S (s + t + c) (fun x => ...)`, for a fixed source. To use an intermediate result several times, apply
`HasSize.share`: it replaces the source `S` by a larger source `S'`, in which the bits of `F` are free. All
old facts carry over to `S'` by `mono_source`.

* Wiring: `HasSize.wire`, `HasSize.of_forall`. One gate at every position: `HasSize.map`, `HasSize.map₂`.
* Pairs and finite families: `HasSize.prod`, `HasSize.pi`, `HasSize.sigma`, `HasSize.of_bits`.
* Loops: `HasSize.loop`. Composition with a function on bits: `HasSize.comp`.
* Selection: `HasSize.ite`, `HasSize.cases`. Any function of `a` bits: `HasSize.table`.
* Tests for all or some members of a family: `BitSize.forall_mem`, `BitSize.exists_mem`.

Numbers in binary are in `BinaryNumbers.lean`, and the translation into programs is in `Compilation.lean`.
-/

noncomputable section
open Finset

namespace LocalExpectations

/-! ### The class -/

/-- The number with the given binary digits, the lowest digit first. -/
def bitVal : List Bool → ℕ
  | [] => 0
  | a :: l => a.toNat + 2 * bitVal l

/-- What a computation can read, as functions of the unknown input `x`: single bits, and tables. A table
`(l, T)` has `2^l` entries `T i`. -/
structure Source (X : Type*) where
  /-- The bits that can be used at once. -/
  bit : Set (X → Bool)
  /-- The tables that can be read at a computed position. -/
  table : Set (ℕ × (ℕ → X → Bool))

namespace Source
variable {X : Type*}

/-- The bits of the source and the two constants. -/
def wire (S : Source X) : Set (X → Bool) := S.bit ∪ Set.range fun (c : Bool) (_ : X) => c

/-- The source together with the bits in `T`. -/
def adjoin (S : Source X) (T : Set (X → Bool)) : Source X := ⟨S.bit ∪ T, S.table⟩

/-- One step computes a new bit: a function of two bits at the cost one, or an entry of a table with `l`
address bits at the cost `l + 1`. -/
inductive Step (S : Source X) : (X → Bool) → ℕ → Prop
  | gate {u v : X → Bool} (hu : u ∈ S.wire) (hv : v ∈ S.wire) (f : Bool → Bool → Bool) :
      Step S (fun x => f (u x) (v x)) 1
  | load {l : ℕ} {T : ℕ → X → Bool} (hT : (l, T) ∈ S.table) (a : List (X → Bool)) (ha : ∀ u ∈ a, u ∈ S.wire)
      (hl : a.length = l) : Step S (fun x => T (bitVal (a.map fun u => u x)) x) (l + 1)

/-- Everything that `S` offers is available in `S'`. -/
instance : LE (Source X) := ⟨fun S S' => S.bit ⊆ S'.wire ∧ S.table ⊆ S'.table⟩

end Source

/-- The bits in `T` can be computed from the source `S` at the cost `s`. -/
inductive Computes {X : Type*} : Source X → Set (X → Bool) → ℕ → Prop
  | done {S : Source X} {T : Set (X → Bool)} {s : ℕ} (h : T ⊆ S.wire) : Computes S T s
  | step {S : Source X} {T : Set (X → Bool)} {s c : ℕ} {g : X → Bool} (hg : S.Step g c)
      (h : Computes (S.adjoin {g}) T s) : Computes S T (s + c)

namespace Source
variable {X : Type*} {S S' S'' : Source X} {T : Set (X → Bool)}

theorem bit_subset_wire (S : Source X) : S.bit ⊆ S.wire := Set.subset_union_left

theorem const_mem_wire (S : Source X) (c : Bool) : (fun _ => c) ∈ S.wire := Or.inr ⟨c, rfl⟩

theorem wire_subset (h : S ≤ S') : S.wire ⊆ S'.wire :=
  Set.union_subset h.1 fun _ ⟨c, hc⟩ => hc ▸ S'.const_mem_wire c

theorem le_refl' (S : Source X) : S ≤ S := ⟨S.bit_subset_wire, subset_rfl⟩

theorem le_trans' (h : S ≤ S') (h' : S' ≤ S'') : S ≤ S'' :=
  ⟨h.1.trans (wire_subset h'), h.2.trans h'.2⟩

theorem le_adjoin (S : Source X) (T : Set (X → Bool)) : S ≤ S.adjoin T :=
  ⟨fun _ h => Or.inl (Or.inl h), subset_rfl⟩

theorem adjoin_le (h : S ≤ S') (hT : T ⊆ S'.wire) : S.adjoin T ≤ S' := ⟨Set.union_subset h.1 hT, h.2⟩

theorem subset_wire_adjoin (S : Source X) (T : Set (X → Bool)) : T ⊆ (S.adjoin T).wire :=
  fun _ h => Or.inl (Or.inr h)

theorem adjoin_mono (h : S ≤ S') (T : Set (X → Bool)) : S.adjoin T ≤ S'.adjoin T :=
  adjoin_le (le_trans' h (le_adjoin _ _)) (subset_wire_adjoin _ _)

theorem Step.mono (h : S ≤ S') {g : X → Bool} {c : ℕ} (hg : S.Step g c) : S'.Step g c := by
  cases hg with
  | gate hu hv f => exact .gate (wire_subset h hu) (wire_subset h hv) f
  | load hT a ha hl => exact .load (h.2 hT) a (fun u hu => wire_subset h (ha u hu)) hl

end Source

namespace Computes
open Source
variable {X : Type*} {S S' : Source X} {T U : Set (X → Bool)} {s t : ℕ}

theorem mono (h : Computes S T s) : ∀ {t : ℕ}, s ≤ t → Computes S T t := by
  induction h with
  | done h => exact fun _ => .done h
  | @step S T s c g hg _ ih =>
    intro t ht
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_left c s).trans ht)
    exact .step hg (ih (Nat.le_of_add_le_add_right ht))

theorem subset (h : Computes S T s) (hU : U ⊆ T) : Computes S U s := by
  induction h with
  | done h => exact .done (hU.trans h)
  | step hg _ ih => exact .step hg (ih hU)

theorem mono_source (h : Computes S T s) : ∀ {S' : Source X}, S ≤ S' → Computes S' T s := by
  induction h with
  | done h => exact fun hS => .done (h.trans (wire_subset hS))
  | step hg _ ih => exact fun hS => .step (hg.mono hS) (ih (adjoin_mono hS _))

/-- Compute `T` first, and use it for `U`. -/
theorem trans (h : Computes S T s) : ∀ {U : Set (X → Bool)} {t : ℕ}, Computes (S.adjoin T) U t →
    Computes S U (s + t) := by
  induction h with
  | done h => exact fun hU => (hU.mono_source (adjoin_le (le_refl' _) h)).mono (Nat.le_add_left _ _)
  | @step S T s c g hg _ ih =>
    intro U t hU
    have h1 := ih (hU.mono_source (adjoin_mono (le_adjoin S {g}) T))
    rw [Nat.add_right_comm]
    exact .step hg h1

/-- The bits that are already there can be kept. -/
theorem keep (h : Computes S U t) : ∀ {T : Set (X → Bool)}, T ⊆ S.wire → Computes S (T ∪ U) t := by
  induction h with
  | done h => exact fun hT => .done (Set.union_subset hT h)
  | step hg _ ih => exact fun hT => .step hg (ih (hT.trans (wire_subset (le_adjoin _ _))))

theorem union (h : Computes S T s) (h' : Computes S U t) : Computes S (T ∪ U) (s + t) :=
  h.trans ((h'.mono_source (le_adjoin S T)).keep (subset_wire_adjoin S T))

theorem biUnion {J : Type*} {s : J → ℕ} {T : J → Set (X → Bool)} (A : Finset J)
    (h : ∀ j ∈ A, Computes S (T j) (s j)) : Computes S (⋃ j ∈ A, T j) (∑ j ∈ A, s j) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact .done (by simp)
  | insert a A ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    exact (h a (mem_insert_self a A)).union (ih fun j hj => h j (mem_insert_of_mem hj))

theorem _root_.LocalExpectations.Source.Step.cost_pos {g : X → Bool} {c : ℕ} (hg : S.Step g c) : 0 < c := by
  cases hg <;> exact Nat.succ_pos _

/-- At no cost one only gets the bits that are already there. -/
theorem subset_wire (h : Computes S T s) (hs : s = 0) : T ⊆ S.wire := by
  cases h with
  | done h => exact h
  | step hg _ => exact absurd hs (by have := hg.cost_pos; omega)

end Computes

/-- **Few gates.** The bits `F x k` can be computed from the source `S` at the cost `s`. -/
def HasSize {X κ : Type*} (S : Source X) (s : ℕ) (F : X → κ → Bool) : Prop :=
  Computes S (Set.range fun k x => F x k) s

open Source

/-- One bit `g x` can be computed from the source `S` at the cost `s`. -/
def BitSize {X : Type*} (S : Source X) (s : ℕ) (g : X → Bool) : Prop := Computes S {g} s

variable {X κ κ' J : Type*} {S S' : Source X} {s t r : ℕ} {F : X → κ → Bool} {G : X → κ' → Bool}
  {g h c : X → Bool}

/-! ### Rules for single bits -/

namespace BitSize

theorem mono (hg : BitSize S s g) (hst : s ≤ t) : BitSize S t g := Computes.mono hg hst

theorem mono_source (hg : BitSize S s g) (hS : S ≤ S') : BitSize S' s g := Computes.mono_source hg hS

theorem of_mem (hg : g ∈ S.wire) : BitSize S 0 g := .done (Set.singleton_subset_iff.mpr hg)

theorem const (S : Source X) (c : Bool) : BitSize S 0 fun _ => c := of_mem (S.const_mem_wire c)

theorem mem_wire (hg : BitSize S 0 g) : g ∈ S.wire := Computes.subset_wire hg rfl rfl

end BitSize

/-! ### Rules for families of bits -/

namespace HasSize

theorem mono (hF : HasSize S s F) (hst : s ≤ t) : HasSize S t F := Computes.mono hF hst

theorem mono_source (hF : HasSize S s F) (hS : S ≤ S') : HasSize S' s F := Computes.mono_source hF hS

theorem of_mem (hF : ∀ k, (fun x => F x k) ∈ S.wire) : HasSize S 0 F :=
  .done (Set.range_subset_iff.mpr hF)

theorem mem_wire (hF : HasSize S 0 F) (k : κ) : (fun x => F x k) ∈ S.wire :=
  Computes.subset_wire hF rfl ⟨k, rfl⟩

theorem bit (hF : HasSize S s F) (k : κ) : BitSize S s fun x => F x k :=
  Computes.subset hF (Set.singleton_subset_iff.mpr ⟨k, rfl⟩)

/-- **Wiring is free**: every output is one of the bits of `F` or a constant. -/
theorem of_forall (hF : HasSize S s F) {G : X → κ' → Bool}
    (hG : ∀ k, (∃ j, ∀ x, G x k = F x j) ∨ ∃ c, ∀ x, G x k = c) : HasSize S s G := by
  refine (Computes.keep hF (T := Set.range fun (c : Bool) (_ : X) => c) Set.subset_union_right).subset ?_
  rintro _ ⟨k, rfl⟩
  rcases hG k with ⟨j, hj⟩ | ⟨c, hc⟩
  · exact Or.inr ⟨j, funext fun x => (hj x).symm⟩
  · exact Or.inl ⟨c, funext fun x => (hc x).symm⟩

theorem wire (hF : HasSize S s F) (r : κ' → κ) : HasSize S s fun x k => F x (r k) :=
  hF.of_forall fun k => Or.inl ⟨r k, fun _ => rfl⟩

theorem const (S : Source X) (c : κ → Bool) : HasSize S 0 fun _ k => c k :=
  of_mem fun k => S.const_mem_wire (c k)

/-- **Sharing.** Compute `F` first. Afterwards its bits are free. -/
theorem share (hF : HasSize S s F) (hG : ∀ S', S ≤ S' → HasSize S' 0 F → HasSize S' t G) :
    HasSize S (s + t) G :=
  Computes.trans hF (hG _ (le_adjoin S _) (of_mem fun k => subset_wire_adjoin S _ ⟨k, rfl⟩))

/-- Sharing, for the computation of one bit. -/
theorem bitShare (hF : HasSize S s F) (hg : ∀ S', S ≤ S' → HasSize S' 0 F → BitSize S' t g) :
    BitSize S (s + t) g :=
  Computes.trans hF (hg _ (le_adjoin S _) (of_mem fun k => subset_wire_adjoin S _ ⟨k, rfl⟩))

theorem prod (hF : HasSize S s F) (hG : HasSize S t G) : HasSize S (s + t) fun x => Sum.elim (F x) (G x) := by
  refine (Computes.union hF hG).subset ?_
  rintro _ ⟨k | k, rfl⟩
  exacts [Or.inl ⟨k, rfl⟩, Or.inr ⟨k, rfl⟩]

/-- Bits that are computed one by one, and bits that are already there. -/
theorem of_finset {s : κ → ℕ} (A : Finset κ) (h : ∀ k ∈ A, BitSize S (s k) fun x => F x k)
    (h' : ∀ k ∉ A, (fun x => F x k) ∈ S.wire) : HasSize S (∑ k ∈ A, s k) F := by
  refine ((Computes.biUnion A h).keep (T := S.wire) subset_rfl).subset ?_
  rintro _ ⟨k, rfl⟩
  by_cases hk : k ∈ A
  · exact Or.inr (Set.mem_biUnion hk rfl)
  · exact Or.inl (h' k hk)

theorem of_bits [Fintype κ] {s : κ → ℕ} (h : ∀ k, BitSize S (s k) fun x => F x k) : HasSize S (∑ k, s k) F :=
  of_finset univ (fun k _ => h k) fun k hk => absurd (mem_univ k) hk

/-- **Finite families**, computed one after the other. -/
theorem sigma [Fintype J] {κ : J → Type*} {F : ∀ j, X → κ j → Bool} {s : J → ℕ}
    (h : ∀ j, HasSize S (s j) (F j)) : HasSize S (∑ j, s j) fun x (p : Σ j, κ j) => F p.1 x p.2 := by
  refine (Computes.biUnion univ fun j _ => h j).subset ?_
  rintro _ ⟨⟨j, k⟩, rfl⟩
  exact Set.mem_biUnion (mem_univ j) ⟨k, rfl⟩

theorem pi [Fintype J] {F : J → X → κ → Bool} {s : J → ℕ} (h : ∀ j, HasSize S (s j) (F j)) :
    HasSize S (∑ j, s j) fun x (p : J × κ) => F p.1 x p.2 := by
  refine (Computes.biUnion univ fun j _ => h j).subset ?_
  rintro _ ⟨⟨j, k⟩, rfl⟩
  exact Set.mem_biUnion (mem_univ j) ⟨k, rfl⟩

/-- **Loops.** `St i` is the state after `i` rounds. -/
theorem loop {St : ℕ → X → κ → Bool} {c : ℕ → ℕ} (h0 : HasSize S s (St 0)) (n : ℕ)
    (h : ∀ i < n, ∀ S', S ≤ S' → HasSize S' 0 (St i) → HasSize S' (c i) (St (i + 1))) :
    HasSize S (s + ∑ i ∈ range n, c i) (St n) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc]
    exact (ih fun i hi => h i (Nat.lt_succ_of_lt hi)).share fun S' hS hF => h n (Nat.lt_succ_self n) S' hS hF

theorem congr {F' : X → κ → Bool} (hF : HasSize S s F) (h : ∀ x k, F' x k = F x k) : HasSize S s F' := by
  rwa [show F' = F from funext fun x => funext (h x)]

end HasSize

namespace BitSize

theorem congr {g' : X → Bool} (hg : BitSize S s g) (h : ∀ x, g' x = g x) : BitSize S s g' := by
  rwa [show g' = g from funext h]

theorem mem_adjoin (S : Source X) (g : X → Bool) : BitSize (S.adjoin {g}) 0 g :=
  of_mem (subset_wire_adjoin S _ rfl)

/-- Compute one bit first. Afterwards it is free. -/
theorem share (hg : BitSize S s g) (hF : ∀ S', S ≤ S' → g ∈ S'.wire → HasSize S' t F) :
    HasSize S (s + t) F :=
  Computes.trans hg (hF _ (le_adjoin S _) (subset_wire_adjoin S _ rfl))

theorem share' (hg : BitSize S s g) (hh : ∀ S', S ≤ S' → g ∈ S'.wire → BitSize S' t h) :
    BitSize S (s + t) h :=
  Computes.trans hg (hh _ (le_adjoin S _) (subset_wire_adjoin S _ rfl))

/-- One gate on two bits that are already there. -/
theorem gate_of_mem (hg : g ∈ S.wire) (hh : h ∈ S.wire) (f : Bool → Bool → Bool) :
    BitSize S 1 fun x => f (g x) (h x) :=
  .step (s := 0) (.gate hg hh f) (mem_adjoin S _)

/-- **One gate.** -/
theorem gate (f : Bool → Bool → Bool) (hg : BitSize S s g) (hh : BitSize S t h) :
    BitSize S (s + t + 1) fun x => f (g x) (h x) := by
  rw [Nat.add_assoc]
  exact hg.share' fun S' hS hg' => (hh.mono_source hS).share' fun S'' hS' hh' =>
    gate_of_mem (wire_subset hS' hg') hh' f

theorem map (f : Bool → Bool) (hg : BitSize S s g) : BitSize S (s + 1) fun x => f (g x) :=
  hg.share' fun _ _ hg' => gate_of_mem hg' hg' fun a _ => f a

theorem not (hg : BitSize S s g) : BitSize S (s + 1) fun x => !g x := hg.map _

/-- Selection of a bit. -/
theorem ite (hc : BitSize S r c) (hg : BitSize S s g) (hh : BitSize S t h) :
    BitSize S (r + s + t + 3) fun x => if c x then g x else h x := by
  have h1 : BitSize S (r + (s + t + 3)) fun x => if c x then g x else h x := by
    refine hc.share' fun S' hS hc' => ?_
    have h2 := ((of_mem hc').gate (fun a b => a && b) (hg.mono_source hS)).gate (fun a b => a || b)
      ((of_mem hc').gate (fun a b => !a && b) (hh.mono_source hS))
    refine (h2.congr fun x => ?_).mono (by omega)
    cases c x <;> simp
  exact h1.mono (by omega)

/-- An entry of a table at a computed position. -/
theorem load {l : ℕ} {T : ℕ → X → Bool} (hT : (l, T) ∈ S.table) {a : Fin l → X → Bool}
    (ha : HasSize S s fun x i => a i x) :
    BitSize S (s + (l + 1)) fun x => T (bitVal (List.ofFn fun i => a i x)) x := by
  refine Computes.trans ha ?_
  have h1 : (S.adjoin (Set.range fun i x => a i x)).Step
      (fun x => T (bitVal ((List.ofFn a).map fun u => u x)) x) (l + 1) :=
    .load (S := S.adjoin (Set.range fun i x => a i x)) hT (List.ofFn a) (fun u hu => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' a u).mp hu
      exact subset_wire_adjoin S _ ⟨i, rfl⟩) (List.length_ofFn)
  have h2 := Computes.step (s := 0) h1 (mem_adjoin _ _)
  rw [Nat.zero_add] at h2
  refine BitSize.congr h2 fun x => ?_
  rw [List.map_ofFn]
  rfl

end BitSize

namespace HasSize

/-- **One gate at every position.** -/
theorem map₂ [Fintype κ] {G : X → κ → Bool} (f : κ → Bool → Bool → Bool) (hF : HasSize S s F)
    (hG : HasSize S t G) : HasSize S (s + t + Fintype.card κ) fun x k => f k (F x k) (G x k) := by
  rw [Nat.add_assoc]
  refine hF.share fun S' hS hF' => (hG.mono_source hS).share fun S'' hS' hG' => ?_
  have h1 := of_bits fun k => ((hF'.mono_source hS').bit k).gate (f k) (hG'.bit k)
  simpa using h1

theorem map [Fintype κ] (f : κ → Bool → Bool) (hF : HasSize S s F) :
    HasSize S (s + Fintype.card κ) fun x k => f k (F x k) := by
  refine hF.share fun S' hS hF' => ?_
  have h1 := of_bits fun k => (hF'.bit k).map (f k)
  simpa using h1

/-- **Selection** costs three gates for each bit. -/
theorem ite [Fintype κ] {G : X → κ → Bool} (hc : BitSize S r c) (hF : HasSize S s F) (hG : HasSize S t G) :
    HasSize S (r + s + t + 3 * Fintype.card κ) fun x k => if c x then F x k else G x k := by
  have h1 : HasSize S (r + (s + (t + 3 * Fintype.card κ))) fun x k => if c x then F x k else G x k := by
    refine hc.share fun S₁ h₁ hc' => (hF.mono_source h₁).share fun S₂ h₂ hF' =>
      (hG.mono_source (le_trans' h₁ h₂)).share fun S₃ h₃ hG' => ?_
    have h2 := of_bits fun k => (BitSize.of_mem (wire_subset (le_trans' h₂ h₃) hc')).ite
      ((hF'.mono_source h₃).bit k) (hG'.bit k)
    refine h2.mono (le_of_eq ?_)
    simp [Nat.mul_comm]
  exact h1.mono (by omega)

/-- **Composition** with a function `G` of the bits of `F`. -/
theorem comp {G : (κ → Bool) → κ' → Bool} (hF : HasSize S s F)
    (hG : HasSize ⟨Set.range fun k (y : κ → Bool) => y k, ∅⟩ t G) : HasSize S (s + t) fun x => G (F x) := by
  refine Computes.trans hF ?_
  have key : ∀ {S₀ : Source (κ → Bool)} {T : Set ((κ → Bool) → Bool)} {t : ℕ}, Computes S₀ T t →
      ∀ {S' : Source X}, (∀ u ∈ S₀.wire, (fun x => u (F x)) ∈ S'.wire) → S₀.table = ∅ →
      Computes S' ((fun u x => u (F x)) '' T) t := by
    intro S₀ T t h
    induction h with
    | done h => exact fun hS _ => .done (by rintro _ ⟨u, hu, rfl⟩; exact hS u (h hu))
    | @step S₀ T s c g hg _ ih =>
      intro S' hS hT
      have hg' : S'.Step (fun x => g (F x)) c := by
        cases hg with
        | gate hu hv f => exact .gate (hS _ hu) (hS _ hv) f
        | load h => rw [hT] at h; exact absurd h (Set.notMem_empty _)
      refine .step hg' (ih (fun u hu => ?_) hT)
      rcases hu with (hu | hu) | hu
      · exact wire_subset (le_adjoin _ _) (hS u (Or.inl hu))
      · rw [hu]
        exact subset_wire_adjoin _ _ rfl
      · exact wire_subset (le_adjoin _ _) (hS u (Or.inr hu))
  refine (key hG (S' := S.adjoin (Set.range fun k x => F x k)) ?_ rfl).subset ?_
  · rintro u (⟨k, rfl⟩ | ⟨c, rfl⟩)
    · exact subset_wire_adjoin _ _ ⟨k, rfl⟩
    · exact const_mem_wire _ c
  · rintro _ ⟨k, rfl⟩
    exact ⟨fun y => G y k, ⟨k, rfl⟩, rfl⟩

end HasSize

/-! ### Functions of finitely many bits -/

namespace BitSize

/-- All bits `F x k` pass the tests `p k`. The cost is one gate for each bit. -/
theorem forall_mem (A : Finset κ) (p : κ → Bool → Bool) (hF : HasSize S s F) :
    BitSize S (s + #A) fun x => decide (∀ k ∈ A, p k (F x k) = true) := by
  classical
  refine hF.bitShare fun S' hS hF' => ?_
  induction A using Finset.induction_on with
  | empty => simpa using BitSize.const S' true
  | insert a A ha ih =>
    rw [card_insert_of_notMem ha]
    refine ((ih.gate (fun u v => p a v && u) (hF'.bit a)).congr fun x => ?_).mono (by omega)
    simp [Bool.decide_and]

theorem forall_all [Fintype κ] (p : κ → Bool → Bool) (hF : HasSize S s F) :
    BitSize S (s + Fintype.card κ) fun x => decide (∀ k, p k (F x k) = true) := by
  have h := forall_mem univ p hF
  simpa using h

theorem exists_mem (A : Finset κ) (p : κ → Bool → Bool) (hF : HasSize S s F) :
    BitSize S (s + #A) fun x => decide (∃ k ∈ A, p k (F x k) = true) := by
  classical
  refine hF.bitShare fun S' hS hF' => ?_
  induction A using Finset.induction_on with
  | empty => simpa using BitSize.const S' false
  | insert a A ha ih =>
    rw [card_insert_of_notMem ha]
    refine ((ih.gate (fun u v => p a v || u) (hF'.bit a)).congr fun x => ?_).mono (by omega)
    simp [Bool.decide_or]

/-- **Any function of `a` bits** costs at most `3 * 2^a` gates. -/
theorem table : ∀ (a : ℕ) {B : Fin a → X → Bool}, (∀ i, B i ∈ S.wire) → ∀ f : (Fin a → Bool) → Bool,
    BitSize S (3 * 2 ^ a - 3) fun x => f fun i => B i x
  | 0, B, _, f => (BitSize.const S (f Fin.elim0)).congr fun x => congrArg f (funext fun i => i.elim0)
  | a + 1, B, hB, f => by
    have h1 := table a (B := fun i => B i.succ) (fun i => hB i.succ) fun y => f (Fin.cons true y)
    have h2 := table a (B := fun i => B i.succ) (fun i => hB i.succ) fun y => f (Fin.cons false y)
    refine (((of_mem (hB 0)).ite h1 h2).congr fun x => ?_).mono ?_
    · have h3 : (fun i => B i x) = Fin.cons (B 0 x) fun i : Fin a => B i.succ x := by
        funext i
        refine Fin.cases rfl (fun i => rfl) i
      rw [h3]
      cases B 0 x <;> simp
    · have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      rw [pow_succ]
      omega

end BitSize

namespace HasSize

/-- **Any function of `a` bits**, with `#κ` output bits. -/
theorem table [Fintype κ] {a : ℕ} {B : X → Fin a → Bool} (hB : HasSize S s B)
    (G : (Fin a → Bool) → κ → Bool) : HasSize S (s + Fintype.card κ * (3 * 2 ^ a)) fun x k => G (B x) k := by
  refine hB.share fun S' _ hB' => ?_
  have h := of_bits (S := S') (F := fun x k => G (B x) k) (s := fun _ => 3 * 2 ^ a) fun k =>
    (BitSize.table a (B := fun i x => B x i) (fun i => hB'.mem_wire i) fun y => G y k).mono (Nat.sub_le _ _)
  simpa using h

/-- **Case distinction.** The tag `τ x` is given by the bits `τ x = j`. -/
theorem cases [Fintype J] [DecidableEq J] [Fintype κ] {τ : X → J}
    (hτ : HasSize S t fun x j => decide (τ x = j)) {F : J → X → κ → Bool} {s : J → ℕ}
    (hF : ∀ j, HasSize S (s j) (F j)) :
    HasSize S (t + ∑ j, s j + 2 * (Fintype.card J * Fintype.card κ)) fun x k => F (τ x) x k := by
  rw [Nat.add_assoc]
  refine hτ.share fun S₁ h₁ hτ' => (HasSize.pi fun j => (hF j).mono_source h₁).share fun S₂ h₂ hF' => ?_
  have h := of_bits (S := S₂) (F := fun x k => F (τ x) x k) (s := fun _ => 2 * Fintype.card J) fun k => by
    have h1 := map₂ (κ := J) (fun _ a b => a && b) (hτ'.mono_source h₂) (hF'.wire fun j => (j, k))
    refine ((BitSize.exists_mem univ (fun _ b => b) h1).congr fun x => ?_).mono (by
      rw [Finset.card_univ]
      beta_reduce
      omega)
    have h3 : (∃ j ∈ univ, (decide (τ x = j) && F j x k) = true) ↔ F (τ x) x k = true := by
      constructor
      · rintro ⟨j, -, hj⟩
        obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.mp hj
        rwa [of_decide_eq_true h4]
      · exact fun h4 => ⟨τ x, mem_univ _, Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, h4⟩⟩
    beta_reduce
    rw [decide_eq_decide.mpr h3, Bool.decide_eq_true]
  refine h.mono (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

end HasSize

end LocalExpectations
