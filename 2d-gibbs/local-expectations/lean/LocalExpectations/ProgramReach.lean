import LocalExpectations.Programs

/-!
# Compilation with a bound for the addresses

`HasSize.exists_program` of Compilation.lean translates a circuit into a program. Its statement does not
bound the addresses of the workspace. This file proves the version with a bound,
`HasSize.exists_program_reach`: a circuit of size `s` with outputs `κ` becomes a program that touches only
addresses below `N' + s + #κ + 2`, if all inputs and outputs are below `N'`. The interpreter needs this,
because the addresses are a part of its tables.

The proof is the proof of Compilation.lean, with one more item in each statement.
-/

noncomputable section
open Finset

namespace LocalExpectations
open Source
variable {X κ : Type*} {S : Source X} {s : ℕ}

/-! ### Compilation with a bound for the addresses -/

namespace Program

theorem reach_append (P Q : Program) : reach (P ++ Q) = max (reach P) (reach Q) := by
  induction P with
  | nil => exact (Nat.zero_max _).symm
  | cons i P ih => rw [List.cons_append, reach_cons, reach_cons, ih, max_assoc]

theorem reach_le_iff {P : Program} {N : ℕ} : reach P ≤ N ↔ ∀ i ∈ P, i.reach ≤ N := by
  induction P with
  | nil => simp [reach]
  | cons i P ih => rw [reach_cons, max_le_iff, ih, List.forall_mem_cons]

theorem length_le_cost (P : Program) : P.length ≤ cost P := by
  induction P with
  | nil => exact Nat.zero_le _
  | cons i P ih =>
    have h1 : cost (i :: P) = i.cost + cost P := rfl
    have h2 : 1 ≤ i.cost := by cases i <;> simp [Instr.cost]
    rw [h1, List.length_cons]
    omega

end Program

namespace Reach
open Compile

theorem foldr_max_lt {l : List ℕ} {n : ℕ} (hn : 0 < n) (h : ∀ a ∈ l, a < n) : l.foldr max 0 < n := by
  induction l with
  | nil => exact hn
  | cons a l ih =>
    exact max_lt (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

/-- One step of a computation, as an instruction that writes the new bit to the address `n`. All bits of the
source and all tables are stored below `n`. -/
theorem exists_instr {g : X → Bool} {c : ℕ} (hg : S.Step g c) (A : (X → Bool) → ℕ)
    (B : ℕ × (ℕ → X → Bool) → ℕ) (n : ℕ) (hA : ∀ u ∈ S.wire, A u < n)
        (hB : ∀ p ∈ S.table, B p + 2 ^ p.1 ≤ n) :
    ∃ i : Instr, NoCoin i ∧ i.cost = c ∧ i.reach ≤ n + 1 ∧ ∀ x m, (∀ u ∈ S.wire, m (A u) = u x) →
      (∀ p ∈ S.table, ∀ j < 2 ^ p.1, m (B p + j) = p.2 j x) → i.exec m false = Function.update m n (g x) := by
  cases hg with
  | @gate u v hu hv f =>
    refine ⟨.gate n (A u) (A v) f, noCoin_gate _ _ _ _, rfl, ?_, fun x m h _ =>
    by rw [Instr.exec, h u hu, h v hv]⟩
    have h1 := hA u hu
    have h2 := hA v hv
    change max n (max (A u) (A v)) + 1 ≤ n + 1
    omega
  | @load l T hT a ha hl =>
    refine ⟨.load n (B (l, T)) (a.map A), noCoin_load _ _ _, by rw [Instr.cost, List.length_map, hl], ?_,
      fun x m h h' => ?_⟩
    · have h1 := hB _ hT
      have h2 : (a.map A).foldr max 0 < n :=
          foldr_max_lt ((Nat.two_pow_pos l).trans_le ((Nat.le_add_left _ _).trans h1))
        fun b hb => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
          exact hA u (ha u hu)
      change max (n + 1) (max (B (l, T) + 2 ^ (a.map A).length) ((a.map A).foldr max 0 + 1)) ≤ n + 1
      rw [List.length_map, hl]
      dsimp only at h1
      omega
    · have h1 : m.nat (a.map A) = bitVal (a.map fun u => u x) := by
        rw [Mem.nat_eq_bitVal, List.map_map]
        congr 1
        exact List.map_congr_left fun u hu => h u (ha u hu)
      have h2 : bitVal (a.map fun u => u x) < 2 ^ l := (bitVal_lt _).trans_le (by rw [List.length_map, hl])
      rw [Instr.exec, h1, h' _ hT _ h2]

/-- The main induction of the compilation, with a bound for the addresses. -/
theorem exists_program {T : Set (X → Bool)} (h : Computes S T s) : ∀ (A : (X → Bool) → ℕ)
    (B : ℕ × (ℕ → X → Bool) → ℕ) (n : ℕ), (∀ u ∈ S.wire, A u < n) → (∀ p ∈ S.table, B p + 2 ^ p.1 ≤ n) →
    ∃ (P : Program) (A' : (X → Bool) → ℕ), (∀ i ∈ P, NoCoin i) ∧ P.cost ≤ s ∧ P.reach ≤ n + s ∧
      (∀ u ∈ T, A' u < n + s) ∧
      ∀ x m, (∀ u ∈ S.wire, m (A u) = u x) → (∀ p ∈ S.table, ∀ j < 2 ^ p.1, m (B p + j) = p.2 j x) →
        (∀ u ∈ T, run P m (A' u) = u x) ∧ ∀ a < n, run P m a = m a := by
  classical
  induction h with
  | done h =>
    intro A B n hA _
    exact ⟨[], A, by simp, Nat.zero_le _, Nat.zero_le _, fun u hu =>
        (hA u (h hu)).trans_le (Nat.le_add_right _ _),
      fun x m hm _ => ⟨fun u hu => hm u (h hu), fun _ _ => rfl⟩⟩
  | @step S T s c g hg _ ih =>
    intro A B n hA hB
    obtain ⟨i, hi, hic, hir, hi'⟩ := exists_instr hg A B n hA hB
    have hwire : ∀ u ∈ (S.adjoin {g}).wire, u = g ∨ u ∈ S.wire := by
      rintro u ((hu | hu) | hu)
      exacts [Or.inr (Or.inl hu), Or.inl hu, Or.inr (Or.inr hu)]
    obtain ⟨P, A', hP, hc, hr, hA', hrun⟩ := ih (Function.update A g n) B (n + 1)
      (fun u hu => by
        rcases eq_or_ne u g with rfl | hne
        · rw [Function.update_self]
          exact Nat.lt_succ_self n
        · rw [Function.update_of_ne hne]
          exact (hA u ((hwire u hu).resolve_left hne)).trans (Nat.lt_succ_self n))
      fun p hp => (hB p hp).trans (Nat.le_succ n)
    have hcpos := hg.cost_pos
    refine ⟨i :: P, A', ?_, ?_, ?_, fun u hu => (hA' u hu).trans_le (by omega), fun x m hm hm' => ?_⟩
    · rintro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      exacts [hi, hP j hj]
    · rw [Program.cost, List.map_cons, List.sum_cons, hic, Nat.add_comm]
      exact Nat.add_le_add_right hc c
    · rw [Program.reach_cons, max_le_iff]
      exact ⟨hir.trans (by omega), hr.trans (by omega)⟩
    · have h1 := hrun x (Function.update m n (g x)) (fun u hu => ?_) fun p hp j hj => ?_
      · rw [run, hi' x m hm hm']
        refine ⟨h1.1, fun a ha => ?_⟩
        rw [h1.2 a (ha.trans (Nat.lt_succ_self n)), Function.update_of_ne ha.ne]
      · rcases eq_or_ne u g with rfl | hne
        · rw [Function.update_self, Function.update_self]
        · have h2 := hA u ((hwire u hu).resolve_left hne)
          rw [Function.update_of_ne hne, Function.update_of_ne h2.ne]
          exact hm u ((hwire u hu).resolve_left hne)
      · have h2 := hB p hp
        rw [Function.update_of_ne (by omega)]
        exact hm' p hp j hj

theorem reach_copies {l : List (ℕ × ℕ)} {N : ℕ} (h : ∀ p ∈ l, p.1 < N ∧ p.2 < N) : Program.reach
    (copies l) ≤ N :=
  Program.reach_le_iff.mpr fun i hi => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
    have := h p hp
    change max p.1 (max p.2 p.2) + 1 ≤ N
    omega

end Reach

open Compile

/-- **Compilation with a bound for the addresses.** This is `HasSize.exists_program` with the additional
information that the program touches only addresses below `N' + s + #κ + 2`. -/
theorem HasSize.exists_program_reach [Fintype κ] {M : X → Mem} {N : ℕ} {F : X → κ → Bool}
    (hF : HasSize (Source.memOf M N) s F) {out : κ → ℕ} (hout : Function.Injective out) {N' : ℕ} (hN : N ≤ N')
    (hN' : ∀ k, out k < N') :
    ∃ P : Program, P.cost ≤ s + 2 * Fintype.card κ + 2 ∧ P.reach ≤ N' + s + Fintype.card κ + 2 ∧
      ∀ x m, (∀ a < N, m a = M x a) →
        ∃ m', P.law m = PMF.pure m' ∧ (∀ k, m' (out k) = F x k) ∧ ∀ a < N', (∀ k, a ≠ out k) → m' a = m a :=
        by
  classical
  -- the addresses of the bits and of the tables
  let A : (X → Bool) → ℕ := fun u => if u = fun _ => false then N' else if u = fun _ => true then N' + 1 else
    if h : ∃ a < N, u = fun x => M x a then h.choose else 0
  let B : ℕ × (ℕ → X → Bool) → ℕ := fun p =>
    if h : ∃ base, base + 2 ^ p.1 ≤ N ∧ p.2 = fun i x => M x (base + i) then h.choose else 0
  have hA (u : X → Bool) (hu : u ∈ (Source.memOf M N).wire) : (A u = N' ∧ u = fun _ => false) ∨
      (A u = N' + 1 ∧ u = fun _ => true) ∨ (A u < N ∧ u = fun x => M x (A u)) := by
    by_cases h0 : u = fun _ => false
    · exact Or.inl ⟨if_pos h0, h0⟩
    by_cases h1 : u = fun _ => true
    · exact Or.inr (Or.inl ⟨by simp only [A, if_neg h0, if_pos h1], h1⟩)
    have h2 : ∃ a < N, u = fun x => M x a := by
      rcases hu with hu | ⟨c, rfl⟩
      · exact hu
      · cases c
        exacts [absurd rfl h0, absurd rfl h1]
    have h3 : A u = h2.choose := by simp only [A, if_neg h0, if_neg h1, dif_pos h2]
    rw [h3]
    exact Or.inr (Or.inr h2.choose_spec)
  have hB (p : ℕ × (ℕ → X → Bool)) (hp : p ∈ (Source.memOf M N).table) :
      B p + 2 ^ p.1 ≤ N ∧ p.2 = fun i x => M x (B p + i) := by
    have h3 : B p = hp.choose := dif_pos hp
    rw [h3]
    exact hp.choose_spec
  -- the four parts of the program
  let K : Program := [.gate N' N' N' fun _ _ => false, .gate (N' + 1) N' N' fun _ _ => true]
  obtain ⟨P, A', hP, hPc, hPr, hA', hrun⟩ := Reach.exists_program hF A B (N' + 2)
    (fun u hu => by rcases hA u hu with h | h | h <;> omega) fun p hp => (hB p hp).1.trans (by omega)
  let e := Fintype.equivFin κ
  let l₁ : List (ℕ × ℕ) := univ.toList.map fun k => (N' + 2 + s + e k, A' fun x => F x k)
  let l₂ : List (ℕ × ℕ) := univ.toList.map fun k => (out k, N' + 2 + s + e k)
  have hsrc (k : κ) : A' (fun x => F x k) < N' + 2 + s := hA' _ ⟨k, rfl⟩
  have hno : ∀ i ∈ K ++ (P ++ (copies l₁ ++ copies l₂)), NoCoin i := by
    intro i hi
    simp only [List.mem_append] at hi
    rcases hi with hi | hi | hi | hi
    · simp only [K, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> exact noCoin_gate _ _ _ _
    · exact hP i hi
    · exact noCoin_copies _ i hi
    · exact noCoin_copies _ i hi
  refine ⟨K ++ (P ++ (copies l₁ ++ copies l₂)), ?_, ?_, fun x m hm => ⟨_, Compile.law_eq_pure hno m, ?_⟩⟩
  · rw [Compile.cost_append, Compile.cost_append, Compile.cost_append, cost_copies, cost_copies]
    have h1 : K.cost = 2 := rfl
    have h2 : l₁.length = Fintype.card κ := by simp [l₁, Finset.card_univ]
    have h3 : l₂.length = Fintype.card κ := by simp [l₂, Finset.card_univ]
    omega
  · rw [Program.reach_append, Program.reach_append, Program.reach_append]
    have h1 : K.reach ≤ N' + 2 := by
      refine Program.reach_le_iff.mpr fun i hi => ?_
      simp only [K, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · change max N' (max N' N') + 1 ≤ N' + 2
        omega
      · change max (N' + 1) (max N' N') + 1 ≤ N' + 2
        omega
    have h2 : Program.reach (copies l₁) ≤ N' + s + Fintype.card κ + 2 := Reach.reach_copies fun p hp => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
      have := (e k).isLt
      have := hsrc k
      dsimp only
      omega
    have h3 : Program.reach (copies l₂) ≤ N' + s + Fintype.card κ + 2 := Reach.reach_copies fun p hp => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
      have := (e k).isLt
      have := hN' k
      dsimp only
      omega
    omega
  · rw [run_append, run_append, run_append]
    set m₁ := run K m with hm₁
    have hK (a : ℕ) (ha : a < N') : m₁ a = m a := by
      simp only [hm₁, K, run, Instr.exec]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have hK0 : m₁ N' = false := by
      simp only [hm₁, K, run, Instr.exec]
      rw [Function.update_of_ne (by omega), Function.update_self]
    have hK1 : m₁ (N' + 1) = true := by
      simp only [hm₁, K, run, Instr.exec]
      rw [Function.update_self]
    obtain ⟨h1, h2⟩ := hrun x m₁ (fun u hu => by
      rcases hA u hu with ⟨h, hu'⟩ | ⟨h, hu'⟩ | ⟨h, hu'⟩
      · rw [h, hK0, hu']
      · rw [h, hK1, hu']
      · rw [hK _ (h.trans_le hN), hm _ h]
        exact (congrFun hu' x).symm) fun p hp j hj => by
      have h3 := hB p hp
      rw [hK _ (by omega), hm _ (by omega)]
      exact (congrFun (congrFun h3.2 j) x).symm
    set m₂ := run P m₁
    have h3 : (l₁.map Prod.fst).Nodup := by
      rw [List.map_map]
      refine List.Nodup.map (fun k k' h => ?_) (Finset.nodup_toList _)
      simp only [Function.comp_apply] at h
      exact e.injective (Fin.ext (by omega))
    have h4 : (l₂.map Prod.fst).Nodup := by
      rw [List.map_map]
      exact List.Nodup.map hout (Finset.nodup_toList _)
    have hl₁ (k : κ) : (N' + 2 + s + e k, A' fun x => F x k) ∈ l₁ :=
      List.mem_map.mpr ⟨k, Finset.mem_toList.mpr (mem_univ k), rfl⟩
    have hl₂ (k : κ) : (out k, N' + 2 + s + e k) ∈ l₂ :=
      List.mem_map.mpr ⟨k, Finset.mem_toList.mpr (mem_univ k), rfl⟩
    have h5 (k : κ) : run (copies l₁) m₂ (N' + 2 + s + e k) = F x k := by
      refine (run_copies l₁ m₂ h3 (fun p hp q hq => ?_) _ (hl₁ k)).trans (h1 _ ⟨k, rfl⟩)
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
      have := hsrc j
      simp only
      omega
    refine ⟨fun k => ?_, fun a ha hout' => ?_⟩
    · refine (run_copies l₂ _ h4 (fun p hp q hq => ?_) _ (hl₂ k)).trans (h5 k)
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
      have := hN' i
      simp only
      omega
    · rw [run_copies_of_notMem, run_copies_of_notMem, h2 a (by omega), hK a ha]
      · intro p hp
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
        simp only
        omega
      · intro p hp
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
        exact hout' i

end LocalExpectations
