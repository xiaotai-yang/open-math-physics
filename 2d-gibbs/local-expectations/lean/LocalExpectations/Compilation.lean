import LocalExpectations.BinaryNumbers

/-!
# From functions of bits to programs

A computation with few gates becomes a program of the machine in `Machine.lean` with the same cost, up to the
copying of the results.

* `Source.memOf M N` is the memory `M x`, below the address `N`, as a source. `Source.mem N` is the case in
  which the memory itself is the unknown input. `NatSize.mem`: a number that is stored in the memory is free.
* `BitSize.memLoad`, `HasSize.memLoad`: a bit, or a record of bits, at a computed address.
* `HasSize.exists_program`: the compilation. The program has no coins, so the law of the memory after it is a
  point mass. It writes the results to prescribed addresses, which may be among the inputs, and uses a
  workspace above all other addresses. Nothing else changes.
* `HasSize.exists_program_mem`, `NatSize.exists_program`: the special cases for functions of the memory, and
  for one number.
* `HasSize.exists_program_store`: the results are written to a computed address.

The lemmas in the namespace `Compile` describe programs without coins (`run`, `law_eq_pure`), and the parts
of the compiled programs.
-/

noncomputable section
open Finset

namespace LocalExpectations
open Source
variable {X κ κ' J : Type*} {S S' : Source X} {s t r w v : ℕ} {F : X → κ → Bool}

/-! ### Numbers in the memory -/

theorem Mem.nat_eq_bitVal (m : Mem) (l : List ℕ) : m.nat l = bitVal (l.map m) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Mem.nat, List.map_cons, bitVal, ih]

theorem testBit_bitVal (l : List Bool) (i : ℕ) : (bitVal l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [bitVal]
  | cons a l ih =>
    rw [bitVal, Nat.add_comm]
    rcases i with _ | i
    · cases a
      · simp
      · simp
    · rw [Nat.testBit_succ, List.getD_cons_succ, ← ih]
      congr 1
      cases a
      · simp
      · simp only [Bool.toNat_true]
        omega

theorem bitVal_lt (l : List Bool) : bitVal l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitVal]
  | cons a l ih =>
    rw [bitVal, List.length_cons, pow_succ]
    have := Bool.toNat_le a
    omega

theorem bitVal_ofFn_testBit {l a : ℕ} (ha : a < 2 ^ l) :
    bitVal (List.ofFn fun i : Fin l => a.testBit i) = a := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_bitVal]
  by_cases hi : i < l
  · rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  · rw [List.getD_eq_default _ _ (by simpa using hi), testBit_eq_false_of_lt ha (not_lt.mp hi)]

theorem Mem.nat_lt (m : Mem) (l : List ℕ) : m.nat l < 2 ^ l.length := by
  rw [Mem.nat_eq_bitVal]
  exact (bitVal_lt _).trans_le (by rw [List.length_map])

theorem Mem.testBit_nat (m : Mem) (l : List ℕ) (i : ℕ) :
    (m.nat l).testBit i = if h : i < l.length then m l[i] else false := by
  rw [Mem.nat_eq_bitVal, testBit_bitVal]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]
  · exact List.getD_eq_default _ _ (by simpa using h)

/-- A number is stored at the addresses `l` if the memory holds its digits there. -/
theorem Mem.nat_eq_of_testBit {m : Mem} {l : List ℕ} {a : ℕ} (ha : a < 2 ^ l.length)
    (h : ∀ i (hi : i < l.length), m l[i] = a.testBit i) : m.nat l = a := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Mem.testBit_nat]
  split_ifs with hi
  · exact h i hi
  · exact (testBit_eq_false_of_lt ha (not_lt.mp hi)).symm

/-- **The memory as a source.** The memory `M x` depends on the unknown input `x`. A computation can read all
addresses below `N`, also at a computed position inside a block of length `2^l`. -/
def Source.memOf (M : X → Mem) (N : ℕ) : Source X where
  bit := {g | ∃ a < N, g = fun x => M x a}
  table := {p | ∃ base, base + 2 ^ p.1 ≤ N ∧ p.2 = fun i x => M x (base + i)}

/-- The memory itself as the unknown input. -/
abbrev Source.mem (N : ℕ) : Source Mem := Source.memOf id N

theorem Source.memOf_mono (M : X → Mem) {N N' : ℕ} (h : N ≤ N') : Source.memOf M N ≤ Source.memOf M N' :=
  ⟨fun _ ⟨a, ha, hg⟩ => Or.inl ⟨a, ha.trans_le h, hg⟩, fun _ ⟨b, hb, hp⟩ => ⟨b, hb.trans h, hp⟩⟩

theorem BitSize.mem (M : X → Mem) {N a : ℕ} (ha : a < N) : BitSize (Source.memOf M N) 0 fun x => M x a :=
  BitSize.of_mem (Or.inl ⟨a, ha, rfl⟩)

/-- A number that is stored in the memory is free. -/
theorem NatSize.mem (M : X → Mem) {N : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, a < N) :
    NatSize (Source.memOf M N) 0 fun x => (M x).nat l :=
  HasSize.of_mem fun i => by
    by_cases hi : i < l.length
    · refine Or.inl ⟨l[i], hl _ (List.getElem_mem hi), funext fun x => ?_⟩
      rw [Mem.testBit_nat, dif_pos hi]
    · refine Or.inr ⟨false, funext fun x => ?_⟩
      rw [Mem.testBit_nat, dif_neg hi]

/-- The bit at the address `base + n x`, for `n x < 2^l`, costs `l + 1`. -/
theorem BitSize.memLoad (M : X → Mem) {N l base : ℕ} {n : X → ℕ} (hN : base + 2 ^ l ≤ N)
    (hn : NatSize (Source.memOf M N) s n) (hl : ∀ x, n x < 2 ^ l) :
    BitSize (Source.memOf M N) (s + (l + 1)) fun x => M x (base + n x) := by
  have hT : (l, fun i x => M x (base + i)) ∈ (Source.memOf M N).table := ⟨base, hN, rfl⟩
  have h := BitSize.load hT (a := fun i x => (n x).testBit i) (hn.wire (κ' := Fin l) fun i => (i : ℕ))
  refine h.congr fun x => ?_
  rw [bitVal_ofFn_testBit (hl x)]

/-- A record of bits at the computed position `n x < 2^l`. The bit `k` is stored in the block at `base k`. -/
theorem HasSize.memLoad [Fintype κ] (M : X → Mem) {N l : ℕ} {base : κ → ℕ} {n : X → ℕ}
    (hN : ∀ k, base k + 2 ^ l ≤ N) (hn : NatSize (Source.memOf M N) s n) (hl : ∀ x, n x < 2 ^ l) :
    HasSize (Source.memOf M N) (s + Fintype.card κ * (l + 1)) fun x k => M x (base k + n x) := by
  refine hn.share fun S' hS hn' => ?_
  have h := HasSize.of_bits (S := S') (F := fun x k => M x (base k + n x)) (s := fun _ => l + 1) fun k => by
    have hT : (l, fun i x => M x (base k + i)) ∈ S'.table := hS.2 ⟨base k, hN k, rfl⟩
    have h1 := BitSize.load hT (a := fun i x => (n x).testBit i) (hn'.wire (κ' := Fin l) fun i => (i : ℕ))
    refine (h1.congr fun x => ?_).mono (by beta_reduce; omega)
    beta_reduce
    rw [bitVal_ofFn_testBit (hl x)]
  simpa using h

/-! ### Compilation -/

namespace Compile

/-- The instruction does not use its coin. -/
def NoCoin (i : Instr) : Prop := ∀ (m : Mem) (c : Bool), i.exec m c = i.exec m false

/-- The memory after a program without coins. -/
def run : Program → Mem → Mem
  | [], m => m
  | i :: P, m => run P (i.exec m false)

theorem law_eq_pure : ∀ {P : Program}, (∀ i ∈ P, NoCoin i) → ∀ m, P.law m = PMF.pure (run P m)
  | [], _, _ => rfl
  | i :: P, h, m => by
    have h1 (c : Bool) : Program.law P (i.exec m c) = PMF.pure (run P (i.exec m false)) := by
      rw [h i List.mem_cons_self m c]
      exact law_eq_pure (fun j hj => h j (List.mem_cons_of_mem i hj)) _
    rw [Program.law, run]
    simp only [h1]
    exact PMF.bind_const _ _

theorem law_append (P Q : Program) (m : Mem) : (P ++ Q).law m = (P.law m).bind Q.law := by
  induction P generalizing m with
  | nil => exact (PMF.pure_bind _ _).symm
  | cons i P ih =>
    rw [List.cons_append, Program.law, Program.law, PMF.bind_bind]
    exact congrArg _ (funext fun c => ih _)

theorem run_append (P Q : Program) (m : Mem) : run (P ++ Q) m = run Q (run P m) := by
  induction P generalizing m with
  | nil => rfl
  | cons i P ih => exact ih _

theorem noCoin_gate (d a b : ℕ) (f : Bool → Bool → Bool) : NoCoin (.gate d a b f) := fun _ _ => rfl
theorem noCoin_load (d b : ℕ) (l : List ℕ) : NoCoin (.load d b l) := fun _ _ => rfl

theorem cost_append (P Q : Program) : Program.cost (P ++ Q) = P.cost + Q.cost := by
  simp [Program.cost]

/-- One step of a computation, as an instruction that writes the new bit to the address `n`. -/
theorem exists_instr {g : X → Bool} {c : ℕ} (hg : S.Step g c) (A : (X → Bool) → ℕ)
    (B : ℕ × (ℕ → X → Bool) → ℕ) (n : ℕ) :
    ∃ i : Instr, NoCoin i ∧ i.cost = c ∧ ∀ x m, (∀ u ∈ S.wire, m (A u) = u x) →
      (∀ p ∈ S.table, ∀ j < 2 ^ p.1, m (B p + j) = p.2 j x) → i.exec m false = Function.update m n (g x) := by
  cases hg with
  | @gate u v hu hv f =>
    exact ⟨.gate n (A u) (A v) f, noCoin_gate _ _ _ _, rfl, fun x m h _ => by
      rw [Instr.exec, h u hu, h v hv]⟩
  | @load l T hT a ha hl =>
    refine ⟨.load n (B (l, T)) (a.map A), noCoin_load _ _ _, by rw [Instr.cost, List.length_map, hl],
      fun x m h h' => ?_⟩
    have h1 : m.nat (a.map A) = bitVal (a.map fun u => u x) := by
      rw [Mem.nat_eq_bitVal, List.map_map]
      congr 1
      exact List.map_congr_left fun u hu => h u (ha u hu)
    have h2 : bitVal (a.map fun u => u x) < 2 ^ l :=
      (bitVal_lt _).trans_le (by rw [List.length_map, hl])
    rw [Instr.exec, h1, h' _ hT _ h2]

/-- **The main induction.** All bits of the source and all tables are stored below the address `n`. The
program uses the addresses from `n` to `n + s` as a workspace and leaves the memory below `n` unchanged. -/
theorem exists_program {T : Set (X → Bool)} (h : Computes S T s) : ∀ (A : (X → Bool) → ℕ)
    (B : ℕ × (ℕ → X → Bool) → ℕ) (n : ℕ), (∀ u ∈ S.wire, A u < n) → (∀ p ∈ S.table, B p + 2 ^ p.1 ≤ n) →
    ∃ (P : Program) (A' : (X → Bool) → ℕ), (∀ i ∈ P, NoCoin i) ∧ P.cost ≤ s ∧ (∀ u ∈ T, A' u < n + s) ∧
      ∀ x m, (∀ u ∈ S.wire, m (A u) = u x) → (∀ p ∈ S.table, ∀ j < 2 ^ p.1, m (B p + j) = p.2 j x) →
        (∀ u ∈ T, run P m (A' u) = u x) ∧ ∀ a < n, run P m a = m a := by
  classical
  induction h with
  | done h =>
    intro A B n hA _
    exact ⟨[], A, by simp, Nat.zero_le _, fun u hu => (hA u (h hu)).trans_le (Nat.le_add_right _ _),
      fun x m hm _ => ⟨fun u hu => hm u (h hu), fun _ _ => rfl⟩⟩
  | @step S T s c g hg _ ih =>
    intro A B n hA hB
    obtain ⟨i, hi, hic, hi'⟩ := exists_instr hg A B n
    have hwire : ∀ u ∈ (S.adjoin {g}).wire, u = g ∨ u ∈ S.wire := by
      rintro u ((hu | hu) | hu)
      exacts [Or.inr (Or.inl hu), Or.inl hu, Or.inr (Or.inr hu)]
    obtain ⟨P, A', hP, hc, hA', hrun⟩ := ih (Function.update A g n) B (n + 1)
      (fun u hu => by
        rcases eq_or_ne u g with rfl | hne
        · rw [Function.update_self]
          exact Nat.lt_succ_self n
        · rw [Function.update_of_ne hne]
          exact (hA u ((hwire u hu).resolve_left hne)).trans (Nat.lt_succ_self n))
      fun p hp => (hB p hp).trans (Nat.le_succ n)
    have hcpos := hg.cost_pos
    refine ⟨i :: P, A', ?_, ?_, fun u hu => (hA' u hu).trans_le (by omega), fun x m hm hm' => ?_⟩
    · rintro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      exacts [hi, hP j hj]
    · rw [Program.cost, List.map_cons, List.sum_cons, hic, Nat.add_comm]
      exact Nat.add_le_add_right hc c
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

/-- Copy bits from the addresses `p.2` to the addresses `p.1`. -/
def copies (l : List (ℕ × ℕ)) : Program := l.map fun p => .gate p.1 p.2 p.2 fun a _ => a

theorem cost_copies (l : List (ℕ × ℕ)) : (copies l).cost = l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [copies, List.map_cons, Program.cost, List.map_cons, List.sum_cons, List.length_cons, Nat.add_comm]
    exact congrArg (· + 1) ih

theorem noCoin_copies (l : List (ℕ × ℕ)) : ∀ i ∈ copies l, NoCoin i := by
  intro i hi
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
  exact noCoin_gate _ _ _ _

theorem run_copies_of_notMem : ∀ (l : List (ℕ × ℕ)) (m : Mem) (a : ℕ), (∀ p ∈ l, a ≠ p.1) →
    run (copies l) m a = m a
  | [], _, _, _ => rfl
  | p :: l, m, a, h => by
    rw [copies, List.map_cons, run]
    refine (run_copies_of_notMem l _ a fun q hq => h q (List.mem_cons_of_mem p hq)).trans ?_
    rw [Instr.exec, Function.update_of_ne (h p List.mem_cons_self)]

theorem run_copies : ∀ (l : List (ℕ × ℕ)) (m : Mem), (l.map Prod.fst).Nodup →
    (∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.2) → ∀ p ∈ l, run (copies l) m p.1 = m p.2
  | [], _, _, _, p, hp => absurd hp List.not_mem_nil
  | q :: l, m, hn, hd, p, hp => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [copies, List.map_cons, run]
    rcases List.mem_cons.mp hp with rfl | hp'
    · refine (run_copies_of_notMem l _ p.1 fun q hq h => hn.1 (List.mem_map.mpr ⟨q, hq, h.symm⟩)).trans ?_
      rw [Instr.exec, Function.update_self]
    · refine (run_copies l _ hn.2 (fun p hp q hq => hd p (List.mem_cons_of_mem _ hp) q
        (List.mem_cons_of_mem _ hq)) p hp').trans ?_
      rw [Instr.exec, Function.update_of_ne (hd q List.mem_cons_self p hp).symm]

end Compile

open Compile

/-- **Compilation.** A function `F` with `HasSize (memOf M N) s F` is computed by a program without coins, of
cost at most `s + 2 #κ + 2`. The memory is `M x` below the address `N`. The program writes the bits `F x k`
to the prescribed addresses `out k`, also if they are among the inputs. It uses a workspace from the address
`N'` on, and changes nothing else. -/
theorem HasSize.exists_program [Fintype κ] {M : X → Mem} {N : ℕ} (hF : HasSize (Source.memOf M N) s F)
    {out : κ → ℕ} (hout : Function.Injective out) {N' : ℕ} (hN : N ≤ N') (hN' : ∀ k, out k < N') :
    ∃ P : Program, P.cost ≤ s + 2 * Fintype.card κ + 2 ∧ ∀ x m, (∀ a < N, m a = M x a) →
      ∃ m', P.law m = PMF.pure m' ∧ (∀ k, m' (out k) = F x k) ∧ ∀ a < N', (∀ k, a ≠ out k) → m' a = m a := by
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
  obtain ⟨P, A', hP, hPc, hA', hrun⟩ := Compile.exists_program hF A B (N' + 2)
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
  refine ⟨K ++ (P ++ (copies l₁ ++ copies l₂)), ?_, fun x m hm => ⟨_, law_eq_pure hno m, ?_⟩⟩
  · rw [cost_append, cost_append, cost_append, cost_copies, cost_copies]
    have h1 : K.cost = 2 := rfl
    have h2 : l₁.length = Fintype.card κ := by simp [l₁, Finset.card_univ]
    have h3 : l₂.length = Fintype.card κ := by simp [l₂, Finset.card_univ]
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

/-- **Compilation of a function of the memory.** -/
theorem HasSize.exists_program_mem [Fintype κ] {N : ℕ} {F : Mem → κ → Bool} (hF : HasSize (Source.mem N) s F)
    {out : κ → ℕ} (hout : Function.Injective out) {N' : ℕ} (hN : N ≤ N') (hN' : ∀ k, out k < N') :
    ∃ P : Program, P.cost ≤ s + 2 * Fintype.card κ + 2 ∧ ∀ m, ∃ m', P.law m = PMF.pure m' ∧
      (∀ k, m' (out k) = F m k) ∧ ∀ a < N', (∀ k, a ≠ out k) → m' a = m a := by
  obtain ⟨P, h1, h2⟩ := hF.exists_program hout hN hN'
  exact ⟨P, h1, fun m => h2 m m fun _ _ => rfl⟩

/-- **Compilation of a number.** The program writes the lowest digits of `n m` to the addresses in `l`. -/
theorem NatSize.exists_program {N : ℕ} {n : Mem → ℕ} (hn : NatSize (Source.mem N) s n) {l : List ℕ}
    (hl : l.Nodup) {N' : ℕ} (hN : N ≤ N') (hN' : ∀ a ∈ l, a < N') (hw : ∀ m, n m < 2 ^ l.length) :
    ∃ P : Program, P.cost ≤ s + 2 * l.length + 2 ∧ ∀ m, ∃ m', P.law m = PMF.pure m' ∧ m'.nat l = n m ∧
      ∀ a < N', a ∉ l → m' a = m a := by
  obtain ⟨P, h1, h2⟩ := (hn.wire (κ' := Fin l.length) fun i => (i : ℕ)).exists_program_mem
    (out := fun i => l.get i) (List.nodup_iff_injective_get.mp hl) hN fun i => hN' _ (List.get_mem l i)
  refine ⟨P, by simpa using h1, fun m => ?_⟩
  obtain ⟨m', h3, h4, h5⟩ := h2 m
  exact ⟨m', h3, Mem.nat_eq_of_testBit (hw m) fun i hi => h4 ⟨i, hi⟩, fun a ha hal =>
    h5 a ha fun i h => hal (h ▸ List.get_mem l i)⟩

/-! ### Writing at a computed address -/

namespace Compile

/-- Store bits at computed positions: the bit at `p.1` goes to `p.2 + i`, where `i` is stored at `addr`. -/
def stores (addr : List ℕ) (l : List (ℕ × ℕ)) : Program := l.map fun p => .store p.1 p.2 addr

theorem cost_stores (addr : List ℕ) (l : List (ℕ × ℕ)) :
    (stores addr l).cost = l.length * (addr.length + 1) := by
  induction l with
  | nil => simp [stores, Program.cost]
  | cons p l ih =>
    rw [stores, List.map_cons, Program.cost, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
      Nat.one_mul, Nat.add_comm]
    exact congrArg (· + (addr.length + 1)) ih

theorem noCoin_stores (addr : List ℕ) (l : List (ℕ × ℕ)) : ∀ i ∈ stores addr l, NoCoin i := by
  intro i hi
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
  exact fun _ _ => rfl

theorem run_stores_of_notMem (addr : List ℕ) (i : ℕ) : ∀ (l : List (ℕ × ℕ)) (m : Mem), m.nat addr = i →
    (∀ p ∈ l, ∀ b ∈ addr, b ≠ p.2 + i) → ∀ a, (∀ p ∈ l, a ≠ p.2 + i) → run (stores addr l) m a = m a
  | [], _, _, _, _, _ => rfl
  | p :: l, m, hm, hd, a, h => by
    rw [stores, List.map_cons, run]
    have h1 : Mem.nat (Function.update m (p.2 + i) (m p.1)) addr = i := by
      rw [Mem.nat_eq_bitVal] at hm ⊢
      rw [← hm]
      congr 1
      refine List.map_congr_left fun b hb => ?_
      rw [Function.update_of_ne]
      rw [hm]
      exact hd p List.mem_cons_self b hb
    rw [Instr.exec, hm]
    refine (run_stores_of_notMem addr i l _ h1 (fun q hq => hd q (List.mem_cons_of_mem p hq)) a
      fun q hq => h q (List.mem_cons_of_mem p hq)).trans ?_
    rw [Function.update_of_ne (h p List.mem_cons_self)]

theorem run_stores (addr : List ℕ) (i : ℕ) : ∀ (l : List (ℕ × ℕ)) (m : Mem), m.nat addr = i →
    (∀ p ∈ l, ∀ b ∈ addr, b ≠ p.2 + i) → (∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.2 + i) → (l.map Prod.snd).Nodup →
    ∀ p ∈ l, run (stores addr l) m (p.2 + i) = m p.1
  | [], _, _, _, _, _, p, hp => absurd hp List.not_mem_nil
  | q :: l, m, hm, hd, hd', hn, p, hp => by
    have h1 : Mem.nat (Function.update m (q.2 + i) (m q.1)) addr = i := by
      rw [Mem.nat_eq_bitVal] at hm ⊢
      rw [← hm]
      congr 1
      refine List.map_congr_left fun b hb => ?_
      rw [Function.update_of_ne]
      rw [hm]
      exact hd q List.mem_cons_self b hb
    rw [List.map_cons, List.nodup_cons] at hn
    rw [stores, List.map_cons, run, Instr.exec, hm]
    rcases List.mem_cons.mp hp with rfl | hp'
    · refine (run_stores_of_notMem addr i l _ h1 (fun q hq => hd q (List.mem_cons_of_mem _ hq)) _
        fun q hq h => hn.1 (List.mem_map.mpr ⟨q, hq, by omega⟩)).trans ?_
      rw [Function.update_self]
    · refine (run_stores addr i l _ h1 (fun q hq => hd q (List.mem_cons_of_mem _ hq)) (fun p hp q hq =>
        hd' p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)) hn.2 p hp').trans ?_
      rw [Function.update_of_ne]
      exact hd' p hp q List.mem_cons_self

end Compile

/-- **Writing at a computed address.** The program writes the bits `F x k` to the addresses `base k + n x`,
where `n x < 2^l`, and changes nothing else below `N'`. -/
theorem HasSize.exists_program_store [Fintype κ] {M : X → Mem} {N : ℕ} (hF : HasSize (Source.memOf M N) s F)
    {n : X → ℕ} (hn : NatSize (Source.memOf M N) t n) {l : ℕ} (hl : ∀ x, n x < 2 ^ l) {base : κ → ℕ}
    (hbase : Function.Injective base) {N' : ℕ} (hN : N ≤ N') (hN' : ∀ k, base k + 2 ^ l ≤ N') :
    ∃ P : Program, P.cost ≤ s + t + (Fintype.card κ + 2) * (l + 3) ∧ ∀ x m, (∀ a < N, m a = M x a) →
      ∃ m', P.law m = PMF.pure m' ∧ (∀ k, m' (base k + n x) = F x k) ∧
        ∀ a < N', (∀ k, a ≠ base k + n x) → m' a = m a := by
  classical
  let e := Fintype.equivFin κ
  let c := Fintype.card κ
  let out : κ ⊕ Fin l → ℕ := Sum.elim (fun k => N' + e k) fun i => N' + c + i
  have hout : Function.Injective out := by
    rintro (k | i) (k' | i') h
    · simp only [out, Sum.elim_inl, Nat.add_left_cancel_iff] at h
      rw [e.injective (Fin.ext h)]
    · simp only [out, Sum.elim_inl, Sum.elim_inr] at h
      have := (e k).isLt
      omega
    · simp only [out, Sum.elim_inl, Sum.elim_inr] at h
      have := (e k').isLt
      omega
    · simp only [out, Sum.elim_inr, Nat.add_left_cancel_iff] at h
      rw [Fin.ext h]
  obtain ⟨P, hPc, hP⟩ := (hF.prod (hn.wire (κ' := Fin l) fun i => (i : ℕ))).exists_program hout
    (N' := N' + c + l) (by omega) (by
      rintro (k | i)
      · have := (e k).isLt
        simp only [out, Sum.elim_inl]
        omega
      · have := i.isLt
        simp only [out, Sum.elim_inr]
        omega)
  let addr : List ℕ := List.ofFn fun i : Fin l => N' + c + i
  let L : List (ℕ × ℕ) := univ.toList.map fun k => (N' + e k, base k)
  refine ⟨P ++ stores addr L, ?_, fun x m hm => ?_⟩
  · rw [cost_append, cost_stores]
    have h1 : L.length = c := by simp [L, c, Finset.card_univ]
    have h2 : addr.length = l := by simp [addr]
    rw [h1, h2]
    have h3 : Fintype.card (κ ⊕ Fin l) = c + l := by rw [Fintype.card_sum, Fintype.card_fin]
    rw [h3] at hPc
    change _ ≤ s + t + (c + 2) * (l + 3)
    nlinarith
  · obtain ⟨m₁, h1, h2, h3⟩ := hP x m hm
    have hnx := hl x
    have h4 : Mem.nat m₁ addr = n x := by
      rw [Mem.nat_eq_bitVal, List.map_ofFn, ← bitVal_ofFn_testBit (hl x)]
      congr 2
      funext i
      exact h2 (Sum.inr i)
    have hd : ∀ p ∈ L, ∀ b ∈ addr, b ≠ p.2 + n x := by
      rintro p hp b hb
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hb
      have := hN' k
      simp only
      omega
    refine ⟨run (stores addr L) m₁, ?_, fun k => ?_, fun a ha hak => ?_⟩
    · rw [law_append, h1, PMF.pure_bind, law_eq_pure (noCoin_stores _ _)]
    · have h5 := run_stores addr (n x) L m₁ h4 hd (fun p hp q hq => ?_) ?_ (N' + e k, base k)
        (List.mem_map.mpr ⟨k, Finset.mem_toList.mpr (mem_univ k), rfl⟩)
      · exact h5.trans (h2 (Sum.inl k))
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
        have := hN' j
        simp only
        omega
      · rw [List.map_map]
        exact List.Nodup.map hbase (Finset.nodup_toList _)
    · rw [run_stores_of_notMem addr (n x) L m₁ h4 hd a fun p hp => ?_, h3 a (by omega) ?_]
      · rintro (k | i)
        · simp only [out, Sum.elim_inl]
          omega
        · simp only [out, Sum.elim_inr]
          omega
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
        exact hak k

end LocalExpectations
