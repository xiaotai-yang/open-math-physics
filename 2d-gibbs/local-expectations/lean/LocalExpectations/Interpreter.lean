import LocalExpectations.Programs

/-!
# An interpreter for programs

The programs of the machine have no jumps, and their addresses are fixed. But a step of the chain first
chooses a random digit `i` of the label, and then it has to do something that depends on `i`: it reads and
writes other addresses for every `i`. This file constructs a program that can run any one of finitely many
programs `P i`, `i < d`, where the number `i` is stored in the memory.

**Theorem** (`exists_interpreter`). Let the programs `P i` have at most `S` instructions, with addresses
below `2^w`. There are two programs. The first one writes the descriptions of all `P i` to a table, once, at
the cost `S (w + 3)² 2^l`, where `l` is the number of digits of `i`. Afterwards the second one has exactly
the effect of `P i`, including the law of the coins. It costs at most `8 S (w + 3)² (l + 1) + 2 l + 2` bit
operations. A `Routine` is such a pair of programs, together with the set of memories with correct tables.

**How it works.**
* Every instruction writes one bit to one address. `Instr.exec_eq` is this normal form: the address is
  `Instr.target` and the bit is `Instr.value`. A coin, a load and a store are special cases.
* `Instr.code` describes an instruction by `w² + 4 w + 7` bits, `CodeBit w`. `Decode.target` and
  `Decode.value` compute the address and the bit from the description. `Decode.size_target` and
  `Decode.size_value` count the gates.
* For the instruction number `g` the interpreter loads its description from the table at the position `i`,
  computes the address and the bit, and writes the bit to the address (`Interpreter.exists_unit`). This part
  of the program depends on `g`, but not on the programs `P i`.
* `Interpreter.simulate` is the induction over the instructions.
-/

noncomputable section
open Finset
open scoped ENNReal

namespace LocalExpectations
open Source

/-! ### Numbers from digits -/

/-- The number with the binary digits `f 0, …, f (w - 1)`. -/
def ofDigits {w : ℕ} (f : Fin w → Bool) : ℕ := bitVal (List.ofFn f)

section Digits
variable {X : Type*} {S : Source X} {w s : ℕ}

theorem testBit_ofDigits (f : Fin w → Bool) (i : ℕ) :
    (ofDigits f).testBit i = if h : i < w then f ⟨i, h⟩ else false := by
  rw [ofDigits, testBit_bitVal]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
  · exact List.getD_eq_default _ _ (by simpa using h)

theorem ofDigits_lt (f : Fin w → Bool) : ofDigits f < 2 ^ w := by
  have := bitVal_lt (List.ofFn f)
  rwa [List.length_ofFn] at this

theorem ofDigits_testBit {a : ℕ} (h : a < 2 ^ w) : (ofDigits fun i : Fin w => a.testBit i) = a :=
  bitVal_ofFn_testBit h

theorem NatSize.ofDigits {F : X → Fin w → Bool} (hF : HasSize S s F) : NatSize S s fun x => ofDigits (F x) :=
  hF.of_forall fun i => by
    by_cases h : i < w
    · exact Or.inl ⟨⟨i, h⟩, fun x => by rw [testBit_ofDigits, dif_pos h]⟩
    · exact Or.inr ⟨false, fun x => by rw [testBit_ofDigits, dif_neg h]⟩

/-- The bit at a computed address of the memory, also if other bits have been computed already. -/
theorem BitSize.loadOf {M : X → Mem} {N l base : ℕ} (hS : Source.memOf M N ≤ S) (hN : base + 2 ^ l ≤ N)
    {n : X → ℕ}
    (hn : NatSize S s n) (hl : ∀ x, n x < 2 ^ l) : BitSize S (s + (l + 1)) fun x => M x (base + n x) := by
  have hT : (l, fun i x => M x (base + i)) ∈ S.table := hS.2 ⟨base, hN, rfl⟩
  have h := BitSize.load hT (a := fun i x => (n x).testBit i) (hn.wire (κ' := Fin l) fun i => (i : ℕ))
  refine h.congr fun x => ?_
  rw [bitVal_ofFn_testBit (hl x)]

end Digits

/-! ### The normal form of an instruction -/

namespace Instr

/-- Three addresses: the one that is written, and two that are read. For a load the first of the last two is
the base, for a store the first address is the base. -/
def num : Instr → Fin 3 → ℕ
  | gate dst a b _ => ![dst, a, b]
  | coin dst => ![dst, 0, 0]
  | load dst base _ => ![dst, base, 0]
  | store src base _ => ![base, src, 0]

/-- The addresses of the digits of the index of a load or a store. -/
def index : Instr → List ℕ
  | gate _ _ _ _ => []
  | coin _ => []
  | load _ _ addr => addr
  | store _ _ addr => addr

/-- The function of two bits. -/
def fn : Instr → Bool → Bool → Bool
  | gate _ _ _ f => f
  | coin _ => fun u _ => u
  | load _ _ _ => fun u _ => u
  | store _ _ _ => fun u _ => u

/-- Is the instruction a coin, a load, a store? -/
def flag : Instr → Fin 3 → Bool
  | gate _ _ _ _ => ![false, false, false]
  | coin _ => ![true, false, false]
  | load _ _ _ => ![false, true, false]
  | store _ _ _ => ![false, false, true]

/-- The address that the instruction writes. -/
def target (i : Instr) (m : Mem) : ℕ := i.num 0 + if i.flag 2 then m.nat i.index else 0

/-- The bit that the instruction writes. -/
def value (i : Instr) (m : Mem) (c : Bool) : Bool :=
  if i.flag 0 then c else i.fn (m (i.num 1 + if i.flag 1 then m.nat i.index else 0)) (m (i.num 2))

/-- **The normal form.** All four kinds of instructions write one bit to one address. -/
theorem exec_eq (i : Instr) (m : Mem) (c : Bool) :
    i.exec m c = Function.update m (i.target m) (i.value m c) := by
  cases i <;> simp [exec, target, value, num, index, fn, flag]

theorem num_lt (i : Instr) (q : Fin 3) : i.num q < i.reach := by
  cases i <;> fin_cases q <;> simp [num, reach]

theorem index_lt {i : Instr} {a : ℕ} (ha : a ∈ i.index) : a < i.reach := by
  cases i with
  | gate => exact absurd ha List.not_mem_nil
  | coin => exact absurd ha List.not_mem_nil
  | load dst base addr =>
    have h : a ∈ addr := ha
    have := le_foldr_max h
    simp only [reach]
    omega
  | store dst base addr =>
    have h : a ∈ addr := ha
    have := le_foldr_max h
    simp only [reach]
    omega

theorem index_length_le {i : Instr} {w : ℕ} (h : i.reach ≤ 2 ^ w) : i.index.length ≤ w := by
  have key (l : ℕ) (hl : 2 ^ l ≤ 2 ^ w) : l ≤ w := (Nat.pow_le_pow_iff_right (by norm_num)).mp hl
  cases i with
  | gate => exact Nat.zero_le _
  | coin => exact Nat.zero_le _
  | load dst base addr =>
    simp only [reach] at h
    change addr.length ≤ w
    exact key _ (by omega)
  | store dst base addr =>
    simp only [reach] at h
    change addr.length ≤ w
    exact key _ (by omega)

theorem target_lt (i : Instr) (m : Mem) : i.target m < i.reach := by
  cases i with
  | gate => simp [target, num, flag, reach]
  | coin => simp [target, num, flag, reach]
  | load dst base addr => simp [target, num, flag, reach]
  | store dst base addr =>
    have := m.nat_lt addr
    simp [target, num, flag, reach, index]
    omega

end Instr

/-! ### The description of an instruction by bits -/

/-- The names of the bits that describe an instruction with addresses of `w` digits: the digits of the three
addresses, the digits of up to `w` addresses for an index, a bit for each of them that says whether it is
used, the values of the function of two bits, and the three flags. -/
abbrev CodeBit (w : ℕ) := (Fin 3 × Fin w) ⊕ (Fin w × Fin w) ⊕ Fin w ⊕ (Bool × Bool) ⊕ Fin 3

theorem card_codeBit (w : ℕ) : Fintype.card (CodeBit w) = w ^ 2 + 4 * w + 7 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- The description of an instruction. -/
def Instr.code (w : ℕ) (i : Instr) : CodeBit w → Bool :=
  Sum.elim (fun q => (i.num q.1).testBit q.2) <| Sum.elim (fun q => (i.index.getD q.1 0).testBit q.2) <|
    Sum.elim (fun j => decide ((j : ℕ) < i.index.length)) <| Sum.elim (fun q => i.fn q.1 q.2) i.flag

namespace Decode
variable {w : ℕ}

/-- The three addresses of a description. -/
def num (D : CodeBit w → Bool) (q : Fin 3) : ℕ := ofDigits fun i => D (.inl (q, i))

/-- The addresses for an index. -/
def addr (D : CodeBit w → Bool) (j : Fin w) : ℕ := ofDigits fun i => D (.inr (.inl (j, i)))

/-- The index. -/
def index (D : CodeBit w → Bool) (m : Mem) : ℕ :=
  ofDigits fun j => D (.inr (.inr (.inl j))) && m (0 + addr D j)

/-- The function of two bits. -/
def fn (D : CodeBit w → Bool) (u v : Bool) : Bool := D (.inr (.inr (.inr (.inl (u, v)))))

/-- The three flags. -/
def flag (D : CodeBit w → Bool) (q : Fin 3) : Bool := D (.inr (.inr (.inr (.inr q))))

/-- The address that is written. -/
def target (D : CodeBit w → Bool) (m : Mem) : ℕ := num D 0 + if flag D 2 then index D m else 0

/-- The bit that is written. -/
def value (D : CodeBit w → Bool) (m : Mem) (c : Bool) : Bool :=
  if flag D 0 then c else fn D (m (0 + (num D 1 + if flag D 1 then index D m else 0))) (m (0 + num D 2))

section Code
variable {i : Instr} (h : i.reach ≤ 2 ^ w)
include h

theorem num_code (q : Fin 3) : num (i.code w) q = i.num q := ofDigits_testBit ((i.num_lt q).trans_le h)

theorem index_code (m : Mem) : index (i.code w) m = m.nat i.index := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [index, testBit_ofDigits, Mem.testBit_nat]
  have hlen := Instr.index_length_le h
  by_cases hj : j < i.index.length
  · have h1 : addr (i.code w) ⟨j, hj.trans_le hlen⟩ = i.index[j] := by
      have h2 : addr (i.code w) ⟨j, hj.trans_le hlen⟩ = i.index.getD j 0 := by
        change (ofDigits fun k : Fin w => (i.index.getD j 0).testBit k) = _
        refine ofDigits_testBit ?_
        rw [List.getD_eq_getElem _ _ hj]
        exact (Instr.index_lt (List.getElem_mem hj)).trans_le h
      rw [h2, List.getD_eq_getElem _ _ hj]
    rw [dif_pos (hj.trans_le hlen), dif_pos hj, h1, zero_add]
    simp [Instr.code, hj]
  · rw [dif_neg hj]
    split_ifs with h2
    · simp [Instr.code, hj]
    · rfl

theorem target_code (m : Mem) : target (i.code w) m = i.target m := by
  rw [target, num_code h, index_code h]
  rfl

theorem value_code (m : Mem) (c : Bool) : value (i.code w) m c = i.value m c := by
  rw [value, num_code h, num_code h, index_code h, zero_add, zero_add]
  rfl

end Code

theorem num_lt (D : CodeBit w → Bool) (q : Fin 3) : num D q < 2 ^ w := ofDigits_lt _
theorem addr_lt (D : CodeBit w → Bool) (j : Fin w) : addr D j < 2 ^ w := ofDigits_lt _
theorem index_lt (D : CodeBit w → Bool) (m : Mem) : index D m < 2 ^ w := ofDigits_lt _

theorem add_index_lt (D : CodeBit w → Bool) (m : Mem) (q q' : Fin 3) :
    num D q + (if flag D q' then index D m else 0) < 2 ^ (w + 1) := by
  have h1 := num_lt D q
  have h2 := index_lt D m
  have h3 := Nat.two_pow_pos w
  rw [pow_succ]
  split_ifs <;> omega

/-! ### The cost of decoding -/

section Cost
variable {X : Type*} {S : Source X} {M : X → Mem} {N : ℕ} {D : X → CodeBit w → Bool}

theorem size_index (hS : Source.memOf M N ≤ S) (hN : 2 ^ (w + 1) ≤ N) (hD : HasSize S 0 D) :
    NatSize S (w * (w + 2)) fun x => index (D x) (M x) := by
  refine NatSize.ofDigits ?_
  have h1 := HasSize.of_bits (S := S) (F := fun x (j : Fin w) =>
      D x (.inr (.inr (.inl j))) && M x (0 + addr (D x) j))
    (s := fun _ => w + 2) fun j => by
      have h2 : NatSize S 0 fun x => addr (D x) j := NatSize.ofDigits (hD.wire fun i => .inr (.inl (j, i)))
      have h3 := BitSize.loadOf hS (base := 0) (l := w) (by rw [pow_succ] at hN; omega) h2 fun x =>
          addr_lt _ j
      exact ((hD.bit (.inr (.inr (.inl j)))).gate (fun a b => a && b) h3).mono (by beta_reduce; omega)
  simpa using h1

theorem size_add_index (hS : Source.memOf M N ≤ S) (hN : 2 ^ (w + 1) ≤ N) (hD : HasSize S 0 D)
    (q q' : Fin 3) :
    NatSize S (w * (w + 8)) fun x => num (D x) q + if flag (D x) q' then index (D x) (M x) else 0 := by
  have h1 : NatSize S 0 fun x => num (D x) q := NatSize.ofDigits (hD.wire fun i => .inl (q, i))
  have h2 := NatSize.ite_zero (w := w) (hD.bit (.inr (.inr (.inr (.inr q'))))) (size_index hS hN hD)
      fun x => index_lt _ _
  refine (NatSize.add h1 h2 (fun x => num_lt _ q) fun x => ?_).mono (by ring_nf; omega)
  beta_reduce
  split_ifs
  exacts [index_lt _ _, Nat.two_pow_pos w]

theorem size_target (hS : Source.memOf M N ≤ S) (hN : 2 ^ (w + 1) ≤ N) (hD : HasSize S 0 D) :
    NatSize S (w * (w + 8)) fun x => target (D x) (M x) := size_add_index hS hN hD 0 2

theorem size_value (hS : Source.memOf M N ≤ S) (hN : 2 ^ (w + 1) ≤ N) (hD : HasSize S 0 D) {g : X → Bool}
    (hg : BitSize S 0 g) : BitSize S (w * (w + 8) + 2 * w + 15) fun x => value (D x) (M x) (g x) := by
  have hN' : 0 + 2 ^ w ≤ N := by rw [pow_succ] at hN; omega
  have h1 := BitSize.loadOf hS (base := 0) (l := w + 1) (by omega) (size_add_index hS hN hD 1 1)
    fun x => add_index_lt _ _ 1 1
  have h2 : BitSize S (0 + (w + 1)) fun x => M x (0 + num (D x) 2) :=
      BitSize.loadOf hS (base := 0) (l := w) hN'
    (NatSize.ofDigits (hD.wire fun i => .inl ((2 : Fin 3), i))) fun x => num_lt (D x) 2
  have h3 : BitSize S (w * (w + 8) + 2 * w + 12) fun x => fn (D x)
      (M x (0 + (num (D x) 1 + if flag (D x) 1 then index (D x) (M x) else 0))) (M x (0 + num (D x) 2)) := by
    have h4 : BitSize S (w * (w + 8) + (w + 1 + 1) + (0 + (w + 1) + 9)) fun x => fn (D x)
        (M x (0 + (num (D x) 1 + if flag (D x) 1 then index (D x) (M x) else 0))) (M x (0 + num (D x) 2)) :=
            by
      refine h1.share' fun S₁ hS₁ h1' => (h2.mono_source hS₁).share' fun S₂ hS₂ h2' => ?_
      have hu := BitSize.of_mem (wire_subset hS₂ h1')
      have hv := BitSize.of_mem h2'
      have hb (p : Bool × Bool) := ((hD.mono_source hS₁).mono_source hS₂).bit (.inr (.inr (.inr (.inl p))))
      refine ((hu.ite (hv.ite (hb (true, true)) (hb (true, false)))
        (hv.ite (hb (false, true)) (hb (false, false)))).congr fun x => ?_).mono (by omega)
      rw [fn]
      cases M x (0 + (num (D x) 1 + if flag (D x) 1 then index (D x) (M x) else 0)) <;>
        cases M x (0 + num (D x) 2) <;> rfl
    exact h4.mono (by omega)
  exact ((hD.bit (.inr (.inr (.inr (.inr 0))))).ite hg h3).mono (by omega)

end Cost

end Decode

open Program

/-! ### Writing constants -/

/-- Write the bits `t a` to the addresses `a` in the list. -/
def writeConst (l : List ℕ) (t : ℕ → Bool) : Program := l.map fun a => .gate a a a fun _ _ => t a

theorem cost_writeConst (l : List ℕ) (t : ℕ → Bool) : (writeConst l t).cost = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : (writeConst (a :: l) t).cost = 1 + (writeConst l t).cost := rfl
    rw [h, ih, List.length_cons, add_comm]

theorem noCoin_writeConst (l : List ℕ) (t : ℕ → Bool) : (writeConst l t).NoCoin := fun d hd => by
  obtain ⟨a, -, h⟩ := List.mem_map.mp hd
  exact Instr.noConfusion h

theorem det_writeConst (l : List ℕ) (t : ℕ → Bool) (m : Mem) (a : ℕ) :
    (writeConst l t).det m a = if a ∈ l then t a else m a := by
  induction l generalizing m with
  | nil => rfl
  | cons b l ih =>
    have h : (writeConst (b :: l) t).det m = (writeConst l t).det (Function.update m b (t b)) := rfl
    rw [h, ih]
    by_cases ha : a ∈ l
    · rw [if_pos ha, if_pos (List.mem_cons_of_mem b ha)]
    · rw [if_neg ha]
      by_cases hb : a = b
      · rw [hb, Function.update_self, if_pos List.mem_cons_self]
      · rw [Function.update_of_ne hb, if_neg fun h => (List.mem_cons.mp h).elim hb ha]

namespace Interpreter

/-! ### Simulation of programs, instruction by instruction -/

/-- An instruction that changes nothing. -/
def nop : Instr := .gate 0 0 0 fun a _ => a

theorem exec_nop (m : Mem) (c : Bool) : nop.exec m c = m := Function.update_eq_self _ _

theorem law_cons (i : Instr) (P : Program) (m : Mem) :
    law (i :: P) m = (PMF.uniformOfFintype Bool).bind fun c => law P (i.exec m c) := rfl

theorem law_singleton (i : Instr) (m : Mem) : law [i] m = (PMF.uniformOfFintype Bool).map fun c =>
    i.exec m c := rfl

/-- A program can be extended to any larger length. -/
theorem law_pad (P : Program) {n : ℕ} (h : P.length ≤ n) (m : Mem) :
    law ((List.range n).map fun g => P.getD g nop) m = law P m := by
  induction P generalizing n m with
  | nil =>
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, law_cons]
      have h1 : (fun c => law (List.map ((fun g => ([] : Program).getD g nop) ∘ Nat.succ) (List.range n))
          ((([] : Program).getD 0 nop).exec m c)) = fun _ => law [] m := funext fun c => by
        rw [List.getD_nil, exec_nop]
        exact ih (Nat.zero_le _)
      rw [h1, PMF.bind_const]
  | cons i P ih =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by rw [List.length_cons] at h; omega⟩
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, law_cons, law_cons]
    exact congrArg _ (funext fun c => ih (Nat.succ_le_succ_iff.mp h) _)

/-- **Simulation.** The program `Q g` has the effect of the instruction `I g` on the memory below `B`, from
all memories in the set `good`, and it stays in this set. -/
theorem simulate {B : ℕ} {good : Set Mem} (n : ℕ) {Q : ℕ → Program} {I : ℕ → Instr}
    (hI : ∀ g < n, (I g).reach ≤ B)
    (h : ∀ g < n, ∀ m ∈ good, (∀ s ∈ (law (Q g) m).support, s ∈ good) ∧
      (law (Q g) m).map (low B) = (law [I g] m).map (low B)) {m : Mem} (hm : m ∈ good) :
    (∀ s ∈ (law (seq Q n) m).support, s ∈ good) ∧
      (law (seq Q n) m).map (low B) = (law ((List.range n).map I) m).map (low B) := by
  induction n generalizing Q I m with
  | zero =>
    refine ⟨fun s hs => ?_, rfl⟩
    have h1 : s ∈ (PMF.pure m).support := hs
    rw [PMF.mem_support_pure_iff] at h1
    rwa [h1]
  | succ n ih =>
    have h0 := h 0 (Nat.succ_pos n) m hm
    have ih' := fun {s : Mem} (hs : s ∈ good) => ih (Q := fun g => Q (g + 1)) (I :=
        fun g => I (g + 1)) (m := s)
      (fun g hg => hI (g + 1) (Nat.succ_lt_succ hg)) (fun g hg => h (g + 1) (Nat.succ_lt_succ hg)) hs
    rw [seq, law_append]
    constructor
    · intro s hs
      obtain ⟨t, ht, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
      exact (ih' (h0.1 t ht)).1 s hs
    · -- the rest of the program depends on the memory below `B` only
      set rest : Program := (List.range n).map fun g => I (g + 1) with hrest
      have hreach : rest.reach ≤ B := by
        have key : ∀ l : List ℕ, (∀ g ∈ l, g < n) → Program.reach (l.map fun g => I (g + 1)) ≤ B :=
            fun l hl => by
          induction l with
          | nil => exact Nat.zero_le _
          | cons a l ihl =>
            rw [List.map_cons, reach_cons, max_le_iff]
            exact ⟨hI _ (Nat.succ_lt_succ (hl a List.mem_cons_self)), ihl fun g hg =>
                hl g (List.mem_cons_of_mem a hg)⟩
        exact key _ fun g hg => List.mem_range.mp hg
      have hlow (s : Mem) : (law rest s).map (low B) = (law rest (low B s)).map (low B) := by
        conv_lhs => rw [law_eq_map_low hreach s, PMF.map_comp]
        exact congrArg (fun f => PMF.map f _) (funext fun t => low_glue B t s)
      have h1 : ((law (Q 0) m).bind (law (seq (fun g => Q (g + 1)) n))).map (low B) =
          (law (Q 0) m).bind fun s => (law rest (low B s)).map (low B) := by
        rw [PMF.map_bind]
        refine PMF.ext fun a => ?_
        rw [PMF.bind_apply, PMF.bind_apply]
        refine tsum_congr fun s => ?_
        by_cases hs : s ∈ (law (Q 0) m).support
        · rw [(ih' (h0.1 s hs)).2, hlow]
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hs, zero_mul, zero_mul]
      have h2 (p : PMF Mem) : (p.bind fun s => (law rest (low B s)).map (low B)) =
          (p.map (low B)).bind fun s => (law rest s).map (low B) := by rw [PMF.bind_map]; rfl
      rw [h1, h2, h0.2, ← h2, List.range_succ_eq_map, List.map_cons, List.map_map]
      have h3 : law (I 0 :: List.map (I ∘ Nat.succ) (List.range n)) m = (law [I 0] m).bind (law rest) :=
        law_append [I 0] rest m
      rw [h3, PMF.map_bind]
      exact congrArg _ (funext fun s => (hlow s).symm)

/-! ### The layout of the private memory -/

section Layout
variable (w l B : ℕ)

/-- The private copy of the index, `l` digits. -/
def idx : List ℕ := List.range' B l

/-- The block of the table for the bit `k` in the description of the instruction number `g`. The entry
number `i` of the block belongs to the program number `i`. -/
def entry (g : ℕ) (k : CodeBit w) : ℕ :=
  B + l + 1 + (g * Fintype.card (CodeBit w) + Fintype.equivFin (CodeBit w) k) * 2 ^ l

/-- The first address after the table. All addresses with `w + 1` digits are below it. -/
def top (S : ℕ) : ℕ := B + l + 1 + S * Fintype.card (CodeBit w) * 2 ^ l + 2 ^ (w + 1)

/-- The description of the instruction number `g` of the program with the number in the register `idx`. -/
def descr (g : ℕ) (m : Mem) : CodeBit w → Bool := fun k => m (entry w l B g k + m.nat (idx l B))

variable {w l B}

theorem index_lt_card {S g : ℕ} (hg : g < S) (k : CodeBit w) :
    g * Fintype.card (CodeBit w) + Fintype.equivFin (CodeBit w) k + 1 ≤ S * Fintype.card (CodeBit w) := by
  have h1 := (Fintype.equivFin (CodeBit w) k).isLt
  have h2 : (g + 1) * Fintype.card (CodeBit w) ≤ S * Fintype.card (CodeBit w) := Nat.mul_le_mul_right _ hg
  rw [add_mul, one_mul] at h2
  omega

theorem entry_add_le {S g : ℕ} (hg : g < S) (k : CodeBit w) : entry w l B g k + 2 ^ l ≤
    B + l + 1 + S * Fintype.card (CodeBit w) * 2 ^ l := by
  have h1 := Nat.mul_le_mul_right (2 ^ l) (index_lt_card hg k)
  rw [add_mul, one_mul] at h1
  rw [entry]
  omega

theorem idx_lt (m : Mem) : m.nat (idx l B) < 2 ^ l := by
  have := m.nat_lt (idx l B)
  rwa [idx, List.length_range'] at this

theorem mem_idx {a : ℕ} : a ∈ idx l B ↔ B ≤ a ∧ a < B + l := by
  rw [idx, List.mem_range'_1]

/-- The number of bit operations for one instruction. -/
def unitCost (w l : ℕ) : ℕ := 8 * (w + 3) ^ 2 * (l + 1)

/-- **The unit** of the interpreter executes the instruction that is described at the current position of
the table. It is the same for all programs. -/
theorem exists_unit {S g : ℕ} (hg : g < S) : ∃ U : Program, U.cost + 1 ≤ unitCost w l ∧ ∀ m, ∃ m',
    law U m = PMF.pure m' ∧
    ∀ a < top w l B S, m' a = Function.update m (Decode.target (descr w l B g m) m)
      (Decode.value (descr w l B g m) m (m (B + l))) a := by
  have hN : 2 ^ (w + 1) ≤ top w l B S := Nat.le_add_left _ _
  have hdescr : HasSize (Source.mem (top w l B S)) (0 + Fintype.card (CodeBit w) * (l + 1)) fun m =>
      descr w l B g m :=
    HasSize.memLoad id (n := fun m => m.nat (idx l B))
        (fun k => (entry_add_le hg k).trans (Nat.le_add_right _ _))
      (NatSize.mem id fun a ha => by
        rw [mem_idx] at ha
        have := Nat.two_pow_pos (w + 1)
        rw [top]
        omega) idx_lt
  have hv : HasSize (Source.mem (top w l B S)) (0 + Fintype.card (CodeBit w) * (l + 1) +
      (w * (w + 8) + 2 * w + 15))
      fun m (_ : Unit) => Decode.value (descr w l B g m) m (m (B + l)) := by
    refine hdescr.share fun S' hS' hD => ?_
    have h1 := Decode.size_value (M := id) hS' hN hD (g := fun m => m (B + l)) ((BitSize.mem id (by
      have := Nat.two_pow_pos (w + 1)
      rw [top]
      omega)).mono_source hS')
    have h2 := HasSize.of_bits (S := S') (F := fun m (_ : Unit) =>
        Decode.value (descr w l B g m) m (m (B + l)))
      (s := fun _ => w * (w + 8) + 2 * w + 15) fun _ => h1
    simpa using h2
  have ht : NatSize (Source.mem (top w l B S)) (0 + Fintype.card (CodeBit w) * (l + 1) + w * (w + 8))
      fun m => Decode.target (descr w l B g m) m :=
    hdescr.share fun S' hS' hD => Decode.size_target (M := id) hS' hN hD
  obtain ⟨U, hU, h⟩ := hv.exists_program_store (M := id) ht (l :=
      w + 1) (fun m => Decode.add_index_lt _ _ 0 2)
    (base := fun _ => 0) (fun _ _ _ => rfl) le_rfl fun _ => by rw [zero_add]; exact hN
  refine ⟨U, ?_, fun m => ?_⟩
  · refine (Nat.add_le_add_right hU 1).trans ?_
    rw [card_codeBit, unitCost, Fintype.card_unit]
    nlinarith [Nat.zero_le (w ^ 2 * l), Nat.zero_le (w * l)]
  · obtain ⟨m', h1, h2, h3⟩ := h m m fun _ _ => rfl
    refine ⟨m', h1, fun a ha => ?_⟩
    have h4 := h2 ()
    rw [zero_add] at h4
    by_cases hat : a = Decode.target (descr w l B g m) m
    · rw [hat, Function.update_self]
      exact h4
    · rw [Function.update_of_ne hat]
      exact h3 a ha fun _ => by rw [zero_add]; exact hat

end Layout

/-! ### The interpreter -/

section Main
variable {d S w l B : ℕ}

/-- The instruction number `g` of the program number `i`, or an instruction without effect. -/
def instr (P : Fin d → Program) (i g : ℕ) : Instr := if hi : i < d then (P ⟨i, hi⟩).getD g nop else nop

/-- The memories with a correct table. -/
def tableOk (w l B S : ℕ) (P : Fin d → Program) : Set Mem :=
  {m | ∀ i < 2 ^ l, ∀ g < S, ∀ k, m (entry w l B g k + i) = (instr P i g).code w k}

theorem card_codeBit_pos (w : ℕ) : 0 < Fintype.card (CodeBit w) := by rw [card_codeBit]; omega

/-- The bit of the table at the address `a`. -/
def tableBit (w l B : ℕ) (P : Fin d → Program) (a : ℕ) : Bool :=
  (instr P ((a - (B + l + 1)) % 2 ^ l) ((a - (B + l + 1)) / 2 ^ l / Fintype.card (CodeBit w))).code w
    ((Fintype.equivFin (CodeBit w)).symm
      ⟨(a - (B + l + 1)) / 2 ^ l % Fintype.card (CodeBit w), Nat.mod_lt _ (card_codeBit_pos w)⟩)

theorem tableBit_entry (P : Fin d → Program) {i : ℕ} (hi : i < 2 ^ l) (g : ℕ) (k : CodeBit w) :
    tableBit w l B P (entry w l B g k + i) = (instr P i g).code w k := by
  set e := Fintype.equivFin (CodeBit w)
  have h0 : entry w l B g k + i - (B + l + 1) = i + 2 ^ l * (g * Fintype.card (CodeBit w) + e k) := by
    change B + l + 1 + (g * Fintype.card (CodeBit w) + e k) * 2 ^ l + i - (B + l + 1) = _
    rw [mul_comm (2 ^ l)]
    omega
  have h1 : (i + 2 ^ l * (g * Fintype.card (CodeBit w) + e k)) % 2 ^ l = i := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  have h2 : (i + 2 ^ l * (g * Fintype.card (CodeBit w) + e k)) / 2 ^ l = e k +
      Fintype.card (CodeBit w) * g := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos l), Nat.div_eq_of_lt hi, zero_add, mul_comm, add_comm]
  have h3 : (e k + Fintype.card (CodeBit w) * g) / Fintype.card (CodeBit w) = g := by
    rw [Nat.add_mul_div_left _ _ (card_codeBit_pos w), Nat.div_eq_of_lt (e k).isLt, zero_add]
  have h4 : (e k + Fintype.card (CodeBit w) * g) % Fintype.card (CodeBit w) = e k := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (e k).isLt]
  rw [tableBit]
  simp only [h0, h1, h2, h3, h4]
  congr 1
  exact e.symm_apply_apply k

/-- The program that writes the table. -/
def table (w l B S : ℕ) (P : Fin d → Program) : Program :=
  writeConst (List.range' (B + l + 1) (S * Fintype.card (CodeBit w) * 2 ^ l)) (tableBit w l B P)

theorem cost_table (P : Fin d → Program) : (table w l B S P).cost ≤ S * (w + 3) ^ 2 * 2 ^ l := by
  rw [table, cost_writeConst, List.length_range', card_codeBit]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by nlinarith))

theorem law_table (P : Fin d → Program) (m : Mem) : ∃ m' ∈ tableOk w l B S P,
    law (table w l B S P) m = PMF.pure m' ∧ ∀ a < B, m' a = m a := by
  refine ⟨(table w l B S P).det m, fun i hi g hg k => ?_, law_eq_pure (noCoin_writeConst _ _) m,
    fun a ha => ?_⟩
  · have h1 := entry_add_le (l := l) (B := B) hg k
    have h2 : B + l + 1 ≤ entry w l B g k := Nat.le_add_right _ _
    rw [table, det_writeConst, if_pos (by rw [List.mem_range'_1]; omega), tableBit_entry P hi]
  · rw [table, det_writeConst, if_neg (by rw [List.mem_range'_1]; omega)]

/-- An instruction does not see the memory above its reach. -/
theorem exec_congr {i : Instr} (h : i.reach ≤ B) {m m' : Mem} (hm : ∀ a < B, m a = m' a) (c : Bool) :
    ∀ a < B, i.exec m c a = i.exec m' c a := fun a ha => by
  have h1 : m' = glue B m m' := funext fun y => by
    by_cases hy : y < B
    · rw [glue_of_lt hy, hm y hy]
    · rw [glue_of_le (not_lt.mp hy)]
  rw [h1, Instr.exec_glue h, glue_of_lt ha]

/-- One round of the interpreter. -/
theorem round_spec {P : Fin d → Program} {g : ℕ} (hg : g < S) {i : ℕ} (hi : i < 2 ^ l)
    (hB : (instr P i g).reach ≤ B) (hw : (instr P i g).reach ≤ 2 ^ w) {U : Program}
    (hU : ∀ m, ∃ m', law U m = PMF.pure m' ∧ ∀ a < top w l B S, m' a =
      Function.update m (Decode.target (descr w l B g m) m) (Decode.value (descr w l B g m) m (m (B + l))) a)
    {m : Mem} (hm : m ∈ tableOk w l B S P ∧ m.nat (idx l B) = i) :
    (∀ s ∈ (law (.coin (B + l) :: U) m).support, s ∈ tableOk w l B S P ∧ s.nat (idx l B) = i) ∧
      (law (.coin (B + l) :: U) m).map (low B) = (law [instr P i g] m).map (low B) := by
  set I := instr P i g with hI
  -- the memory after the coin
  let mc : Bool → Mem := fun c => Function.update m (B + l) c
  have hmc (c : Bool) {a : ℕ} (ha : a ≠ B + l) : mc c a = m a := Function.update_of_ne ha _ _
  have hidx (c : Bool) : (mc c).nat (idx l B) = i := by
    rw [← hm.2]
    exact Mem.nat_congr fun a ha => hmc c (by rw [mem_idx] at ha; omega)
  have hdescr (c : Bool) : descr w l B g (mc c) = I.code w := funext fun k => by
    rw [descr, hidx, hmc c (by have : B + l + 1 ≤ entry w l B g k := Nat.le_add_right _ _; omega)]
    exact hm.1 i hi g hg k
  have h1 (c : Bool) : ∃ m', law U (mc c) = PMF.pure m' ∧ ∀ a < top w l B S, m' a = I.exec (mc c) c a := by
    obtain ⟨m', h2, h3⟩ := hU (mc c)
    refine ⟨m', h2, fun a ha => ?_⟩
    rw [h3 a ha, hdescr, Decode.target_code hw, Decode.value_code hw, Instr.exec_eq]
    congr 2
    exact Function.update_self _ _ _
  choose m' h2 h3 using h1
  have h4 : law (.coin (B + l) :: U) m = (PMF.uniformOfFintype Bool).map m' := by
    rw [law_cons, ← PMF.bind_pure_comp]
    exact congrArg _ (funext fun c => h2 c)
  have htop : B + l + 1 ≤ top w l B S := by rw [top]; omega
  -- above `B` only the coin has changed
  have h5 (c : Bool) {a : ℕ} (ha : B ≤ a) (ha' : a < top w l B S) (hne : a ≠ B + l) : m' c a = m a := by
    rw [h3 c a ha', Instr.exec_eq, Function.update_of_ne ((I.target_lt _).trans_le (hB.trans ha)).ne',
      hmc c hne]
  rw [h4]
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    refine ⟨fun i' hi' g' hg' k => ?_, ?_⟩
    · have h6 := entry_add_le (l := l) (B := B) hg' k
      have h7 : B + l + 1 ≤ entry w l B g' k := Nat.le_add_right _ _
      rw [h5 c (by omega) (by rw [top]; omega) (by omega)]
      exact hm.1 i' hi' g' hg' k
    · rw [← hm.2]
      exact Mem.nat_congr fun a ha => by
        rw [mem_idx] at ha
        exact h5 c ha.1 (by omega) (by omega)
  · rw [law_singleton, PMF.map_comp, PMF.map_comp]
    refine congrArg (fun f => PMF.map f _) (funext fun c => low_congr fun a ha => ?_)
    rw [h3 c a (by omega)]
    exact exec_congr hB (fun a ha => hmc c (by omega)) c a ha

theorem instr_reach {P : Fin d → Program} {N : ℕ} (hN : ∀ i, (P i).reach ≤ N) (h1 : 1 ≤ N) (i g : ℕ) :
    (instr P i g).reach ≤ N := by
  have hnop : nop.reach ≤ N := h1
  rw [instr]
  split_ifs with hi
  · by_cases hg : g < (P ⟨i, hi⟩).length
    · rw [List.getD_eq_getElem _ _ hg]
      exact (Instr.le_foldr_max (List.mem_map_of_mem (List.getElem_mem hg))).trans (hN ⟨i, hi⟩)
    · rwa [List.getD_eq_default _ _ (not_lt.mp hg)]
  · exact hnop

/-- **A program that needs tables.** The program `init` writes the tables once, to addresses between `B` and
`top`. The memory below `B` belongs to the user. Afterwards the program `run` can be used any number of
times. The set `ok` consists of the memories with correct tables. It only depends on the addresses between
`B` and `top`. -/
structure _root_.LocalExpectations.Routine (B : ℕ) where
  /-- The program that writes the tables. -/
  init : Program
  /-- The program that uses the tables. -/
  run : Program
  /-- Both programs touch only addresses below `top`. -/
  top : ℕ
  /-- The memories with correct tables. -/
  ok : Set Mem
  le_top : B ≤ top
  reach_init : init.reach ≤ top
  reach_run : run.reach ≤ top
  law_init : ∀ m, ∃ m' ∈ ok, init.law m = PMF.pure m' ∧ ∀ a < B, m' a = m a
  ok_congr : ∀ m ∈ ok, ∀ m' : Mem, (∀ a, B ≤ a → a < top → m' a = m a) → m' ∈ ok
  run_mem : ∀ m ∈ ok, ∀ s ∈ (run.law m).support, s ∈ ok

/-- **The interpreter.** Let `P i`, `i < d`, be programs with at most `S` instructions that touch only
addresses below `N ≤ 2^w`. There is a routine that has exactly the effect of `P i` on the memory below `B`,
where `i` is the number in the register `reg`. Writing the tables costs at most `S (w + 3)² 2^l` for a
register with `l` digits, and a run costs at most `8 S (w + 3)² (l + 1) + 2 l + 2`. -/
theorem _root_.LocalExpectations.exists_interpreter {N : ℕ} (P : Fin d → Program) (hS : ∀ i, (P i).length ≤ S)
    (hN : ∀ i, (P i).reach ≤ N) (h1 : 1 ≤ N) (hw : N ≤ 2 ^ w) (hB : N ≤ B) (reg : List ℕ)
    (hreg : ∀ a ∈ reg, a < B) :
    ∃ R : Routine B, R.init.cost ≤ S * (w + 3) ^ 2 * 2 ^ reg.length ∧
      R.run.cost ≤ S * (8 * (w + 3) ^ 2 * (reg.length + 1)) + 2 * reg.length + 2 ∧
      ∀ m ∈ R.ok, ∀ i : Fin d, m.nat reg = i → (R.run.law m).map (low B) = ((P i).law m).map (low B) := by
  set l := reg.length with hl
  -- copy the index
  obtain ⟨C, hC, hC'⟩ := (NatSize.mem id hreg).exists_program (l := idx l B) (N' := top w l B S)
    List.nodup_range' (by rw [top]; omega) (fun a ha => by rw [mem_idx] at ha; rw [top]; omega) (fun m => by
      rw [idx, List.length_range']
      exact m.nat_lt reg)
  -- the units
  have hU (g : ℕ) : ∃ U : Program, g < S → U.cost + 1 ≤ unitCost w l ∧ ∀ m, ∃ m', law U m = PMF.pure m' ∧
      ∀ a < top w l B S, m' a = Function.update m (Decode.target (descr w l B g m) m)
        (Decode.value (descr w l B g m) m (m (B + l))) a := by
    by_cases hg : g < S
    · obtain ⟨U, h⟩ := exists_unit (w := w) (l := l) (B := B) hg
      exact ⟨U, fun _ => h⟩
    · exact ⟨[], fun h => absurd h hg⟩
  choose U hU using hU
  set R : Program := C ++ seq (fun g => .coin (B + l) :: U g) S with hR
  have hreach := fun i => instr_reach hN h1 i
  -- the simulation, for every number in the register
  have key : ∀ m ∈ tableOk w l B S P, (∀ s ∈ (law R m).support, s ∈ tableOk w l B S P) ∧
      ∃ m₁, (∀ a < B, m₁ a = m a) ∧ (law R m).map (low B) =
        (law ((List.range S).map (instr P (m.nat reg))) m₁).map (low B) := fun m hm => by
    obtain ⟨m₁, h2, h3, h4⟩ := hC' m
    have hm₁ : m₁ ∈ {m' | m' ∈ tableOk w l B S P ∧ m'.nat (idx l B) = m.nat reg} := by
      refine ⟨fun i' hi' g hg k => ?_, h3⟩
      have h5 := entry_add_le (l := l) (B := B) hg k
      have h6 : B + l + 1 ≤ entry w l B g k := Nat.le_add_right _ _
      rw [h4 _ (by rw [top]; omega) (by rw [mem_idx]; omega)]
      exact hm i' hi' g hg k
    have h5 := simulate (B := B) S (Q := fun g => .coin (B + l) :: U g) (I := instr P (m.nat reg))
      (fun g _ => (hreach _ g).trans hB) (fun g hg m' hm' => round_spec hg (m.nat_lt reg)
        ((hreach _ g).trans hB) ((hreach _ g).trans hw) (hU g hg).2 hm') hm₁
    rw [hR, law_append, h2, PMF.pure_bind]
    exact ⟨fun s hs => (h5.1 s hs).1, m₁, fun a ha => h4 a (by rw [top]; omega) (by rw [mem_idx]; omega),
      h5.2⟩
  refine ⟨⟨table w l B S P, R, max (top w l B S) (max (table w l B S P).reach R.reach), tableOk w l B S P,
    le_max_of_le_left (by rw [top]; omega), le_max_of_le_right (le_max_left _ _),
    le_max_of_le_right (le_max_right _ _), law_table P, fun m hm m' h i hi g hg k => ?_,
    fun m hm => (key m hm).1⟩, cost_table P, ?_, fun m hm i hi => ?_⟩
  · have h2 := entry_add_le (l := l) (B := B) hg k
    have h3 : B + l + 1 ≤ entry w l B g k := Nat.le_add_right _ _
    rw [h _ (by omega) (lt_max_of_lt_left (by rw [top]; omega))]
    exact hm i hi g hg k
  · have h2 : (seq (fun g => .coin (B + l) :: U g) S).cost ≤ S * unitCost w l := by
      rw [cost_seq]
      calc ∑ j ∈ range S, Program.cost (.coin (B + l) :: U j) ≤ ∑ _ ∈ range S, unitCost w l :=
          sum_le_sum fun j hj => by
            have h3 := (hU j (mem_range.mp hj)).1
            have h4 : Program.cost (.coin (B + l) :: U j) = 1 + (U j).cost := rfl
            omega
        _ = S * unitCost w l := by rw [sum_const, card_range, smul_eq_mul]
    change R.cost ≤ _
    rw [hR, cost_append]
    rw [idx, List.length_range'] at hC
    rw [unitCost] at h2
    omega
  · obtain ⟨-, m₁, h2, h3⟩ := key m hm
    have h6 : instr P (m.nat reg) = fun g => (P i).getD g nop := funext fun g => by
      rw [hi]
      exact dif_pos i.isLt
    refine h3.trans ?_
    rw [h6, law_pad _ (hS i), law_eq_map_low ((hN i).trans hB) m₁, law_eq_map_low ((hN i).trans hB) m,
      PMF.map_comp, PMF.map_comp, low_congr h2]
    exact congrArg (fun f => PMF.map f _) (funext fun t => (low_glue B t m₁).trans (low_glue B t m).symm)

end Main

end Interpreter

end LocalExpectations
