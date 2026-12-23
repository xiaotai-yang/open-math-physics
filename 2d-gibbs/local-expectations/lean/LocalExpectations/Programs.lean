import LocalExpectations.Compilation
import LocalExpectations.Processes

/-!
# Sequences of programs, frames, and registers

This file collects what the main loop needs about programs of the machine in Machine.lean.

* `Program.law_append`, `Program.cost_append`: two programs, one after the other. `Program.seq P n` is
  `P 0 ++ … ++ P (n - 1)`. Its law is the law of a process, `Program.law_seq`, so the results of
  Processes.lean apply.
* `Program.reach P` is a bound for all addresses that `P` can touch, also for the addresses that are
  computed at run time. `glue N m u` is the memory `m` below the address `N` and the memory `u` from `N` on.
  **The frame lemma** `Program.law_glue`: if `P.reach ≤ N`, then the program neither changes nor uses the
  memory from `N` on. `low N m` is the part of `m` below `N`.
* `Program.det P m` is the memory after a program without coins, `Program.law_eq_pure`.
* `Register.clear` writes zeros, and `Register.addTo` adds one register to another, in place.
-/

noncomputable section
open scoped ENNReal

namespace LocalExpectations

namespace Program
variable {P Q : Program} {m : Mem}

/-! ### Programs one after the other -/

theorem law_append (P Q : Program) (m : Mem) : law (P ++ Q) m = (law P m).bind (law Q) := by
  induction P generalizing m with
  | nil => exact (PMF.pure_bind m (law Q)).symm
  | cons i P ih =>
    rw [List.cons_append, law, law, PMF.bind_bind]
    exact congrArg _ (funext fun c => ih _)

theorem cost_append (P Q : Program) : cost (P ++ Q) = cost P + cost Q := by
  rw [cost, List.map_append, List.sum_append, cost, cost]

/-- The programs `P 0, …, P (n - 1)`, one after the other. -/
def seq (P : ℕ → Program) : ℕ → Program
  | 0 => []
  | n + 1 => P 0 ++ seq (fun j => P (j + 1)) n

/-- **A sequence of programs is a process** on the memories. -/
theorem law_seq (P : ℕ → Program) (n : ℕ) (m : Mem) : law (seq P n) m =
    processLaw n (fun j => law (P j)) m := by
  induction n generalizing P m with
  | zero => rfl
  | succ n ih =>
    rw [seq, law_append, processLaw]
    exact congrArg _ (funext fun s => ih _ s)

theorem cost_seq (P : ℕ → Program) (n : ℕ) : cost (seq P n) = ∑ j ∈ Finset.range n, cost (P j) := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih => rw [seq, cost_append, ih, Finset.sum_range_succ', add_comm]

end Program

/-! ### The reach of a program -/

/-- The memory `m` below the address `N`, and the memory `u` from `N` on. -/
def glue (N : ℕ) (m u : Mem) : Mem := fun a => if a < N then m a else u a

section Glue
variable {N : ℕ} {m m' u u' : Mem} {a : ℕ}

theorem glue_of_lt (h : a < N) : glue N m u a = m a := if_pos h

theorem glue_of_le (h : N ≤ a) : glue N m u a = u a := if_neg (not_lt.mpr h)

@[simp] theorem glue_self (N : ℕ) (m : Mem) : glue N m m = m := funext fun _ => ite_self _

@[simp] theorem glue_glue_left : glue N (glue N m u) u' = glue N m u' := funext fun a => by
  by_cases h : a < N
  · rw [glue_of_lt h, glue_of_lt h, glue_of_lt h]
  · rw [glue_of_le (not_lt.mp h), glue_of_le (not_lt.mp h)]

@[simp] theorem glue_glue_right : glue N m (glue N u u') = glue N m u' := funext fun a => by
  by_cases h : a < N
  · rw [glue_of_lt h, glue_of_lt h]
  · rw [glue_of_le (not_lt.mp h), glue_of_le (not_lt.mp h), glue_of_le (not_lt.mp h)]

theorem update_glue (h : a < N) (c : Bool) :
    Function.update (glue N m u) a c = glue N (Function.update m a c) u := funext fun y => by
  by_cases hy : y = a
  · subst hy
    rw [Function.update_self, glue_of_lt h, Function.update_self]
  · rw [Function.update_of_ne hy]
    by_cases hN : y < N
    · rw [glue_of_lt hN, glue_of_lt hN, Function.update_of_ne hy]
    · rw [glue_of_le (not_lt.mp hN), glue_of_le (not_lt.mp hN)]

/-- A number depends only on its digits. -/
theorem Mem.nat_congr {l : List ℕ} (h : ∀ a ∈ l, m a = m' a) : m.nat l = m'.nat l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [Mem.nat, Mem.nat, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem a hb)]

theorem Mem.fixed_congr {l : List ℕ} (p : ℕ) (h : ∀ a ∈ l, m a = m' a) : m.fixed p l = m'.fixed p l := by
  rw [Mem.fixed, Mem.fixed, Mem.nat_congr h]

end Glue

/-- A bound for all addresses that an instruction can touch, for every content of the memory. -/
def Instr.reach : Instr → ℕ
  | .gate dst a b _ => max dst (max a b) + 1
  | .coin dst => dst + 1
  | .load dst base addr => max (dst + 1) (max (base + 2 ^ addr.length) (addr.foldr max 0 + 1))
  | .store src base addr => max (src + 1) (max (base + 2 ^ addr.length) (addr.foldr max 0 + 1))

/-- **A bound for all addresses that a program can touch**, for every content of the memory. -/
def Program.reach (P : Program) : ℕ := (P.map Instr.reach).foldr max 0

theorem Instr.le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem Instr.exec_glue {i : Instr} {N : ℕ} (h : i.reach ≤ N) (m u : Mem) (c : Bool) :
    i.exec (glue N m u) c = glue N (i.exec m c) u := by
  cases i with
  | gate dst a b f =>
    have h' : max dst (max a b) + 1 ≤ N := h
    rw [Instr.exec, Instr.exec, glue_of_lt (by omega), glue_of_lt (by omega), update_glue (by omega)]
  | coin dst =>
    have h' : dst + 1 ≤ N := h
    exact update_glue (by omega) c
  | load dst base addr =>
    have h' : max (dst + 1) (max (base + 2 ^ addr.length) (addr.foldr max 0 + 1)) ≤ N := h
    have h1 : (glue N m u).nat addr = m.nat addr := Mem.nat_congr fun a ha =>
      glue_of_lt (by have := Instr.le_foldr_max ha; omega)
    have h2 := m.nat_lt addr
    rw [Instr.exec, Instr.exec, h1, glue_of_lt (by omega), update_glue (by omega)]
  | store src base addr =>
    have h' : max (src + 1) (max (base + 2 ^ addr.length) (addr.foldr max 0 + 1)) ≤ N := h
    have h1 : (glue N m u).nat addr = m.nat addr := Mem.nat_congr fun a ha =>
      glue_of_lt (by have := Instr.le_foldr_max ha; omega)
    have h2 := m.nat_lt addr
    rw [Instr.exec, Instr.exec, h1, glue_of_lt (by omega), update_glue (by omega)]

namespace Program

theorem reach_cons (i : Instr) (P : Program) : reach (i :: P) = max i.reach (reach P) := rfl

/-- **The frame lemma.** A program neither changes nor uses the memory from its reach on. -/
theorem law_glue {P : Program} {N : ℕ} (h : P.reach ≤ N) (m u : Mem) :
    law P (glue N m u) = (law P m).map fun s => glue N s u := by
  induction P generalizing m with
  | nil => exact (PMF.pure_map (fun s => glue N s u) m).symm
  | cons i P ih =>
    rw [reach_cons, max_le_iff] at h
    rw [law, law, PMF.map_bind]
    exact congrArg _ (funext fun c => by rw [Instr.exec_glue h.1, ih h.2])

/-- The law of the part of the memory below `N` depends on this part only. -/
theorem law_map_glue {P : Program} {N : ℕ} (h : P.reach ≤ N) (m u v : Mem) :
    (law P (glue N m u)).map (fun s => glue N s v) = (law P m).map fun s => glue N s v := by
  rw [law_glue h, PMF.map_comp]
  exact congrArg (fun f => PMF.map f _) (funext fun s => glue_glue_left)

/-- The memory from `N` on is not changed. -/
theorem eq_of_mem_support {P : Program} {N : ℕ} (h : P.reach ≤ N) {m s : Mem} (hs : s ∈ (law P m).support)
    {a : ℕ}
    (ha : N ≤ a) : s a = m a := by
  have h1 := law_glue h m m
  rw [glue_self] at h1
  rw [h1, PMF.mem_support_map_iff] at hs
  obtain ⟨t, -, rfl⟩ := hs
  exact glue_of_le ha

/-! ### Programs without coins -/

section NoCoin
variable {P Q : Program}

/-- The program does not toss coins. -/
def NoCoin (P : Program) : Prop := ∀ d, Instr.coin d ∉ P

/-- The memory after a program without coins. (A coin would always show `false`.) -/
def det (P : Program) (m : Mem) : Mem := P.foldl (fun s i => i.exec s false) m

theorem det_append (P Q : Program) (m : Mem) : det (P ++ Q) m = det Q (det P m) := List.foldl_append

theorem NoCoin.append (hP : NoCoin P) (hQ : NoCoin Q) : NoCoin (P ++ Q) := fun d hd =>
  (List.mem_append.mp hd).elim (hP d) (hQ d)

/-- **A program without coins** has a certain result. -/
theorem law_eq_pure (h : NoCoin P) (m : Mem) : law P m = PMF.pure (det P m) := by
  induction P generalizing m with
  | nil => rfl
  | cons i P ih =>
    have h1 : ∀ c, i.exec m c = i.exec m false := fun c => by
      cases i with
      | coin d => exact absurd List.mem_cons_self (h d)
      | gate => rfl
      | load => rfl
      | store => rfl
    have h2 := ih (m := i.exec m false) fun d hd => h d (List.mem_cons_of_mem i hd)
    rw [law]
    simp only [h1, h2, PMF.bind_const]
    rfl

end NoCoin

end Program

/-! ### The part of the memory below an address -/

/-- The memory below the address `N`, with zeros from `N` on. -/
def low (N : ℕ) (m : Mem) : Mem := glue N m fun _ => false

section Low
variable {N : ℕ} {m t : Mem} {a : ℕ} {P : Program}

theorem low_of_lt (h : a < N) : low N m a = m a := glue_of_lt h

@[simp] theorem glue_low (N : ℕ) (m : Mem) (u : Mem) : glue N (low N m) u = glue N m u := glue_glue_left

@[simp] theorem low_glue (N : ℕ) (m : Mem) (u : Mem) : low N (glue N m u) = low N m := glue_glue_left

theorem low_congr {m' : Mem} (h : ∀ a < N, m a = m' a) : low N m = low N m' := funext fun a => by
  by_cases ha : a < N
  · rw [low_of_lt ha, low_of_lt ha, h a ha]
  · rw [low, low, glue_of_le (not_lt.mp ha), glue_of_le (not_lt.mp ha)]

namespace Program

/-- The law of a program from `m` in terms of the law from the part of `m` below `N`. -/
theorem law_eq_map_low (h : P.reach ≤ N) (m : Mem) : law P m = (law P (low N m)).map fun s => glue N s m := by
  rw [← law_glue h, glue_low, glue_self]

theorem low_eq_of_mem_support (h : P.reach ≤ N) (ht : t ∈ (law P (low N m)).support) : low N t = t :=
  funext fun a => by
    by_cases ha : a < N
    · exact low_of_lt ha
    · rw [eq_of_mem_support h ht (not_lt.mp ha), low, low, glue_of_le (not_lt.mp ha),
        glue_of_le (not_lt.mp ha)]

/-- The results of a program from `m` below `N` are the results from the part of `m` below `N`. -/
theorem low_mem_support (h : P.reach ≤ N) (ht : t ∈ (law P m).support) : low N t ∈
    (law P (low N m)).support := by
  rw [law_eq_map_low h, PMF.mem_support_map_iff] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  rwa [low_glue, low_eq_of_mem_support h hs]

end Program
end Low

/-! ### Registers -/

namespace Register
open Program

/-- Write zero to a list of addresses. -/
def clear (l : List ℕ) : Program := l.map fun a => .gate a a a fun _ _ => false

theorem cost_clear (l : List ℕ) : (clear l).cost = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : (clear (a :: l)).cost = 1 + (clear l).cost := rfl
    rw [h, ih, List.length_cons, add_comm]

theorem noCoin_clear (l : List ℕ) : (clear l).NoCoin := fun d hd => by
  obtain ⟨a, -, h⟩ := List.mem_map.mp hd
  exact Instr.noConfusion h

theorem det_clear (l : List ℕ) (m : Mem) (a : ℕ) : (clear l).det m a = if a ∈ l then false else m a := by
  induction l generalizing m with
  | nil => rfl
  | cons b l ih =>
    have h : (clear (b :: l)).det m = (clear l).det (Function.update m b false) := rfl
    rw [h, ih]
    by_cases ha : a ∈ l
    · rw [if_pos ha, if_pos (List.mem_cons_of_mem b ha)]
    · rw [if_neg ha]
      by_cases hb : a = b
      · rw [hb, Function.update_self, if_pos List.mem_cons_self]
      · rw [Function.update_of_ne hb, if_neg fun h => (List.mem_cons.mp h).elim hb ha]

theorem _root_.LocalExpectations.Mem.nat_eq_zero {m : Mem} {l : List ℕ} (h : ∀ a ∈ l, m a = false) :
    m.nat l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Mem.nat, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem a hb)]; rfl

theorem nat_clear (l : List ℕ) (m : Mem) : ((clear l).det m).nat l = 0 :=
  Mem.nat_eq_zero fun a ha => by rw [det_clear, if_pos ha]

/-- One digit of an addition: the digit at `a` becomes the last digit of the sum of the digits at `a`, `b`
and `c`, and `c` receives the carry. The addresses `t` and `u` are used for intermediate results. -/
def fullAdder (c t u a b : ℕ) : Program :=
  [.gate t a b xor, .gate u a b and, .gate a t c xor, .gate t t c and, .gate c t u or]

theorem det_fullAdder {c t u a b : ℕ} {m : Mem} (hca : c ≠ a) (hct : c ≠ t) (hcu : c ≠ u) (hta : t ≠ a)
    (htb : t ≠ b)
    (htu : t ≠ u) (hua : u ≠ a) :
    ((fullAdder c t u a b).det m a).toNat + 2 * ((fullAdder c t u a b).det m c).toNat =
        (m a).toNat + (m b).toNat + (m c).toNat ∧
      ∀ y, y ≠ a → y ≠ c → y ≠ t → y ≠ u → (fullAdder c t u a b).det m y = m y := by
  constructor
  · simp only [fullAdder, det, List.foldl, Instr.exec, Function.update_self, Function.update_of_ne hca.symm,
      Function.update_of_ne hca, Function.update_of_ne hct, Function.update_of_ne hcu,
      Function.update_of_ne hta.symm,
      Function.update_of_ne htb.symm, Function.update_of_ne htu, Function.update_of_ne hua,
          Function.update_of_ne hta,
      Function.update_of_ne htu.symm]
    cases m a <;> cases m b <;> cases m c <;> rfl
  · intro y h1 h2 h3 h4
    simp only [fullAdder, det, List.foldl, Instr.exec, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne h3, Function.update_of_ne h4]

/-- Addition with a carry at `c`: the number with the digits at the second list is added to the number with
the digits at the first list. If the second list is shorter, the missing digits are read at the address `z`.
-/
def addTo (c t u z : ℕ) : List ℕ → List ℕ → Program
  | [], _ => []
  | a :: l, [] => fullAdder c t u a z ++ addTo c t u z l []
  | a :: l, b :: l' => fullAdder c t u a b ++ addTo c t u z l l'

theorem cost_addTo (c t u z : ℕ) (l l' : List ℕ) : (addTo c t u z l l').cost = 5 * l.length := by
  induction l generalizing l' with
  | nil => rfl
  | cons a l ih =>
    have h (b : ℕ) : (fullAdder c t u a b).cost = 5 := rfl
    cases l' <;> rw [addTo, cost_append, h, ih, List.length_cons] <;> ring

theorem noCoin_addTo (c t u z : ℕ) (l l' : List ℕ) : (addTo c t u z l l').NoCoin := by
  have h (a b : ℕ) : (fullAdder c t u a b).NoCoin := fun d hd => by simp [fullAdder] at hd
  induction l generalizing l' with
  | nil => exact fun d hd => absurd hd List.not_mem_nil
  | cons a l ih => cases l' <;> exact (h _ _).append (ih _)

/-- **Addition in place.** The addresses in the first list are different from each other and from all other
addresses. The digit at `z` is zero. -/
theorem det_addTo {c t u z : ℕ} (hct : c ≠ t) (hcu : c ≠ u) (htu : t ≠ u) (hzc : z ≠ c) (hzt : z ≠ t)
    (hzu : z ≠ u)
    {l l' : List ℕ} (hl : l.Nodup) (hc : c ∉ l) (ht : t ∉ l) (hu : u ∉ l) (hz : z ∉ l)
    (hl' : ∀ b ∈ l', b ∉ l ∧ b ≠ c ∧ b ≠ t ∧ b ≠ u) (hle : l'.length ≤ l.length) {m : Mem}
        (h0 : m z = false) :
    ((addTo c t u z l l').det m).nat l + 2 ^ l.length * ((addTo c t u z l l').det m c).toNat =
        m.nat l + m.nat l' + (m c).toNat ∧
      ∀ y, y ∉ l → y ≠ c → y ≠ t → y ≠ u → (addTo c t u z l l').det m y = m y := by
  induction l generalizing l' m with
  | nil =>
    have h1 : l' = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hle)
    subst h1
    exact ⟨by simp [addTo, det, Mem.nat], fun y _ _ _ _ => rfl⟩
  | cons a l ih =>
    have hal : a ∉ l := (List.nodup_cons.mp hl).1
    have hne {y : ℕ} (h : y ∉ a :: l) : y ≠ a ∧ y ∉ l := ⟨fun e => h (e ▸ List.mem_cons_self),
      fun e => h (List.mem_cons_of_mem a e)⟩
    -- the first digit `b` and the other digits `l''` of the second number
    have key : ∀ (b : ℕ) (l'' : List ℕ), b ≠ a → b ≠ t → (∀ y ∈ l'', y ∉ a :: l ∧ y ≠ c ∧ y ≠ t ∧ y ≠ u) →
        l''.length ≤ l.length → ((addTo c t u z l l'').det ((fullAdder c t u a b).det m)).nat (a :: l) +
          2 ^ (a :: l).length * ((addTo c t u z l l'').det ((fullAdder c t u a b).det m) c).toNat =
            m.nat (a :: l) + ((m b).toNat + 2 * m.nat l'') + (m c).toNat ∧
          ∀ y, y ∉ a :: l → y ≠ c → y ≠ t → y ≠ u →
            (addTo c t u z l l'').det ((fullAdder c t u a b).det m) y = m y :=
            fun b l'' hba hbt hl'' hle' => by
      obtain ⟨h1, h2⟩ := det_fullAdder (m := m) (b := b) (hne hc).1 hct hcu (hne ht).1 hbt.symm htu (hne hu).1
      set m₁ := (fullAdder c t u a b).det m with hm₁
      obtain ⟨h3, h4⟩ := ih (l' := l'') (m := m₁) (List.nodup_cons.mp hl).2 (hne hc).2 (hne ht).2 (hne hu).2
          (hne hz).2
        (fun y hy => ⟨(hne (hl'' y hy).1).2, (hl'' y hy).2⟩) hle' (by rw [h2 z (hne hz).1 hzc hzt hzu, h0])
      have h5 : m₁.nat l = m.nat l := Mem.nat_congr fun y hy =>
          h2 y (fun e => hal (e ▸ hy)) (fun e => (hne hc).2 (e ▸ hy))
        (fun e => (hne ht).2 (e ▸ hy)) fun e => (hne hu).2 (e ▸ hy)
      have h6 : m₁.nat l'' = m.nat l'' := Mem.nat_congr fun y hy =>
        h2 y (hne (hl'' y hy).1).1 (hl'' y hy).2.1 (hl'' y hy).2.2.1 (hl'' y hy).2.2.2
      have h7 := h4 a hal (hne hc).1.symm (hne ht).1.symm (hne hu).1.symm
      refine ⟨?_, fun y hy h8 h9 h10 => (h4 y (hne hy).2 h8 h9 h10).trans (h2 y (hne hy).1 h8 h9 h10)⟩
      rw [Mem.nat, h7, List.length_cons, pow_succ, Mem.nat]
      rw [h5, h6] at h3
      linarith
    cases l' with
    | nil =>
      have := key z [] (hne hz).1 hzt (fun y hy => absurd hy List.not_mem_nil) (Nat.zero_le _)
      rw [h0] at this
      simpa [addTo, det_append, Mem.nat] using this
    | cons b l' =>
      have hb := hl' b List.mem_cons_self
      have := key b l' (hne hb.1).1 hb.2.2.1 (fun y hy => hl' y (List.mem_cons_of_mem b hy))
        (Nat.succ_le_succ_iff.mp hle)
      rw [addTo, det_append]
      exact this

end Register

end LocalExpectations
