import LocalExpectations.Interpreter
import LocalExpectations.ProgramReach
import LocalExpectations.TotalVariation
import Mathlib.Data.Int.CardIntervalMod

/-!
# Randomized programs from circuits with random bits

A randomized computation is described by a function `F ω m k` of random bits `ω`, of the memory `m`, and of
the name `k` of an output bit. If it has a circuit of size `s`, then it becomes a program of about the same
cost. The circuits are those of Circuits.lean, for the source `Source.withCoins r N`: there are `r` random
bits, and the memory can be read below the address `N`.

* `coins` is the program that tosses coins. The coins are independent and fair, `law_coins`.
* `HasSize.exists_random_program`: the program for one function `F`.
* `exists_select_coins`, `exists_select`: the program for one of the functions `F i`, `i < d`, where `i` is
  stored in the memory. Every `F i` can read and write other addresses. This uses the interpreter.
* `exists_select_random`: the same for a random `i`. Its law is within `d / 2^{r₁}` of the uniform law in
  total variation, if `r₁` coins are used for it (`tv_uniform_mod`).

`Function.extend out f m` is the memory `m` with the bits `f k` at the addresses `out k`. The addresses
below `N` belong to the user, the addresses from `N` to `N₁` are a workspace, and the tables of the
interpreter start at any address `B ≥ N₁`. So several routines can use the same workspace, with their tables
one after the other.
-/

noncomputable section
open Finset
open scoped ENNReal

namespace LocalExpectations
open Source Program

/-! ### Fair coins -/

section Coins
variable {r : ℕ}

/-- The memory `m` with the bits `ω` at the addresses `a, …, a + r - 1`. -/
def setBits (a : ℕ) (ω : Fin r → Bool) (m : Mem) : Mem :=
  fun y => if h : a ≤ y ∧ y < a + r then ω ⟨y - a, by omega⟩ else m y

theorem setBits_add (a : ℕ) (ω : Fin r → Bool) (m : Mem) (j : Fin r) : setBits a ω m (a + j) = ω j := by
  rw [setBits, dif_pos ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt a⟩]
  exact congrArg ω (Fin.ext (Nat.add_sub_cancel_left _ _))

theorem setBits_of_lt {a y : ℕ} (h : y < a) (ω : Fin r → Bool) (m : Mem) : setBits a ω m y = m y :=
  dif_neg (by omega)

theorem setBits_of_le {a y : ℕ} (h : a + r ≤ y) (ω : Fin r → Bool) (m : Mem) : setBits a ω m y = m y :=
  dif_neg (by omega)

theorem nat_setBits (a : ℕ) (ω : Fin r → Bool) (m : Mem) : (setBits a ω m).nat (List.range' a r) =
    ofDigits ω := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Mem.testBit_nat, testBit_ofDigits]
  by_cases hj : j < r
  · rw [dif_pos (by rwa [List.length_range']), dif_pos hj, List.getElem_range', one_mul]
    exact setBits_add a ω m ⟨j, hj⟩
  · rw [dif_neg (by rwa [List.length_range']), dif_neg hj]

/-- **The program that tosses coins**: it writes `r` fair bits to the addresses from `a` on. -/
def coins (a r : ℕ) : Program := (List.range' a r).map Instr.coin

theorem cost_coins (a r : ℕ) : (coins a r).cost = r := by
  rw [coins, cost, List.map_map, show Instr.cost ∘ Instr.coin = fun _ =>
      1 from rfl, List.map_const', List.sum_replicate,
    List.length_range', smul_eq_mul, mul_one]

theorem reach_coins (a r : ℕ) : (coins a r).reach ≤ a + r := reach_le_iff.mpr fun i hi => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hi
  rw [List.mem_range'_1] at hy
  exact hy.2

/-- One more coin. -/
theorem uniform_cons (r : ℕ) : ((PMF.uniformOfFintype Bool).bind fun c =>
    (PMF.uniformOfFintype (Fin r → Bool)).map fun ω => (Fin.cons c ω : Fin (r + 1) → Bool)) =
      PMF.uniformOfFintype (Fin (r + 1) → Bool) := by
  refine PMF.ext fun ω => ?_
  rw [PMF.bind_apply, tsum_eq_single (ω 0)]
  · rw [PMF.map_apply, tsum_eq_single (Fin.tail ω)]
    · rw [if_pos (Fin.cons_self_tail ω).symm, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
        PMF.uniformOfFintype_apply, ← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
      congr 1
      simp only [Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [pow_succ, mul_comm]
    · intro ω' h
      refine if_neg fun h' => h ?_
      rw [h', Fin.tail_cons]
  · intro c hc
    have h1 : ((PMF.uniformOfFintype (Fin r → Bool)).map fun ω => (Fin.cons c ω : Fin (r + 1) → Bool)) ω =
        0 := by
      rw [PMF.map_apply]
      refine ENNReal.tsum_eq_zero.mpr fun ω' => if_neg fun h' => hc ?_
      rw [h', Fin.cons_zero]
    rw [h1, mul_zero]

/-- **The coins are independent and fair.** -/
theorem law_coins (a r : ℕ) (m : Mem) :
    law (coins a r) m = (PMF.uniformOfFintype (Fin r → Bool)).map fun ω => setBits a ω m := by
  induction r generalizing a m with
  | zero =>
    have h : (fun ω : Fin 0 → Bool => setBits a ω m) = Function.const _ m :=
      funext fun ω => funext fun y => dif_neg (by omega)
    rw [h, PMF.map_const]
    rfl
  | succ r ih =>
    have h1 : coins a (r + 1) = .coin a :: coins (a + 1) r := by rw [coins, List.range'_succ]; rfl
    rw [h1, Interpreter.law_cons, ← uniform_cons, PMF.map_bind]
    refine congrArg _ (funext fun c => ?_)
    rw [ih, PMF.map_comp]
    refine congrArg (fun f => PMF.map f _) (funext fun ω => funext fun y => ?_)
    change setBits (a + 1) ω (Function.update m a c) y = setBits a (Fin.cons c ω : Fin (r + 1) → Bool) m y
    rcases lt_trichotomy y a with h | rfl | h
    · rw [setBits_of_lt h, setBits_of_lt (h.trans (Nat.lt_succ_self a)), Function.update_of_ne h.ne]
    · rw [setBits_of_lt (Nat.lt_succ_self y), Function.update_self]
      exact (setBits_add y (Fin.cons c ω : Fin (r + 1) → Bool) m 0).symm
    · obtain ⟨j, rfl⟩ : ∃ j, y = a + 1 + j := ⟨y - (a + 1), by omega⟩
      by_cases hj : j < r
      · have h2 := setBits_add a (Fin.cons c ω : Fin (r + 1) → Bool) m (Fin.succ ⟨j, hj⟩)
        rw [Fin.cons_succ, Fin.val_succ] at h2
        rw [show a + 1 + j = a + (j + 1) by omega, h2, show a + (j + 1) = a + 1 +
            (⟨j, hj⟩ : Fin r) by simp; omega,
          setBits_add]
      · rw [setBits_of_le (by omega), setBits_of_le (by omega), Function.update_of_ne (by omega)]

/-- **A random number modulo `d`** is nearly uniform: the total variation distance is at most `d / 2^r` for
a number with `r` random digits. -/
theorem tv_uniform_mod {d : ℕ} (hd : 0 < d) [Nonempty (Fin d)] (r : ℕ) :
    tv ((PMF.uniformOfFintype (Fin r → Bool)).map fun ω => (⟨ofDigits ω % d, Nat.mod_lt _ hd⟩ : Fin d))
      (PMF.uniformOfFintype (Fin d)) ≤ d / 2 ^ r := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h2 : (0 : ℝ) < 2 ^ r := by positivity
  refine (tv_le_half_sum _ _).trans ?_
  have key (i : Fin d) : |(((PMF.uniformOfFintype (Fin r → Bool)).map fun ω =>
      (⟨ofDigits ω % d, Nat.mod_lt _ hd⟩ : Fin d)) i).toReal - ((PMF.uniformOfFintype (Fin d)) i).toReal| ≤
      1 / 2 ^ r := by
    -- count the numbers in the residue class
    have h3 : #{ω : Fin r → Bool | ofDigits ω % d = i} = (2 ^ r).count (· ≡ i [MOD d]) := by
      rw [Nat.count_eq_card_filter_range]
      refine card_bij (fun ω _ => ofDigits ω) (fun ω hω => ?_) (fun ω _ ω' _ h => ?_) fun a ha => ?_
      · rw [mem_filter, mem_range]
        exact ⟨ofDigits_lt ω, ((mem_filter_univ _).mp hω).trans (Nat.mod_eq_of_lt i.isLt).symm⟩
      · funext j
        have h4 := congrArg (fun n => Nat.testBit n j) h
        simpa [testBit_ofDigits] using h4
      · rw [mem_filter, mem_range] at ha
        refine ⟨fun j => a.testBit j, (mem_filter_univ _).mpr ?_, ofDigits_testBit ha.1⟩
        rw [ofDigits_testBit ha.1]
        exact (show a % d = i % d from ha.2).trans (Nat.mod_eq_of_lt i.isLt)
    rw [Nat.count_modEq_card _ hd] at h3
    have h4 : (((PMF.uniformOfFintype (Fin r → Bool)).map fun ω =>
        (⟨ofDigits ω % d, Nat.mod_lt _ hd⟩ : Fin d)) i).toReal =
        (#{ω : Fin r → Bool | ofDigits ω % d = i} : ℕ) / 2 ^ r := by
      classical
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
          PMF.toOuterMeasure_uniformOfFintype_apply,
        ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Fintype.card_fun,
            Fintype.card_bool,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← Set.toFinset_card]
      congr 3
      ext ω
      simp [Fin.ext_iff]
    rw [h4, h3, PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    -- the quotient of the division
    have h5 := Nat.div_add_mod (2 ^ r) d
    have h6 := Nat.mod_lt (2 ^ r) hd
    set q := 2 ^ r / d
    set t := 2 ^ r % d
    have h7 : (d : ℝ) * q + t = 2 ^ r := by exact_mod_cast h5
    have h8 : (t : ℝ) < d := by exact_mod_cast h6
    have h9 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h10 : ((d : ℝ))⁻¹ * 2 ^ r = q + t / d := by rw [← h7]; field_simp
    have h11 : (t : ℝ) / d ≤ 1 := (div_le_one hd').mpr h8.le
    have h12 : (0 : ℝ) ≤ t / d := by positivity
    have h13 : ∀ e : ℝ, 0 ≤ e → e ≤ 1 → |(q + e) / 2 ^ r - (d : ℝ)⁻¹| ≤ 1 / 2 ^ r := fun e he he1 => by
      have h14 : (q + e) / 2 ^ r - (d : ℝ)⁻¹ = (e - t / d) / 2 ^ r := by
        have h15 : ((d : ℝ))⁻¹ = (q + t / d) / 2 ^ r := by rw [eq_div_iff h2.ne']; exact h10
        rw [h15, ← sub_div]
        congr 1
        ring
      rw [h14, abs_div, abs_of_pos h2]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) h2.le
    split_ifs
    · have := h13 1 zero_le_one le_rfl
      push_cast
      exact this
    · have := h13 0 le_rfl zero_le_one
      push_cast
      exact this
  have h3 := sum_le_sum fun i (_ : i ∈ univ) => key i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div] at h3
  have h4 : (0 : ℝ) ≤ d / 2 ^ r := by positivity
  linarith

end Coins

variable {κ : Type*} [Fintype κ]

/-! ### Computations with random bits -/

/-- A computation from a memory only sees the addresses below `N`. -/
theorem HasSize.memOf_congr {X κ' : Type*} {M : X → Mem} {N s : ℕ} {F : X → κ' → Bool}
    (hF : HasSize (Source.memOf M N) s F) {x x' : X} (h : ∀ a < N, M x a = M x' a) : F x = F x' :=
        funext fun k => by
  have h0 : HasSize (Source.memOf M N) (∑ _ : Unit, s) fun x (_ : Unit) => F x k :=
      HasSize.of_bits fun _ => hF.bit k
  obtain ⟨P, -, h1⟩ := h0.exists_program (out := fun _ => N) (fun _ _ _ => rfl) (Nat.le_succ N) fun _ =>
      Nat.lt_succ_self N
  obtain ⟨m₁, h2, h3, -⟩ := h1 x (M x) fun _ _ => rfl
  obtain ⟨m₂, h4, h5, -⟩ := h1 x' (M x) h
  have h6 : m₁ = m₂ := by
    have h7 : m₁ ∈ (PMF.pure m₂).support := by rw [← h4, h2]; exact (PMF.mem_support_pure_iff _ _).mpr rfl
    exact (PMF.mem_support_pure_iff _ _).mp h7
  rw [← h3 (), ← h5 (), h6]

/-- **Change of the unknown input.** -/
theorem HasSize.comap {X Y κ' : Type*} {S : Source Y} {S' : Source X} (f : X → Y)
    (hb : ∀ u ∈ S.wire, (fun x => u (f x)) ∈ S'.wire)
        (ht : ∀ p ∈ S.table, (p.1, fun i x => p.2 i (f x)) ∈ S'.table)
    {s : ℕ} {F : Y → κ' → Bool} (hF : HasSize S s F) : HasSize S' s fun x => F (f x) := by
  have key : ∀ {S : Source Y} {T : Set (Y → Bool)} {s : ℕ}, Computes S T s → ∀ {S' : Source X},
      (∀ u ∈ S.wire, (fun x => u (f x)) ∈ S'.wire) →
      (∀ p ∈ S.table, (p.1, fun i x => p.2 i (f x)) ∈ S'.table) →
      Computes S' ((fun u x => u (f x)) '' T) s := by
    intro S T s h
    induction h with
    | done h => exact fun hb _ => .done (by rintro _ ⟨u, hu, rfl⟩; exact hb u (h hu))
    | @step S T s c g hg _ ih =>
      intro S' hb ht
      have hg' : S'.Step (fun x => g (f x)) c := by
        cases hg with
        | gate hu hv f' => exact .gate (hb _ hu) (hb _ hv) f'
        | @load l T hT a ha hl =>
          have h1 : S'.Step (fun x =>
              T (bitVal ((a.map fun u x => u (f x)).map fun u => u x)) (f x)) (l + 1) :=
            .load (T := fun i x => T i (f x)) (ht _ hT) (a.map fun u x => u (f x)) (fun u hu => by
              obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
              exact hb v (ha v hv)) (by rw [List.length_map, hl])
          simpa only [List.map_map] using h1
      refine .step hg' (ih (fun u hu => ?_) ht)
      rcases hu with (hu | hu) | hu
      · exact wire_subset (le_adjoin _ _) (hb u (Or.inl hu))
      · rw [hu]
        exact subset_wire_adjoin _ _ rfl
      · exact wire_subset (le_adjoin _ _) (hb u (Or.inr hu))
  refine (key hF hb ht).subset ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨fun y => F y k, ⟨k, rfl⟩, rfl⟩

/-- **Random bits and the memory as a source.** The unknown input is `x = (ω, m)`, where `ω` consists of `r`
random bits and `m` is the memory. A computation can use the random bits, and it can read all addresses of
the memory below `N`. The random bits are stored at the addresses `N, …, N + r - 1`. -/
abbrev Source.withCoins (r N : ℕ) : Source ((Fin r → Bool) × Mem) :=
  Source.memOf (fun x => setBits N x.1 x.2) (N + r)

section WithCoins
variable {r N : ℕ}

/-- A random bit is free. -/
theorem BitSize.coin (j : Fin r) : BitSize (Source.withCoins r N) 0 fun x => x.1 j :=
  (BitSize.mem (fun x : (Fin r → Bool) × Mem => setBits N x.1 x.2)
    (Nat.add_lt_add_left j.isLt N)).congr fun x => (setBits_add N x.1 x.2 j).symm

/-- The number with the random digits is free. -/
theorem NatSize.coins (r N : ℕ) : NatSize (Source.withCoins r N) 0 fun x => LocalExpectations.ofDigits x.1 :=
  NatSize.ofDigits (HasSize.of_mem fun j => (BitSize.coin j).mem_wire)

/-- A computation from the memory below `N` can also be used if there are random bits. -/
theorem HasSize.withCoins {κ' : Type*} {s : ℕ} {F : Mem → κ' → Bool} (hF : HasSize (Source.mem N) s F)
    (r : ℕ) : HasSize (Source.withCoins r N) s fun x => F x.2 := by
  have h1 : HasSize (Source.memOf (fun x : (Fin r → Bool) × Mem => setBits N x.1 x.2) N) s
      fun x => F (setBits N x.1 x.2) := hF.comap (fun x : _ × _ => setBits N x.1 x.2) (fun u hu => by
    rcases hu with ⟨a, ha, rfl⟩ | ⟨c, rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨c, rfl⟩) fun p hp => by
    obtain ⟨base, hbase, h⟩ := hp
    exact ⟨base, hbase, funext fun i => funext fun x => by rw [h]; rfl⟩
  refine (h1.mono_source (Source.memOf_mono _ (Nat.le_add_right N r))).congr fun x k => ?_
  exact congrFun (hF.memOf_congr fun a ha => (setBits_of_lt ha x.1 x.2).symm) k

/-- The number that is stored at addresses below `N` is free. -/
theorem NatSize.withCoins_mem {l : List ℕ} (hl : ∀ a ∈ l, a < N) (r : ℕ) :
    NatSize (Source.withCoins r N) 0 fun x => x.2.nat l :=
  (NatSize.mem (fun x : (Fin r → Bool) × Mem => setBits N x.1 x.2) fun a ha => (hl a ha).trans_le
    (Nat.le_add_right N r)).congr fun x => Mem.nat_congr fun a ha => (setBits_of_lt (hl a ha) x.1 x.2).symm

/-- A number that is computed from the memory below `N` can also be used if there are random bits. -/
theorem NatSize.withCoins {s : ℕ} {n : Mem → ℕ} (hn : NatSize (Source.mem N) s n) (r : ℕ) :
    NatSize (Source.withCoins r N) s fun x => n x.2 := HasSize.withCoins hn r

theorem low_low {N B : ℕ} (h : N ≤ B) (m : Mem) : low N (low B m) = low N m :=
  low_congr fun _ ha => low_of_lt (ha.trans_le h)

/-- **Compilation of a function with random bits.** The program tosses `r` coins and writes the bits `F ω m
k` to the addresses `out k`. The other addresses below `N` do not change. The addresses from `N` on are used
as a workspace. -/
theorem HasSize.exists_random_program {s : ℕ} {F : (Fin r → Bool) → Mem → κ → Bool}
    (hF : HasSize (Source.withCoins r N) s fun x => F x.1 x.2) {out : κ → ℕ} (hout : Function.Injective out)
    (hN : ∀ k, out k < N) :
    ∃ P : Program, P.cost ≤ r + s + 2 * Fintype.card κ + 2 ∧ P.reach ≤ N + r + s + Fintype.card κ + 2 ∧
      ∀ m, (P.law m).map (low N) = (PMF.uniformOfFintype (Fin r → Bool)).map
        fun ω => low N (Function.extend out (F ω m) m) := by
  obtain ⟨Q, hQc, hQr, hQ⟩ := hF.exists_program_reach hout (N' := N + r) le_rfl fun k =>
    (hN k).trans_le (Nat.le_add_right N r)
  refine ⟨coins N r ++ Q, by rw [cost_append, cost_coins]; omega, by
    rw [reach_append]
    exact max_le ((reach_coins N r).trans (by omega)) hQr, fun m => ?_⟩
  have h3 (ω : Fin r → Bool) := hQ (ω, m) (setBits N ω m) fun _ _ => rfl
  choose m₂ h4 h5 h6 using h3
  have h7 : law (coins N r ++ Q) m = (PMF.uniformOfFintype (Fin r → Bool)).map m₂ := by
    rw [law_append, law_coins, PMF.bind_map, ← PMF.bind_pure_comp]
    exact congrArg _ (funext fun ω => h4 ω)
  rw [h7, PMF.map_comp]
  refine congrArg (fun f => PMF.map f _) (funext fun ω => low_congr fun a ha => ?_)
  by_cases hk : ∃ k, out k = a
  · obtain ⟨k, rfl⟩ := hk
    rw [h5 ω k, hout.extend_apply]
  · rw [Function.extend_apply' _ _ _ hk, h6 ω a (ha.trans_le (Nat.le_add_right N r))
      fun k h => hk ⟨k, h.symm⟩, setBits_of_lt ha]

end WithCoins

/-! ### One of many functions, chosen at run time -/

section Select
variable {d r N N₁ B s w : ℕ} {F : Fin d → (Fin r → Bool) → Mem → κ → Bool} {out : Fin d → κ → ℕ}

/-- The number of instructions for one of the functions. -/
def selectSize (κ : Type*) [Fintype κ] (r s : ℕ) : ℕ := r + s + 2 * Fintype.card κ + 2

/-- **Selection of a function at run time.** Let `F i`, `i < d`, be functions of `r` random bits and of the
memory below `N`, with circuits of size `s`. Every `F i` can read and write other addresses. There is a
routine that applies `F i`, where `i` is the number in the register `reg`: it tosses the coins and writes
the bits `F i ω m k` to the addresses `out i k`. The other addresses below `N` do not change. The addresses
between `N` and `N₁` are used as a workspace. -/
theorem exists_select_coins (hF : ∀ i, HasSize (Source.withCoins r N) s fun x => F i x.1 x.2)
    (hout : ∀ i, Function.Injective (out i)) (hN : ∀ i k, out i k < N)
    (hN₁ : N + r + s + Fintype.card κ + 2 ≤ N₁) (hw : N₁ ≤ 2 ^ w) (hB : N₁ ≤ B) (reg : List ℕ)
    (hreg : ∀ a ∈ reg, a < B) :
    ∃ R : Routine B, R.init.cost ≤ selectSize κ r s * (w + 3) ^ 2 * 2 ^ reg.length ∧
      R.run.cost ≤ selectSize κ r s * (8 * (w + 3) ^ 2 * (reg.length + 1)) + 2 * reg.length + 2 ∧
      ∀ m ∈ R.ok, ∀ i : Fin d, m.nat reg = i →
        (R.run.law m).map (low N) = (PMF.uniformOfFintype (Fin r → Bool)).map
          (fun ω => low N (Function.extend (out i) (F i ω m) m)) ∧
        ∀ t ∈ (R.run.law m).support, ∀ a, N₁ ≤ a → a < B → t a = m a := by
  choose P hPc hPr hP using fun i => (hF i).exists_random_program (hout i) (hN i)
  obtain ⟨R, hR1, hR2, hR3⟩ := exists_interpreter (S := selectSize κ r s) P
    (fun i => (length_le_cost (P i)).trans (hPc i)) (fun i => (hPr i).trans hN₁) (by omega) hw hB reg hreg
  refine ⟨R, hR1, hR2, fun m hm i hi => ?_⟩
  have h2 := hR3 m hm i hi
  have hlow (p : PMF Mem) : p.map (low N) = (p.map (low B)).map (low N) := by
    rw [PMF.map_comp]
    exact congrArg (fun f => PMF.map f _) (funext fun t => (low_low (by omega) t).symm)
  refine ⟨by rw [hlow, h2, ← hlow, hP], fun t ht a ha ha' => ?_⟩
  have h8 : low B t ∈ ((R.run.law m).map (low B)).support := (PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩
  rw [h2] at h8
  obtain ⟨t', ht', h9⟩ := (PMF.mem_support_map_iff _ _ _).mp h8
  rw [← low_of_lt (m := t) ha', ← h9, low_of_lt ha']
  exact eq_of_mem_support ((hPr i).trans hN₁) ht' ha

/-- **Selection of a function at run time**, without random bits. -/
theorem exists_select {F : Fin d → Mem → κ → Bool} (hF : ∀ i, HasSize (Source.mem N) s (F i))
    (hout : ∀ i, Function.Injective (out i)) (hN : ∀ i k, out i k < N) (hN₁ : N + s + Fintype.card κ + 2 ≤ N₁)
    (hw : N₁ ≤ 2 ^ w) (hB : N₁ ≤ B) (reg : List ℕ) (hreg : ∀ a ∈ reg, a < B) :
    ∃ R : Routine B, R.init.cost ≤ selectSize κ 0 s * (w + 3) ^ 2 * 2 ^ reg.length ∧
      R.run.cost ≤ selectSize κ 0 s * (8 * (w + 3) ^ 2 * (reg.length + 1)) + 2 * reg.length + 2 ∧
      ∀ m ∈ R.ok, ∀ i : Fin d, m.nat reg = i → ∀ t ∈ (R.run.law m).support,
        (∀ k, t (out i k) = F i m k) ∧ (∀ a < N, (∀ k, a ≠ out i k) → t a = m a) ∧
          ∀ a, N₁ ≤ a → a < B → t a = m a := by
  obtain ⟨R, h1, h2, h3⟩ := exists_select_coins (r := 0) (F := fun i _ => F i)
    (fun i => (hF i).withCoins 0) hout hN (by omega) hw hB reg hreg
  refine ⟨R, h1, h2, fun m hm i hi t ht => ?_⟩
  obtain ⟨h4, h5⟩ := h3 m hm i hi
  have h6 : low N t ∈ ((R.run.law m).map (low N)).support := (PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩
  rw [h4] at h6
  obtain ⟨-, -, h7⟩ := (PMF.mem_support_map_iff _ _ _).mp h6
  have h8 {a : ℕ} (ha : a < N) : t a = Function.extend (out i) (F i m) m a := by
    rw [← low_of_lt (m := t) ha, ← h7, low_of_lt ha]
  refine ⟨fun k => ?_, fun a ha hk => ?_, h5 t ht⟩
  · rw [h8 (hN i k), (hout i).extend_apply]
  · rw [h8 ha, Function.extend_apply' _ _ _ fun ⟨k, hk'⟩ => hk k hk'.symm]

/-- **A random function out of many.** As before, but the index `i < d ≤ 2^l` is random: it is the remainder
modulo `d` of a number with `r₁` random digits, so its law is within `d / 2^{r₁}` of the uniform law in
total variation. -/
theorem exists_select_random [Nonempty (Fin d)]
    (hF : ∀ i, HasSize (Source.withCoins r N) s fun x => F i x.1 x.2)
    (hout : ∀ i, Function.Injective (out i)) (hN : ∀ i k, out i k < N)
    (hN₁ : N + r + s + Fintype.card κ + 2 ≤ N₁) (hw : N₁ ≤ 2 ^ w) (hB : N₁ ≤ B) {l r₁ : ℕ} (hl : d ≤ 2 ^ l)
    (hl' : N + l ≤ N₁) :
    ∃ R : Routine B, R.init.cost ≤ selectSize κ r s * (w + 3) ^ 2 * 2 ^ l ∧
      R.run.cost ≤ selectSize κ r s * (8 * (w + 3) ^ 2 * (l + 1)) + r₁ * (14 * (l + 2) + 1) + 4 * l + 4 ∧
      ∀ m ∈ R.ok,
        tv ((R.run.law m).map (low N)) ((PMF.uniformOfFintype (Fin d)).bind fun i =>
          (PMF.uniformOfFintype (Fin r → Bool)).map fun ω => low N (Function.extend (out i) (F i ω m) m)) ≤
            d / 2 ^ r₁ ∧
        ∀ t ∈ (R.run.law m).support, (∃ i ω, low N t = low N (Function.extend (out i) (F i ω m) m)) ∧
          ∀ a, N₁ ≤ a → a < B → t a = m a := by
  have hd : 0 < d := Fin.pos (Classical.arbitrary (Fin d))
  -- the register for the index is in the workspace
  set reg := List.range' N l with hreg
  have hlen : reg.length = l := List.length_range'
  have hmem {a : ℕ} : a ∈ reg ↔ N ≤ a ∧ a < N + l := by rw [hreg, List.mem_range'_1]
  obtain ⟨R, h1, h2, h3⟩ := exists_select_coins hF hout hN hN₁ hw hB reg fun a ha => by rw [hmem] at ha; omega
  -- the program that computes the index
  set c := R.top with hc
  have hBc : B ≤ c := R.le_top
  have hn : NatSize (Source.mem (c + r₁)) (0 + 0 + r₁ * (14 * (l + 1 + 1))) fun m =>
      m.nat (List.range' c r₁) % d :=
    NatSize.modNat (NatSize.mem id fun a ha => by rw [List.mem_range'_1] at ha; exact ha.2)
      (NatSize.const _ d) (fun m => (m.nat_lt _).trans_le (by rw [List.length_range']))
      (fun _ => by rw [pow_succ]; omega) fun _ => hd
  obtain ⟨D, hD1, hD2⟩ := hn.exists_program (l := reg) List.nodup_range' (N' := c + r₁) le_rfl
    (fun a ha => by rw [hmem] at ha; omega) fun m => (Nat.mod_lt _ hd).trans_le (by rwa [hlen])
  rw [hlen] at hD1 h1 h2
  set E : Program := coins c r₁ ++ D with hE
  -- the memory after this program
  have h4 (m : Mem) (ω : Fin r₁ → Bool) := hD2 (setBits c ω m)
  choose m₁ h5 h6 h7 using h4
  have hlawE (m : Mem) : law E m = (PMF.uniformOfFintype (Fin r₁ → Bool)).map (m₁ m) := by
    rw [hE, law_append, law_coins, PMF.bind_map, ← PMF.bind_pure_comp]
    exact congrArg _ (funext fun ω => h5 m ω)
  have hidx (m : Mem) (ω : Fin r₁ → Bool) : (m₁ m ω).nat reg = ofDigits ω % d := by rw [h6, nat_setBits]
  have hsame (m : Mem) (ω : Fin r₁ → Bool) {a : ℕ} (ha : a < c) (ha' : a ∉ reg) : m₁ m ω a = m a := by
    rw [h7 m ω a (by omega) ha', setBits_of_lt ha]
  have hok (m : Mem) (hm : m ∈ R.ok) (ω : Fin r₁ → Bool) : m₁ m ω ∈ R.ok :=
    R.ok_congr m hm _ fun a ha ha' => hsame m ω ha' fun h => by rw [hmem] at h; omega
  have hlow (m : Mem) (ω : Fin r₁ → Bool) {a : ℕ} (ha : a < N) : m₁ m ω a = m a :=
    hsame m ω (by omega) fun h => by rw [hmem] at h; omega
  -- the result for a given index
  let J : (Fin r₁ → Bool) → Fin d := fun ω => ⟨ofDigits ω % d, Nat.mod_lt _ hd⟩
  have hres (m : Mem) (ω : Fin r₁ → Bool) (i : Fin d) (ω' : Fin r → Bool) :
      low N (Function.extend (out i) (F i ω' (m₁ m ω)) (m₁ m ω)) =
        low N (Function.extend (out i) (F i ω' m) m) := by
    have h8 : F i ω' (m₁ m ω) = F i ω' m := (hF i).memOf_congr (x := (ω', m₁ m ω)) (x' := (ω', m))
      fun a ha => by
      by_cases ha' : a < N
      · rw [setBits_of_lt ha', setBits_of_lt ha']
        exact hlow m ω ha'
      · obtain ⟨j, rfl⟩ : ∃ j : Fin r, a = N + j := ⟨⟨a - N, by omega⟩, by simp; omega⟩
        rw [setBits_add, setBits_add]
    rw [h8]
    refine low_congr fun a ha => ?_
    by_cases hk : ∃ k, out i k = a
    · obtain ⟨k, rfl⟩ := hk
      rw [(hout i).extend_apply, (hout i).extend_apply]
    · rw [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk, hlow m ω ha]
  have hsel (m : Mem) (hm : m ∈ R.ok) (ω : Fin r₁ → Bool) := h3 (m₁ m ω) (hok m hm ω) (J ω) (hidx m ω)
  let K : Mem → Fin d → PMF Mem := fun m i => (PMF.uniformOfFintype (Fin r → Bool)).map fun ω' =>
    low N (Function.extend (out i) (F i ω' m) m)
  have hK (m : Mem) (hm : m ∈ R.ok) (ω : Fin r₁ → Bool) : (R.run.law (m₁ m ω)).map (low N) = K m (J ω) :=
    (hsel m hm ω).1.trans (congrArg (fun f => PMF.map f _) (funext fun ω' => hres m ω (J ω) ω'))
  refine ⟨⟨R.init, E ++ R.run, max c E.reach, R.ok, hBc.trans (le_max_left _ _),
    R.reach_init.trans (le_max_left _ _), ?_, R.law_init,
    fun m hm m' h => R.ok_congr m hm m' fun a ha ha' => h a ha (lt_max_of_lt_left ha'),
    fun m hm t ht => ?_⟩, h1, ?_, fun m hm => ⟨?_, fun t ht => ?_⟩⟩
  · rw [reach_append]
    exact max_le (le_max_right _ _) (R.reach_run.trans (le_max_left _ _))
  · rw [law_append, hlawE, PMF.bind_map] at ht
    obtain ⟨ω, -, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    exact R.run_mem _ (hok m hm ω) t ht
  · change Program.cost (E ++ R.run) ≤ _
    rw [cost_append, hE, cost_append, cost_coins]
    nlinarith
  · change tv ((law (E ++ R.run) m).map (low N)) _ ≤ _
    have h8 : (law (E ++ R.run) m).map (low N) = ((PMF.uniformOfFintype (Fin r₁ → Bool)).map J).bind
        (K m) := by
      rw [law_append, hlawE, PMF.bind_map, PMF.map_bind, PMF.bind_map]
      exact congrArg _ (funext fun ω => hK m hm ω)
    rw [h8]
    exact (tv_bind_left_le _ _ (K m)).trans (tv_uniform_mod hd r₁)
  · change t ∈ (law (E ++ R.run) m).support at ht
    rw [law_append, hlawE, PMF.bind_map] at ht
    obtain ⟨ω, -, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    constructor
    · have h8 : low N t ∈ ((R.run.law (m₁ m ω)).map (low N)).support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩
      rw [hK m hm ω] at h8
      obtain ⟨ω', -, h9⟩ := (PMF.mem_support_map_iff _ _ _).mp h8
      exact ⟨J ω, ω', h9.symm⟩
    · intro a ha ha'
      rw [(hsel m hm ω).2 t ht a ha ha', hsame m ω (by omega) fun h => by rw [hmem] at h; omega]

end Select

end LocalExpectations
