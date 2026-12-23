import GibbsDepth.ClassicalCircuits

/-!
# Classical computation in polylogarithmic depth

`Fast L N k a b f`: the function `f` is evaluated in depth `L ^ k` with `N * L ^ k` blanks. The number `L`
is at least a constant times the logarithm of the size of the problem (`LogScale q L`), and `N` is a bound
for the number of records (`Records L N`, that is `N ≤ 2 ^ L`). `logSize q N b` is a possible choice for
`N` records of `b` letters. The rules only change the exponent `k`, and functions of one record have
`N = 1`. `Fast.computes` turns the evaluation into a clean one.

* `Fast.of_runs`, `Fast.mono_exp`, `Fast.mono_scale`: from explicit costs, and larger costs.
* `Fast.comp`, `Fast.pair`, `Fast.bind`, `Fast.loop`, `Fast.trajectory`: composition and loops.
* `Fast.wire_in`, `Fast.wire_out`: other forms of the input and the result, without costs. `Fast.read`:
  every letter of the result is a letter of the input. `Fast.digitwise`: every letter of the result depends
  on few letters. `Fast.small`: any function on few letters. `Fast.const`, `Fast.ite`: constants and case
  distinctions.
* `Fast.map`, `Fast.map_comp`, `Fast.zip`, `Fast.select`, `Fast.shared`, `Fast.union`, `Fast.layer`:
  arrays.
* `Fast.is_some`, `Fast.mk_some`, `Fast.of_some`, `Fast.map_mk`: optional values.
-/

noncomputable section
open Matrix Finset

namespace GibbsDepth
open WordPhase (synthDepth synthDepth_mono one_ne_zero_letter)

/-! ### Polylogarithmic cost -/

/-- The number `L` is larger than the depth of every function on at most 16 letters. In applications it is
a constant, which depends on `q`, times the logarithm of the size of the problem. -/
class LogScale (q L : ℕ) : Prop where
  synth_le : synthDepth q 16 ≤ L

/-- The number `N` is a bound for the number of records. -/
class Records (L N : ℕ) : Prop where
  pos : 1 ≤ N
  le : N ≤ 2 ^ L

instance (L : ℕ) : Records L 1 := ⟨le_rfl, Nat.one_le_two_pow⟩

section Fast
variable {q : ℕ} [NeZero q] {α β γ δ κ : Type*} {a : Code q α} {b : Code q β} {c : Code q γ}
  {L N N' k k' k₁ k₂ : ℕ} {f : α → β}

/-- **Polylogarithmic cost.** The function is evaluated in depth `L ^ k` with `N * L ^ k` blanks. -/
def Fast (L N k : ℕ) (a : Code q α) (b : Code q β) (f : α → β) : Prop := Runs (L ^ k) (N * L ^ k) a b f

theorem LogScale.le (q L : ℕ) [NeZero q] [h : LogScale q L] : 144 ≤ L := by
  refine le_trans ?_ h.synth_le
  have h1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (NeZero.pos q)
  calc 144 = 144 ^ 1 := (pow_one _).symm
    _ ≤ 144 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    _ ≤ (144 * q ^ 2) ^ 16 := Nat.pow_le_pow_left (by omega) _

namespace Fast
variable [hL : LogScale q L]

include hL in
theorem mono (h : Fast L N k a b f) (hk : k ≤ k') (hN : N ≤ N') : Fast L N' k' a b f := by
  have h1 := LogScale.le q L
  have h2 : L ^ k ≤ L ^ k' := Nat.pow_le_pow_right (by omega) hk
  exact Runs.mono h h2 (Nat.mul_le_mul hN h2)

include hL in
theorem mono_exp (h : Fast L N k a b f) (hk : k ≤ k') : Fast L N k' a b f := h.mono hk le_rfl

omit hL in
/-- A circuit with explicit costs. -/
theorem of_runs {d w : ℕ} (h : Runs d w a b f) (hd : d ≤ L ^ k) (hw : w ≤ N * L ^ k) : Fast L N k a b f :=
  Runs.mono h hd hw

omit hL in
/-- A larger scale. -/
theorem mono_scale {L' : ℕ} (h : Fast L N k a b f) (hLL : L ≤ L') : Fast L' N k a b f :=
  Runs.mono h (Nat.pow_le_pow_left hLL k) (Nat.mul_le_mul_left N (Nat.pow_le_pow_left hLL k))

omit hL in
theorem congr {g : α → β} (h : Fast L N k a b f) (hg : ∀ x, g x = f x) : Fast L N k a b g := Runs.congr h hg

omit hL in
/-- Every letter of the new result is a letter of the old result. -/
theorem wire_out (h : Fast L N k a b f) {g : α → γ} (p : c.Idx ↪ b.Idx)
    (hp : ∀ x j, c.enc (g x) j = b.enc (f x) (p j)) : Fast L N k a c g := Runs.wire_out h p hp

omit hL in
/-- Every letter of the old input is a letter of the new input. -/
theorem wire_in (h : Fast L N k a b f) {g : γ → α} (p : a.Idx ↪ c.Idx)
    (hp : ∀ z i, a.enc (g z) i = c.enc z (p i)) : Fast L N k c b fun z => f (g z) := Runs.wire_in h p hp

omit hL in
theorem fst {g : α → γ} (h : Fast L N k a (b.prod c) fun x => (f x, g x)) : Fast L N k a b f := Runs.fst h

omit hL in
theorem snd {g : α → γ} (h : Fast L N k a (b.prod c) fun x => (f x, g x)) : Fast L N k a c g := Runs.snd h

include hL in
theorem _root_.GibbsDepth.LogScale.add_pow_le (k₁ k₂ : ℕ) : L ^ k₁ + L ^ k₂ ≤ L ^ (max k₁ k₂ + 1) := by
  have h1 := LogScale.le q L
  have h2 : L ^ k₁ ≤ L ^ max k₁ k₂ := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h3 : L ^ k₂ ≤ L ^ max k₁ k₂ := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  calc L ^ k₁ + L ^ k₂ ≤ L ^ max k₁ k₂ * 2 := by omega
    _ ≤ L ^ max k₁ k₂ * L := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (pow_succ _ _).symm

/-- A second function may use the input and the first result. -/
theorem bind {g : α × β → γ} (h₁ : Fast L N k₁ a b f) (h₂ : Fast L N k₂ (a.prod b) c g) :
    Fast L N (max k₁ k₂ + 1) a (b.prod c) fun x => (f x, g (x, f x)) := by
  refine Runs.mono (Runs.bind h₁ h₂) (LogScale.add_pow_le (q := q) k₁ k₂) ?_
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (LogScale.add_pow_le (q := q) k₁ k₂)

theorem comp {g : β → γ} (h₂ : Fast L N k₂ b c g) (h₁ : Fast L N k₁ a b f) :
    Fast L N (max k₁ k₂ + 1) a c fun x => g (f x) := by
  refine Runs.mono (Runs.comp h₂ h₁) (LogScale.add_pow_le (q := q) k₁ k₂) ?_
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (LogScale.add_pow_le (q := q) k₁ k₂)

theorem pair {g : α → γ} (h₁ : Fast L N k₁ a b f) (h₂ : Fast L N k₂ a c g) :
    Fast L N (max k₁ k₂ + 1) a (b.prod c) fun x => (f x, g x) := by
  refine Runs.mono (Runs.pair h₁ h₂) (LogScale.add_pow_le (q := q) k₁ k₂) ?_
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (LogScale.add_pow_le (q := q) k₁ k₂)

/-- **Clean evaluation** in polylogarithmic depth. -/
theorem computes (h : Fast L N k a b f) : Computes (L ^ (k + 1)) (N * L ^ k) a b f := by
  refine (Runs.computes h).mono ?_ le_rfl
  have h1 := LogScale.le q L
  have h2 : 1 ≤ L ^ k := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]
  nlinarith

omit hL in
/-- The same function on every record. -/
theorem map' {I : Type} [Fintype I] [DecidableEq I] {f : I → α → β} (h : ∀ i, Fast L N k a b (f i))
    (hI : Fintype.card I * N ≤ N') : Fast L N' k (a.pi I) (b.pi I) fun x i => f i (x i) :=
  Runs.mono (Runs.par h) le_rfl (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hI)

omit hL in
theorem map {I : Type} [Fintype I] [DecidableEq I] {f : I → α → β} (h : ∀ i, Fast L 1 k a b (f i))
    (hI : Fintype.card I ≤ N) : Fast L N k (a.pi I) (b.pi I) fun x i => f i (x i) :=
  map' h (by rwa [mul_one])

include hL in
theorem _root_.GibbsDepth.LogScale.succ_le_pow (k : ℕ) : k + 1 ≤ L ^ k := by
  have h1 := LogScale.le q L
  have h2 : k < 2 ^ k := Nat.lt_two_pow_self
  have h3 : 2 ^ k ≤ L ^ k := Nat.pow_le_pow_left (by omega) k
  omega

/-- A loop with at most `L ^ k'` steps. -/
theorem loop {g : ℕ → α → β} {step : ℕ → α × β → β} {n : ℕ} (hn : n ≤ L ^ k') (h₀ : Fast L N k₁ a b (g 0))
    (h : ∀ i < n, Fast L N k (a.prod b) b (step i)) (hg : ∀ i < n, ∀ x, g (i + 1) x = step i (x, g i x)) :
    Fast L N (max k₁ (k + k') + 1) a b (g n) := by
  have h1 := LogScale.add_pow_le (q := q) (L := L) k₁ (k + k')
  have h2 : n * L ^ k ≤ L ^ (k + k') := by
    rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ hn
  refine Runs.mono (Runs.loop n h₀ h hg) ((Nat.add_le_add_left h2 _).trans h1) ?_
  calc N * L ^ k₁ + n * (N * L ^ k) = N * (L ^ k₁ + n * L ^ k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.add_le_add_left h2 _).trans h1)

/-- All states of a loop with at most `L ^ k'` steps. -/
theorem trajectory {g : ℕ → α → β} {step : ℕ → α × β → β} {n : ℕ} (hn : n ≤ L ^ k')
    (h₀ : Fast L N k₁ a b (g 0)) (h : ∀ i < n, Fast L N k (a.prod b) b (step i))
    (hg : ∀ i < n, ∀ x, g (i + 1) x = step i (x, g i x)) :
    Fast L N (max k₁ (k + k') + 1) a (b.pi (Fin (n + 1))) fun x i => g i x := by
  have h1 := LogScale.add_pow_le (q := q) (L := L) k₁ (k + k')
  have h2 : n * L ^ k ≤ L ^ (k + k') := by
    rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ hn
  refine Runs.mono (Runs.trajectory n h₀ h hg) ((Nat.add_le_add_left h2 _).trans h1) ?_
  calc N * L ^ k₁ + n * (N * L ^ k) = N * (L ^ k₁ + n * L ^ k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.add_le_add_left h2 _).trans h1)

variable [hN : Records L N]

include hL hN in
theorem _root_.GibbsDepth.Records.le_two_pow (k : ℕ) : N * L ^ k ≤ 2 ^ L ^ (k + 1) := by
  have h1 := LogScale.succ_le_pow (q := q) (L := L) k
  have h2 : L ^ k ≤ 2 ^ (L * k) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k
  calc N * L ^ k ≤ 2 ^ L * 2 ^ (L * k) := Nat.mul_le_mul hN.le h2
    _ = 2 ^ (L * (k + 1)) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (L * L ^ k) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left L h1)
    _ = 2 ^ L ^ (k + 1) := by rw [pow_succ, mul_comm]

/-- Every letter of the result is a letter of the input. -/
theorem read (hb : b.size ≤ N * L ^ k) (p : b.Idx → a.Idx) (hp : ∀ x j, b.enc (f x) j = a.enc x (p j)) :
    Fast L N (k + 2) a b f := by
  have h1 := LogScale.le q L
  have h2 := Records.le_two_pow (q := q) (L := L) (N := N) k
  have h3 : 1 ≤ L ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  refine Runs.mono (Runs.read (hb.trans h2) p hp) ?_ (hb.trans (Nat.mul_le_mul_left N
    (Nat.pow_le_pow_right (by omega) (by omega))))
  rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ L (k + 1)]
  nlinarith

/-- Every letter of the result depends on at most 15 letters of the input. -/
theorem digitwise {c : ℕ} (hc : c ≤ 15) (P : b.Idx → Fin c → a.Idx) (G : b.Idx → (Fin c → Fin q) → Fin q)
    (hb : b.size ≤ N * L ^ k) (h : ∀ x j, b.enc (f x) j = G j fun i => a.enc x (P j i)) :
    Fast L N (k + 3) a b f := by
  have h1 := LogScale.le q L
  have h2 := Records.le_two_pow (q := q) (L := L) (N := N) (k + 1)
  have h3 : 1 ≤ L ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have h4 : synthDepth q (c + 1) ≤ L := (synthDepth_mono (by omega)).trans hL.synth_le
  have h5 : L ^ (k + 1) = L ^ k * L := pow_succ _ _
  have h6 : L ^ (k + 2) = L ^ (k + 1) * L := pow_succ _ _
  have h7 : L ^ (k + 3) = L ^ (k + 2) * L := pow_succ _ _
  have h8 : b.size * c ≤ N * L ^ (k + 1) := by
    rw [h5, ← mul_assoc]; exact Nat.mul_le_mul hb (by omega)
  refine Runs.mono (Runs.digitwise P G (h8.trans h2) h) ?_ ((Nat.mul_le_mul_right _ hb).trans ?_)
  · have h9 : L ≤ L ^ (k + 2) := by rw [h6]; exact Nat.le_mul_of_pos_left L (by omega)
    calc L ^ (k + 1 + 1) + 1 + synthDepth q (c + 1) ≤ L ^ (k + 2) * 3 := by
          rw [show k + 1 + 1 = k + 2 from rfl]; omega
      _ ≤ L ^ (k + 2) * L := Nat.mul_le_mul_left _ (by omega)
      _ = _ := h7.symm
  · rw [mul_assoc]
    refine Nat.mul_le_mul_left N ?_
    have h9 : 1 ≤ L ^ k := Nat.one_le_pow _ _ (by omega)
    calc L ^ k * (c + 1) ≤ L ^ k * L := Nat.mul_le_mul_left _ (by omega)
      _ = L ^ (k + 1) := h5.symm
      _ ≤ L ^ (k + 3) := Nat.pow_le_pow_right (by omega) (by omega)

/-- Any function on few letters. -/
theorem small (f : α → β) (h : a.size + b.size ≤ 16) : Fast L N 1 a b f := by
  have h1 := LogScale.le q L
  refine Runs.mono (Runs.synth f) ?_ ?_
  · rw [pow_one]; exact (synthDepth_mono h).trans hL.synth_le
  · rw [pow_one]
    calc b.size ≤ 1 * L := by omega
      _ ≤ N * L := Nat.mul_le_mul_right _ hN.pos

theorem const (hb : b.size ≤ N * L ^ k) (y : β) : Fast L N (k + 3) a b fun _ => y :=
  digitwise (c := 0) (by norm_num) (fun _ => Fin.elim0) (fun j _ => b.enc y j) hb fun _ _ => rfl

section Flags
variable [hq : Fact (2 ≤ q)]

/-- **Case distinction.** -/
theorem ite {p : α → Bool} {g : α → β} (hb : b.size ≤ N * L ^ k) (hp : Fast L N k a Code.bool p)
    (h₁ : Fast L N k a b f) (h₂ : Fast L N k a b g) :
    Fast L N (k + 4) a b fun x => if p x then f x else g x := by
  have h := one_ne_zero_letter hq.out
  have h1 : Fast L N (k + 3) (Code.bool.prod (b.prod b)) b fun x => if x.1 then x.2.1 else x.2.2 := by
    refine digitwise (c := 3) (by norm_num) (fun j => ![.inl (), .inr (.inl j), .inr (.inr j)])
      (fun _ u => if u 0 = 1 then u 1 else u 2) hb ?_
    rintro ⟨x, y, z⟩ j
    cases x <;> simp [h.symm]
  exact (h1.comp (hp.pair (h₁.pair h₂))).mono_exp (by omega)

end Flags

section Arrays
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit hN in
/-- A function of the entries of a computed array. -/
theorem map_comp {f : α → I → β} {g : I → β → γ} (h : Fast L N k a (b.pi I) f)
    (hg : ∀ i, Fast L 1 k b c (g i)) (hI : Fintype.card I ≤ N) :
    Fast L N (k + 1) a (c.pi I) fun x i => g i (f x i) :=
  ((map hg hI).comp h).mono_exp (by omega)

omit hN in
/-- Two computed arrays as an array of pairs. -/
theorem zip {f : α → I → β} {g : α → I → γ} (h₁ : Fast L N k a (b.pi I) f) (h₂ : Fast L N k a (c.pi I) g) :
    Fast L N (k + 1) a ((b.prod c).pi I) fun x i => (f x i, g x i) :=
  ((h₁.pair h₂).mono_exp (by omega)).wire_out (c := (b.prod c).pi I)
    ⟨fun s => s.2.elim (fun t => .inl (s.1, t)) fun t => .inr (s.1, t), fun s s' h => by
      obtain ⟨i, t | t⟩ := s <;> obtain ⟨i', t' | t'⟩ := s' <;> cases h <;> rfl⟩ fun x s => by
      obtain ⟨i, t | t⟩ := s <;> rfl

omit hL hN in
theorem arr_fst {f : α → I → β × γ} (h : Fast L N k a ((b.prod c).pi I) f) :
    Fast L N k a (b.pi I) fun x i => (f x i).1 :=
  h.wire_out (c := b.pi I) ⟨fun s => (s.1, .inl s.2), fun _ _ h =>
    Prod.ext (Prod.mk.inj h).1 (Sum.inl_injective (Prod.mk.inj h).2)⟩ fun _ _ => rfl

omit hL hN in
theorem arr_snd {f : α → I → β × γ} (h : Fast L N k a ((b.prod c).pi I) f) :
    Fast L N k a (c.pi I) fun x i => (f x i).2 :=
  h.wire_out (c := c.pi I) ⟨fun s => (s.1, .inr s.2), fun _ _ h =>
    Prod.ext (Prod.mk.inj h).1 (Sum.inr_injective (Prod.mk.inj h).2)⟩ fun _ _ => rfl

omit hL hN in
/-- Some of the entries of a computed array, without repetition. -/
theorem select {f : α → I → β} (h : Fast L N k a (b.pi I) f) (e : J ↪ I) :
    Fast L N k a (b.pi J) fun x j => f x (e j) :=
  h.wire_out (c := b.pi J) ⟨fun s => (e s.1, s.2), fun s s' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (e.injective h1) h2⟩ fun _ _ => rfl

theorem const_array (hb : b.size ≤ L ^ k) (hI : Fintype.card I ≤ N) (y : I → β) :
    Fast L N (k + 3) a (b.pi I) fun _ => y :=
  const (by rw [Code.size_pi]; exact Nat.mul_le_mul hI hb) y

/-- A family of functions of the same input is evaluated at the same time. The input is copied. -/
theorem shared {f : I → α → β} (h : ∀ i, Fast L 1 k a b (f i)) (ha : a.size ≤ L ^ k)
    (hI : Fintype.card I ≤ N) :
    Fast L N (k + 3) a (b.pi I) fun x i => f i x := by
  have h1 : Fast L N (k + 2) a (a.pi I) fun x _ => x := by
    refine read (b := a.pi I) ?_ Prod.snd fun _ _ => rfl
    rw [Code.size_pi]; exact Nat.mul_le_mul hI ha
  exact ((map h hI).comp h1).mono_exp (by omega)

omit hN in
/-- Two arrays are read as one array. -/
theorem union {K : Type} [Fintype K] [DecidableEq K] {f₁ : α → I → β} {f₂ : α → J → β}
    (h₁ : Fast L N k a (b.pi I) f₁) (h₂ : Fast L N k' a (b.pi J) f₂) (e : K ≃ I ⊕ J) :
    Fast L N (max k k' + 1) a (b.pi K) fun x i => Sum.elim (f₁ x) (f₂ x) (e i) := by
  refine (h₁.pair h₂).wire_out (c := b.pi K) ⟨fun s => match e s.1 with
    | .inl i => .inl (i, s.2)
    | .inr i => .inr (i, s.2), fun s s' h => ?_⟩ fun x s => ?_
  · obtain ⟨i, t⟩ := s
    obtain ⟨i', t'⟩ := s'
    dsimp only at h
    rcases hi : e i with j | j <;> rcases hi' : e i' with j' | j' <;> rw [hi, hi'] at h <;> cases h <;>
      exact Prod.ext (e.injective (hi.trans hi'.symm)) rfl
  · obtain ⟨i, t⟩ := s
    change b.enc (Sum.elim (f₁ x) (f₂ x) (e i)) t = Sum.elim _ _ (match e i with
      | .inl i => Sum.inl (i, t)
      | .inr i => Sum.inr (i, t))
    rcases e i with j | j <;> rfl

/-- **One layer** of an algorithm on an array: every new entry depends on two old entries at given places. -/
theorem layer (p : I → I) {g : I → α × α → β} (hg : ∀ i, Fast L 1 k (a.prod a) b (g i)) (ha : a.size ≤ L ^ k)
    (hI : Fintype.card I ≤ N) : Fast L N (k + 4) (a.pi I) (b.pi I) fun x i => g i (x i, x (p i)) := by
  have h1 := LogScale.le q L
  have h2 : Fast L N (k + 1 + 2) (a.pi I) ((a.prod a).pi I) fun x i => (x i, x (p i)) := by
    refine read (b := (a.prod a).pi I) ?_ (fun s => Sum.elim (fun j => (s.1, j)) (fun j => (p s.1, j)) s.2)
      fun x s => ?_
    · rw [Code.size_pi, Code.size_prod]
      refine Nat.mul_le_mul hI ?_
      calc a.size + a.size ≤ L ^ k * 2 := by omega
        _ ≤ L ^ k * L := Nat.mul_le_mul_left _ (by omega)
        _ = _ := (pow_succ _ _).symm
    · obtain ⟨i, j | j⟩ := s <;> rfl
  exact ((map hg hI).comp h2).mono_exp (by omega)

end Arrays

section Options
variable [hq : Fact (2 ≤ q)]

include hL in
omit hN in
theorem _root_.GibbsDepth.Code.size_option_le (ha : a.size ≤ L ^ k) : a.option.size ≤ L ^ (k + 1) := by
  have h1 := LogScale.le q L
  have h2 : 1 ≤ L ^ k := Nat.one_le_pow _ _ (by omega)
  rw [Code.size_option, pow_succ]
  nlinarith

omit hL hN in
/-- The flag of an optional value. -/
theorem is_some {f : β → Option α} (h : Fast L N k b a.option f) : Fast L N k b Code.bool fun x =>
    (f x).isSome :=
  h.wire_out ⟨fun _ => .inl (), fun _ _ _ => rfl⟩ fun x j => by cases h : f x <;> simp

/-- A value that is not blank. -/
theorem mk_some {f : β → α} (h : Fast L N k b a f) : Fast L N (max 3 k + 1) b a.option fun x => some (f x) :=
  ((const (b := (Code.bool (q := q))) (k := 0) (by simpa using (Records.pos (L := L) : 1 ≤ N)) true).pair
    h).wire_out (c := a.option) (Function.Embedding.refl _) fun x s => by rcases s with s | s <;> rfl

omit hL hN in
/-- The value, if it is never blank. -/
theorem of_some {f : β → α} (h : Fast L N k b a.option fun x => some (f x)) : Fast L N k b a f :=
  h.wire_out Function.Embedding.inr fun _ _ => rfl

/-- A pair with an optional second part. -/
theorem map_mk (ha : a.size ≤ L ^ k) (hb : b.size ≤ L ^ k) : Fast L 1 (k + 5) (b.prod a.option)
    (b.prod a).option fun y => y.2.map (Prod.mk y.1) := by
  have h1 := LogScale.le q L
  have h01 := one_ne_zero_letter hq.out
  refine digitwise (c := 2) (k := k + 2) (by norm_num)
    (fun s => s.elim (fun _ => fun _ => .inr (.inl ())) fun s => s.elim (fun t => ![.inr (.inl ()), .inl t])
      fun t => fun _ => .inr (.inr t))
    (fun s u => s.elim (fun _ => u 0) fun s => s.elim (fun _ => if u 0 = 1 then u 1 else 0) fun _ => u 0) ?_
    fun y s => ?_
  · rw [one_mul, Code.size_option, Code.size_prod]
    have h2 : 1 ≤ L ^ k := Nat.one_le_pow _ _ (by omega)
    calc b.size + a.size + 1 ≤ L ^ k * 3 := by omega
      _ ≤ L ^ k * L := Nat.mul_le_mul_left _ (by omega)
      _ = L ^ (k + 1) := (pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  · obtain ⟨y, v⟩ := y
    rcases v with _ | v <;> rcases s with s | s | s <;> simp [h01.symm]

end Options

end Fast

end Fast

/-! ### A choice of the scale -/

/-- A scale for `N` records of `b` letters: a constant times `log N + b + 1`. -/
def logSize (q N b : ℕ) : ℕ := synthDepth q 16 * (Nat.clog 2 N + b + 1)

instance (q N b : ℕ) : LogScale q (logSize q N b) := ⟨Nat.le_mul_of_pos_right _ (by omega)⟩

theorem le_logSize (q N b : ℕ) [NeZero q] : Nat.clog 2 N + b + 1 ≤ logSize q N b :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (by have := NeZero.pos q; positivity))

instance (q N b : ℕ) [NeZero q] [NeZero N] : Records (logSize q N b) N :=
  ⟨NeZero.pos N, (Nat.le_pow_clog (by norm_num) N).trans
    (Nat.pow_le_pow_right (by norm_num) (by have := le_logSize q N b; omega))⟩

end GibbsDepth
