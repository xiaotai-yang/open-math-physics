import GibbsDepth.SparseCalculus
import GibbsDepth.SparseInputs
import GibbsDepth.ClassicalBlocks
import GibbsDepth.KnownWord
import GibbsDepth.KernelPhase
import GibbsDepth.TorusGeometry

/-!
# Circuits for path sums

The rules of `SparseCalculus.lean` keep the circuits small. All costs are powers of one number `L` (`LogScale q L`), which
bounds the costs of the given circuits and the numbers of digits: `PowBlock L k A` is a block of `A` at scale one with depth
and work at most `L ^ k`. The exponents are absolute constants, so only their existence is recorded.

* `PathSum.Coefs X L k`: the three coefficients of `X` have blocks. Rules: `coefs_chain`, `coefs_alt`, `coefs_glue`,
  `coefs_append`, `coefs_adj`.
* `Proc L k Z B`: a processor on `Z` for the family of operations `B`. Rules: `Proc.ite`, `Proc.star_flip`, `Proc.digits`,
  `Proc.conj`.
* `SeriesBlock.of_hasBlock`, `SeriesBlock.mul_inv`: series of blocks.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase (synthDepth synthDepth_mono one_ne_zero_letter)

/-! ### Blocks with costs that are powers of one number -/

section Pow
variable {V : Type*} [Fintype V] [DecidableEq V] {B B' : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
  {q : ℕ} [NeZero q] {L k k' k₁ k₂ d w : ℕ}

/-- A block at scale one with depth and work at most `L ^ k`. -/
def PowBlock (L k : ℕ) (A : Op V q) : Prop := HasBlock (L ^ k) (L ^ k) 1 A

section Numbers
variable (q) [hL : LogScale q L]

include hL in
theorem LogScale.one_le_pow (k : ℕ) : 1 ≤ L ^ k := Nat.one_le_pow _ _ (by have := LogScale.le q L; omega)

include hL in
theorem LogScale.pow_le_pow (h : k ≤ k') : L ^ k ≤ L ^ k' :=
  Nat.pow_le_pow_right (by have := LogScale.le q L; omega) h

include hL in
theorem LogScale.synth_le' {n : ℕ} (hn : n ≤ 16) : synthDepth q n ≤ L := (synthDepth_mono hn).trans hL.synth_le

include hL in
/-- Small multiples of a power are absorbed in the next power. -/
theorem LogScale.mul_pow_le {c : ℕ} (hc : c ≤ 144) (k : ℕ) : c * L ^ k ≤ L ^ (k + 1) := by
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ (hc.trans (LogScale.le q L))

include hL in
theorem LogScale.q_le : q ≤ L := by
  refine le_trans ?_ (LogScale.synth_le' q (L := L) (n := 1) (by norm_num))
  rw [synthDepth, pow_one]
  nlinarith [Nat.zero_le q, Nat.pos_of_ne_zero (NeZero.ne q)]

end Numbers

variable [hL : LogScale q L]

include hL in
theorem PowBlock.mono {A : Op V q} (h : PowBlock L k A) (hk : k ≤ k') : PowBlock L k' A :=
  HasBlock.mono h (LogScale.pow_le_pow q hk) (LogScale.pow_le_pow q hk)

omit hL in
theorem PowBlock.adjoint {A : Op V q} (h : PowBlock L k A) : PowBlock L k Aᴴ := h.conjTranspose

include hL in
theorem PowBlock.mul {A A' : Op V q} (h : PowBlock L k A) (h' : PowBlock L k A') : PowBlock L (k + 1) (A * A') := by
  have h1 := HasBlock.mul h h'
  have h2 := LogScale.mul_pow_le q (L := L) (c := 2) (by norm_num) k
  rw [mul_one] at h1
  exact h1.mono (by omega) (by omega)

include hL in
/-- A number of modulus at most one. -/
theorem PowBlock.scalar (hq : 2 ≤ q) {z : ℂ} (hz : ‖z‖ ≤ 1) : PowBlock L 1 (z • (1 : Op V q)) := by
  have h1 : ‖z • (1 : Op V q)‖ ≤ 1 := by
    rw [norm_smul]
    exact mul_le_one₀ hz (norm_nonneg _) GateCalculus.norm_one_le
  have h2 := HasBlock.of_norm_le hq (Z := (∅ : Finset V)) ((SupportedOn.one ∅).smul z) one_pos h1
  refine h2.mono ?_ ?_
  · rw [pow_one, card_empty]; exact LogScale.synth_le' q (by norm_num)
  · have := LogScale.le q L; rw [pow_one]; omega

/-! ### Families -/

variable [hq : Fact (2 ≤ q)]

include hL hq in
/-- **Case distinctions** for families. -/
theorem PowBlock.ite {A₁ A₂ : Word B q → Op V q} (h₁ : PowBlock L k (choice A₁)) (h₂ : PowBlock L k (choice A₂))
    {p : Word B q → Prop} [DecidablePred p] (hp : Fast L 1 k (Code.word q B) Code.bool fun b => decide (p b))
    (hB : Fintype.card V + Fintype.card B ≤ L ^ k) :
    PowBlock L (2 * k + 4) (choice fun b => if p b then A₁ b else A₂ b) := by
  refine (HasBlock.choice_ite h₁ h₂ hp).mono ?_ ?_
  · have h1 := LogScale.one_le_pow q (L := L) k
    have h2 := LogScale.q_le q (L := L)
    have h3 := LogScale.synth_le' q (L := L) (n := 3) (by norm_num)
    have h4 := LogScale.le q L
    rw [switchDepth]
    have h5 : (Fintype.card V + Fintype.card B + L ^ k + 1) * synthDepth q 3 ≤ (3 * L ^ k) * L :=
      Nat.mul_le_mul (by omega) h3
    calc 2 * (2 * L ^ k + 1) + q * L ^ k * ((Fintype.card V + Fintype.card B + L ^ k + 1) * synthDepth q 3)
        ≤ 6 * L ^ k + L * L ^ k * ((3 * L ^ k) * L) :=
          Nat.add_le_add (by omega) (Nat.mul_le_mul (Nat.mul_le_mul_right _ h2) h5)
      _ ≤ 6 * (L ^ k * L ^ k * (L * L)) + 3 * (L ^ k * L ^ k * (L * L)) := by
          refine Nat.add_le_add ?_ (le_of_eq (by ring))
          have : L ^ k * 1 ≤ L ^ k * (L ^ k * (L * L)) := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
          nlinarith
      _ = 9 * (L ^ k * L ^ k * (L * L)) := by ring
      _ ≤ (L * L) * (L ^ k * L ^ k * (L * L)) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = L ^ (2 * k + 4) := by rw [pow_add, two_mul, pow_add]; ring
  · have h1 := LogScale.one_le_pow q (L := L) k
    have h2 := LogScale.mul_pow_le q (L := L) (c := 3) (by norm_num) k
    have h3 := LogScale.pow_le_pow q (L := L) (show k + 1 ≤ 2 * k + 4 by omega)
    omega

include hL in
/-- **Pull-back** of a family along a computation of its register. -/
theorem PowBlock.pull {G : Word B' q → Op V q} (h : PowBlock L k (choice G)) {f : Word B q → Word B' q}
    (hf : Fast L 1 k (Code.word q B) (Code.word q B') f) (hB : Fintype.card B ≤ L ^ k) (hB' : Fintype.card B' ≤ L ^ k) :
    PowBlock L (k + 1) (choice fun x => G (f x)) := by
  obtain ⟨F, hF, h1⟩ := HasBlock.pullback (a := Code.word q B) (b := Code.word q B') h hf
  have h2 : F = f := funext hF
  subst h2
  have h3 := LogScale.one_le_pow q (L := L) k
  have h4 := LogScale.mul_pow_le q (L := L) (c := 11) (by norm_num) k
  refine h1.mono (by omega) ?_
  change Fintype.card B' + (Fintype.card B + 1 * L ^ k) + L ^ k ≤ _
  omega

include hL in
/-- The digits of the old register depend on few digits of the new one. -/
theorem PowBlock.digits {G : Word B' q → Op V q} (h : PowBlock L k (choice G)) {c : ℕ} (hc : c ≤ 15)
    (P : B' → Fin c → B) (g : B' → (Fin c → Fin q) → Fin q) (hB : Fintype.card B ≤ L ^ k)
    (hB' : Fintype.card B' ≤ L ^ k) : PowBlock L (k + 4) (choice fun x : Word B q => G fun j => g j fun i => x (P j i)) := by
  have h1 : Fast L 1 (k + 3) (Code.word q B) (Code.word q B') fun x : Word B q => fun j => g j fun i => x (P j i) :=
    Fast.digitwise hc P g (by rw [one_mul]; exact hB') fun _ _ => rfl
  exact (h.mono (show k ≤ k + 3 by omega)).pull h1 (hB.trans (LogScale.pow_le_pow q (by omega)))
    (hB'.trans (LogScale.pow_le_pow q (by omega)))

include hL in
/-- A family that depends on a part of the register. -/
theorem PowBlock.sub {G : Word B' q → Op V q} (h : PowBlock L k (choice G)) (e : B' ↪ B) :
    PowBlock L k (choice fun x : Word B q => G fun j => x (e j)) :=
  hasFamily_zero_iff.mp ((HasBlock.hasFamily h).reindex e)

/-! ### Diagonal operators -/

omit hL hq in
/-- A family of numbers as a diagonal operator. -/
theorem diagonal_of_choice {f : Word B q → ℂ} {α : ℝ} (h : HasBlock d w α (choice fun b => f b • (1 : Op (Fin 0) q))) :
    HasBlock d w α (diagonal f) := by
  have h4 := h.compress (b := 0) (Function.Embedding.inr : B ↪ Fin 0 ⊕ B) (by simp)
  rw [zero_add] at h4
  convert h4 using 1
  rw [addWord_star_mul_mul]
  ext i j
  have e1 (i : Word B q) : (fun b => fillWord (Function.Embedding.inr : B ↪ Fin 0 ⊕ B) 0 i (.inr b)) = i :=
    funext fun b => fillWord_apply Function.Embedding.inr 0 i b
  rw [submatrix_apply, choice, of_apply, e1, e1, diagonal_apply]
  refine if_congr Iff.rfl ?_ rfl
  rw [Matrix.smul_apply, one_apply, if_pos (Subsingleton.elim _ _), smul_eq_mul, mul_one]

omit hL hq in
theorem powBlock_diagonal_iff {f : Word B q → ℂ} :
    PowBlock L k (diagonal f) ↔ PowBlock L k (choice fun b => f b • (1 : Op (Fin 0) q)) :=
  ⟨fun h => h.choice_of_diagonal, diagonal_of_choice⟩

include hL hq in
theorem PowBlock.diag_ite {f g : Word B q → ℂ} (h₁ : PowBlock L k (diagonal f)) (h₂ : PowBlock L k (diagonal g))
    {p : Word B q → Prop} [DecidablePred p] (hp : Fast L 1 k (Code.word q B) Code.bool fun b => decide (p b))
    (hB : Fintype.card B ≤ L ^ k) : PowBlock L (2 * k + 4) (diagonal fun b => if p b then f b else g b) := by
  have h3 := (powBlock_diagonal_iff.mp h₁).ite (powBlock_diagonal_iff.mp h₂) hp (by rwa [Fintype.card_fin, zero_add])
  refine powBlock_diagonal_iff.mpr ?_
  convert h3 using 3 with b
  split_ifs <;> rfl

include hL hq in
theorem PowBlock.diag_digits {f : Word B' q → ℂ} (h : PowBlock L k (diagonal f)) {c : ℕ} (hc : c ≤ 15)
    (P : B' → Fin c → B) (g : B' → (Fin c → Fin q) → Fin q) (hB : Fintype.card B ≤ L ^ k)
    (hB' : Fintype.card B' ≤ L ^ k) :
    PowBlock L (k + 4) (diagonal fun x : Word B q => f fun j => g j fun i => x (P j i)) :=
  powBlock_diagonal_iff.mpr ((powBlock_diagonal_iff.mp h).digits hc P g hB hB')

omit hL hq in
theorem PowBlock.diag_sub {f : Word B' q → ℂ} (h : PowBlock L k (diagonal f)) (e : B' ↪ B) :
    PowBlock L k (diagonal fun x : Word B q => f fun j => x (e j)) :=
  powBlock_diagonal_iff.mpr (hasFamily_zero_iff.mp ((powBlock_diagonal_iff.mp h).hasFamily.reindex e))

include hL in
theorem PowBlock.diag_mul {f g : Word B q → ℂ} (h₁ : PowBlock L k (diagonal f)) (h₂ : PowBlock L k (diagonal g)) :
    PowBlock L (k + 1) (diagonal fun b => f b * g b) := by
  rw [← diagonal_mul_diagonal]; exact h₁.mul h₂

omit hL hq in
theorem PowBlock.diag_star {f : Word B q → ℂ} (h : PowBlock L k (diagonal f)) :
    PowBlock L k (diagonal fun b => star (f b)) := by
  have h1 := h.adjoint
  rwa [diagonal_conjTranspose] at h1

include hL hq in
theorem PowBlock.diag_const {z : ℂ} (hz : ‖z‖ ≤ 1) : PowBlock L 1 (diagonal fun _ : Word B q => z) := by
  have h1 := PowBlock.scalar (V := B) (L := L) hq.out hz
  rwa [smul_one_eq_diagonal] at h1

include hL hq in
theorem PowBlock.diag_neg {f : Word B q → ℂ} (h : PowBlock L k (diagonal f)) :
    PowBlock L (k + 2) (diagonal fun b => -f b) := by
  have h1 := (PowBlock.diag_const (q := q) (B := B) (L := L) (z := -1) (by simp)).mono (show 1 ≤ k + 1 by omega)
  have h2 := h1.diag_mul (h.mono (show k ≤ k + 1 by omega))
  simpa using h2

end Pow

/-! ### Conditions on the digits -/

section Conditions
variable {B : Type} [Fintype B] [DecidableEq B] {q : ℕ} [NeZero q] {L k m : ℕ} [hL : LogScale q L] [hq : Fact (2 ≤ q)]

include hL hq in
/-- Two fields are equal. -/
theorem fast_eq (e : Fin m ⊕ Fin m ↪ B) (hm : m ≤ L ^ k) : Fast L 1 (k + 5) (Code.word q B) Code.bool
    fun w : Word B q => decide ((fun i => w (e (.inl i))) = fun i => w (e (.inr i))) :=
  Fast.wire_in (g := fun w : Word B q => ((fun i => w (e (.inl i)), fun i => w (e (.inr i))) :
    Word (Fin m) q × Word (Fin m) q)) (Fast.eq_test (a := Code.word q (Fin m)) (by simpa using hm)) e
    fun w i => by rcases i with i | i <;> rfl

include hL hq in
/-- One field is smaller than another one, in the lexicographic order. -/
theorem fast_lt (e : Fin m ⊕ Fin m ↪ B) (hm : m ≤ L ^ k)
    [DecidablePred fun w : Word B q => (toLex (fun i => w (e (.inl i))) : Rec m q) < toLex fun i => w (e (.inr i))] :
    Fast L 1 (k + 7) (Code.word q B) Code.bool
      fun w : Word B q => decide ((toLex (fun i => w (e (.inl i))) : Rec m q) < toLex fun i => w (e (.inr i))) := by
  classical
  refine (Fast.wire_in (g := fun w : Word B q => ((fun i => w (e (.inl i)), fun i => w (e (.inr i))) :
    Word (Fin m) q × Word (Fin m) q)) (Fast.lt_word (N := 1) hm) e fun w i => by rcases i with i | i <;> rfl).congr
    fun w => ?_
  exact decide_eq_decide.mpr Iff.rfl

include hL hq in
/-- One field is the successor of another one. -/
theorem fast_succ (e : Fin m ⊕ Fin m ↪ B) (hm : m ≤ L ^ k) : Fast L 1 (k + 13) (Code.word q B) Code.bool
    fun w : Word B q => decide (digitNum (fun i => w (e (.inr i))) = digitNum (fun i => w (e (.inl i))) + 1) := by
  refine (Fast.wire_in (g := fun w : Word B q => ((fun i => w (e (.inl i)), fun i => w (e (.inr i))) :
    Word (Fin m) q × Word (Fin m) q)) (Fast.succ_word hm) e fun w i => by rcases i with i | i <;> rfl).congr
    fun w => decide_eq_decide.mpr ?_
  rw [lexNum_val, lexNum_val]
  rfl

include hL hq in
/-- The digits at some places have given values. -/
theorem fast_const (p : Fin m → B) (c : Word (Fin m) q) (hm : m ≤ L ^ k) : Fast L 1 (k + 7) (Code.word q B) Code.bool
    fun w : Word B q => decide ((fun i => w (p i)) = c) := by
  have h1 : Fast L 1 (k + 1 + 3) (Code.word q B) ((Code.word q (Fin m)).prod (Code.word q (Fin m)))
      fun w : Word B q => (fun i => w (p i), c) := by
    refine Fast.digitwise (c := 1) (by norm_num) (fun j => ![Sum.elim (fun i => p i) (fun i => p i) j])
      (fun j u => Sum.elim (fun _ => u 0) (fun i => c i) j) ?_ ?_
    · have h2 := LogScale.mul_pow_le q (L := L) (c := 2) (by norm_num) k
      simp only [Code.size_prod, Code.size_word, Fintype.card_fin, one_mul]
      omega
    · intro w j
      rcases j with j | j <;> rfl
  exact ((Fast.eq_test (a := Code.word q (Fin m)) (by simpa using hm)).comp h1).mono_exp (by omega)

end Conditions

/-! ### The coefficients of a path sum -/

/-- The three coefficients of a path sum on strings have blocks of cost `L ^ k`. -/
structure PathSum.Coefs {V : Type*} {q b : ℕ} [NeZero q] (X : PathSum (Rec b q) V q) (L k : ℕ) : Prop where
  ini : PowBlock L k (diagonal fun w : Word (Fin b) q => X.ini (toLex w))
  nxt : PowBlock L k (diagonal fun w : Word (Fin b ⊕ Fin b) q =>
    X.nxt (toLex fun i => w (.inl i)) (toLex fun i => w (.inr i)))
  fin : PowBlock L k (diagonal fun w : Word (Fin b) q => X.fin (toLex w))

namespace PathSum.Coefs
variable {V : Type*} {q b g c e : ℕ} [NeZero q] {L k k' : ℕ} [hL : LogScale q L] [hq : Fact (2 ≤ q)]
  {X : PathSum (Rec b q) V q}

include hL in
theorem mono (h : X.Coefs L k) (hk : k ≤ k') : X.Coefs L k' := ⟨h.ini.mono hk, h.nxt.mono hk, h.fin.mono hk⟩

include hL hq in
/-- The product of the last and the first factor of two paths. -/
theorem fin_ini (h : X.Coefs L k) : PowBlock L (k + 1) (diagonal fun w : Word (Fin b ⊕ Fin b) q =>
    X.fin (toLex fun i => w (.inl i)) * X.ini (toLex fun i => w (.inr i))) :=
  (h.fin.diag_sub Function.Embedding.inl).diag_mul (h.ini.diag_sub Function.Embedding.inr)

/-- The places of two leading fields. -/
def leadPair (hg : g ≤ b) : Fin g ⊕ Fin g ↪ Fin b ⊕ Fin b :=
  (Fin.castLEEmb hg).sumMap (Fin.castLEEmb hg)

include hL hq in
/-- **Ordered products** over the values of the first `g` digits. -/
theorem chain (h : X.Coefs L k) (hg : g ≤ b) (hb : b ≤ L ^ k) : (X.chain (lead hg)).Coefs L (4 * k + 48) where
  ini := h.ini.mono (by omega)
  fin := h.fin.mono (by omega)
  nxt := by
    classical
    have hB : Fintype.card (Fin b ⊕ Fin b) ≤ L ^ (k + 1) := by
      have := LogScale.mul_pow_le q (L := L) (c := 2) (by norm_num) k
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    have h1 := (h.fin_ini.mono (show k + 1 ≤ k + 8 by omega)).diag_ite
      ((PowBlock.diag_const (q := q) (B := Fin b ⊕ Fin b) (L := L) (z := 0) (by simp)).mono (by omega))
      (((fast_lt (leadPair hg) (hg.trans hb))).mono_exp (by omega)) (hB.trans (LogScale.pow_le_pow q (by omega)))
    have h2 := (h.nxt.mono (show k ≤ 2 * (k + 8) + 4 by omega)).diag_ite h1
      ((fast_eq (leadPair hg) (hg.trans hb)).mono_exp (by omega)) (hB.trans (LogScale.pow_le_pow q (by omega)))
    refine PowBlock.mono (k := 2 * (2 * (k + 8) + 4) + 4) ?_ (by omega)
    convert h2 using 3 with w
    exact WordPhase.ite_congr' Iff.rfl rfl (WordPhase.ite_congr' Iff.rfl rfl rfl)

omit hL hq in
theorem digitNum_eq_lexNum {m : ℕ} (w : Word (Fin m) q) : digitNum w = (lexNum q m w : ℕ) := (lexNum_val w).symm

omit hL hq in
theorem digitNum_injective {m : ℕ} : Function.Injective (digitNum : Word (Fin m) q → ℕ) := fun w w' h => by
  rw [digitNum_eq_lexNum, digitNum_eq_lexNum] at h
  exact (lexNum q m).injective (Fin.ext h)

omit hL hq [NeZero q] in
theorem digitNum_zero [NeZero q] {m : ℕ} : digitNum (0 : Word (Fin m) q) = 0 := by simp [digitNum]

include hL hq in
/-- **Alternating products** over the epochs, which are the values of the first `e` digits. -/
theorem alt (h : X.Coefs L k) (he : e ≤ b) (hb : b ≤ L ^ k) :
    (X.alt (fun r => digitNum (ofLex (lead he r))) 0).Coefs L (4 * k + 80) where
  ini := by
    have h1 := (h.ini.diag_neg.mono (show k + 2 ≤ k + 7 by omega)).diag_ite
      ((PowBlock.diag_const (q := q) (B := Fin b) (L := L) (z := 0) (by simp)).mono (by omega))
      (fast_const (Fin.castLE he) 0 (he.trans hb))
      (by rw [Fintype.card_fin]; exact hb.trans (LogScale.pow_le_pow q (by omega)))
    refine PowBlock.mono (k := 2 * (k + 7) + 4) ?_ (by omega)
    convert h1 using 3 with w
    exact if_congr ⟨fun h => digitNum_injective (h.trans digitNum_zero.symm), fun h => (congrArg digitNum h).trans
      digitNum_zero⟩ rfl rfl
  fin := h.fin.mono (by omega)
  nxt := by
    have hB : Fintype.card (Fin b ⊕ Fin b) ≤ L ^ (k + 1) := by
      have := LogScale.mul_pow_le q (L := L) (c := 2) (by norm_num) k
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    have h1 := (h.fin_ini.diag_neg.mono (show k + 1 + 2 ≤ k + 13 by omega)).diag_ite
      ((PowBlock.diag_const (q := q) (B := Fin b ⊕ Fin b) (L := L) (z := 0) (by simp)).mono (by omega))
      (fast_succ (leadPair he) (he.trans hb)) (hB.trans (LogScale.pow_le_pow q (by omega)))
    have h2 := (h.nxt.mono (show k ≤ 2 * (k + 13) + 4 by omega)).diag_ite h1
      ((fast_eq (leadPair he) (he.trans hb)).mono_exp (by omega)) (hB.trans (LogScale.pow_le_pow q (by omega)))
    refine PowBlock.mono (k := 2 * (2 * (k + 13) + 4) + 4) ?_ (by omega)
    convert h2 using 3 with w
    refine if_congr ⟨fun h => digitNum_injective h, fun h => congrArg digitNum h⟩ rfl (if_congr Iff.rfl ?_ rfl)
    exact mul_neg _ _

include hL hq in
/-- Records with further digits at the end. -/
theorem append (h : X.Coefs L k) (tl : Rec b q → Rec c q) : (X.append tl).Coefs L k where
  ini := h.ini.diag_sub (Fin.castAddEmb c)
  nxt := h.nxt.diag_sub ((Fin.castAddEmb c).sumMap (Fin.castAddEmb c))
  fin := h.fin.diag_sub (Fin.castAddEmb c)

include hL hq in
/-- Adjoints. -/
theorem adj [Fintype V] [DecidableEq V] (h : X.Coefs L k) (hb : b ≤ L ^ k) : X.adj.Coefs L (k + 5) where
  ini := ((h.ini.diag_digits (c := 1) (by norm_num) (fun j => ![j]) (fun _ u => Fin.rev (u 0)) (by simpa using hb)
    (by simpa using hb)).diag_star).mono (by omega)
  fin := ((h.fin.diag_digits (c := 1) (by norm_num) (fun j => ![j]) (fun _ u => Fin.rev (u 0)) (by simpa using hb)
    (by simpa using hb)).diag_star).mono (by omega)
  nxt := by
    have hB : Fintype.card (Fin b ⊕ Fin b) ≤ L ^ (k + 1) := by
      have := LogScale.mul_pow_le q (L := L) (c := 2) (by norm_num) k
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    exact ((h.nxt.mono (show k ≤ k + 1 by omega)).diag_digits (c := 1) (by norm_num) (fun j => ![j])
      (fun _ u => Fin.rev (u 0)) hB hB).diag_star

/-- The places of the second parts of two records. -/
def sndPair : Fin b ⊕ Fin b ↪ Fin (e + b) ⊕ Fin (e + b) := (Fin.natAddEmb e).sumMap (Fin.natAddEmb e)

include hL hq in
/-- The same path sum for all values of the first `e` digits. -/
theorem glue_const (h : X.Coefs L k) (hb : e + b ≤ L ^ k) : (PathSum.glue fun _ : Rec e q => X).Coefs L (2 * k + 14) where
  ini := (h.ini.diag_sub (Fin.natAddEmb e)).mono (by omega)
  fin := (h.fin.diag_sub (Fin.natAddEmb e)).mono (by omega)
  nxt := by
    have hB : Fintype.card (Fin (e + b) ⊕ Fin (e + b)) ≤ L ^ (k + 1) := by
      have := LogScale.mul_pow_le q (L := L) (c := 2) (by norm_num) k
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    have h1 := ((h.nxt.diag_sub (sndPair (e := e))).mono (show k ≤ k + 5 by omega)).diag_ite
      ((PowBlock.diag_const (q := q) (B := Fin (e + b) ⊕ Fin (e + b)) (L := L) (z := 0) (by simp)).mono (by omega))
      (fast_eq (leadPair (Nat.le_add_right e b)) ((Nat.le_add_right e b).trans hb))
      (hB.trans (LogScale.pow_le_pow q (by omega)))
    refine PowBlock.mono (k := 2 * (k + 5) + 4) ?_ (by omega)
    convert h1 using 3 with w

end PathSum.Coefs

/-! ### Case distinctions with few digits -/

section Cases
variable {V : Type*} [Fintype V] [DecidableEq V] {B : Type} [Fintype B] [DecidableEq B] {q : ℕ} [NeZero q] {L k e b : ℕ}
  [hL : LogScale q L]

include hL in
theorem LogScale.pow_q_le (he : e ≤ 16) : q ^ e ≤ L := by
  refine le_trans ?_ (LogScale.synth_le' q (L := L) he)
  rw [synthDepth]
  exact Nat.pow_le_pow_left (by nlinarith [Nat.pos_of_ne_zero (NeZero.ne q)]) e

include hL in
/-- A family for every value of a few digits. -/
theorem PowBlock.cases {A : Word (Fin e) q → Word B q → Op V q} (h : ∀ c, PowBlock L k (choice (A c))) (he : e ≤ 14)
    (hB : Fintype.card V + Fintype.card B ≤ L ^ k) : PowBlock L (2 * k + 4)
      (choice fun x : Word (B ⊕ Fin e) q => A (fun i => x (.inr i)) fun i => x (.inl i)) := by
  have h1 := hasFamily_zero_iff.mp (HasFamily.of_forall fun c => HasBlock.hasFamily (h c))
  refine h1.mono ?_ (LogScale.pow_le_pow q (by omega))
  have h2 := LogScale.one_le_pow q (L := L) k
  have h3 := LogScale.pow_q_le (q := q) (L := L) (show e ≤ 16 by omega)
  have h4 := LogScale.synth_le' q (L := L) (n := e + 2) (by omega)
  have h5 := LogScale.le q L
  rw [sum_const, card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  calc q ^ e * L ^ k * ((Fintype.card V + Fintype.card B + L ^ k + 1) * synthDepth q (e + 2))
      ≤ L * L ^ k * ((3 * L ^ k) * L) := Nat.mul_le_mul (Nat.mul_le_mul_right _ h3) (Nat.mul_le_mul (by omega) h4)
    _ = 3 * (L ^ k * L ^ k * (L * L)) := by ring
    _ ≤ (L * L) * (L ^ k * L ^ k * (L * L)) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = L ^ (2 * k + 4) := by rw [pow_add, two_mul, pow_add]; ring

include hL in
theorem PowBlock.diag_cases {f : Word (Fin e) q → Word B q → ℂ} (h : ∀ c, PowBlock L k (diagonal (f c))) (he : e ≤ 14)
    (hB : Fintype.card B ≤ L ^ k) : PowBlock L (2 * k + 4)
      (diagonal fun x : Word (B ⊕ Fin e) q => f (fun i => x (.inr i)) fun i => x (.inl i)) := by
  have h1 : Fintype.card (Fin 0) + Fintype.card B ≤ L ^ k := by rwa [Fintype.card_fin, zero_add]
  have h2 := PowBlock.cases (V := Fin 0) (A := fun c w => f c w • (1 : Op (Fin 0) q))
    (fun c => powBlock_diagonal_iff.mp (h c)) he h1
  rw [powBlock_diagonal_iff]
  exact h2

/-- The places of the second part and of the label of one record. -/
def sndFst : Fin b ⊕ Fin e ↪ Fin (e + b) where
  toFun := Sum.elim (Fin.natAdd e) (Fin.castAdd b)
  inj' := by
    rintro (i | i) (j | j) h <;> have h := congrArg Fin.val h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.val_natAdd, Fin.val_castAdd] at h
    · exact congrArg _ (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg _ (Fin.ext h)

/-- The places of the second parts and of the label of two records. -/
def sndLabel : (Fin b ⊕ Fin b) ⊕ Fin e ↪ Fin (e + b) ⊕ Fin (e + b) where
  toFun := Sum.elim (Sum.elim (fun i => .inl (Fin.natAdd e i)) fun i => .inr (Fin.natAdd e i))
    fun i => .inl (Fin.castAdd b i)
  inj' := by
    rintro ((i | i) | i) ((j | j) | j) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at h <;> have h := congrArg Fin.val h <;> simp only [Fin.val_natAdd, Fin.val_castAdd] at h
    · exact congrArg _ (congrArg _ (Fin.ext (by omega)))
    · omega
    · exact congrArg _ (congrArg _ (Fin.ext (by omega)))
    · omega
    · exact congrArg _ (Fin.ext h)

variable [hq : Fact (2 ≤ q)]

include hL hq in
/-- **Labels with few digits**: a path sum for every label. -/
theorem PathSum.Coefs.glue {V : Type*} {Xs : Rec e q → PathSum (Rec b q) V q} (h : ∀ u, (Xs u).Coefs L k) (he : e ≤ 14)
    (hb : e + b ≤ L ^ k) : (PathSum.glue Xs).Coefs L (4 * k + 30) where
  ini := by
    have h1 := (PowBlock.diag_cases (f := fun c w => (Xs (toLex c)).ini (toLex w)) (fun c => (h (toLex c)).ini) he
      (by rw [Fintype.card_fin]; omega)).diag_sub sndFst
    exact PowBlock.mono h1 (by omega)
  fin := by
    have h1 := (PowBlock.diag_cases (f := fun c w => (Xs (toLex c)).fin (toLex w)) (fun c => (h (toLex c)).fin) he
      (by rw [Fintype.card_fin]; omega)).diag_sub sndFst
    exact PowBlock.mono h1 (by omega)
  nxt := by
    have h0 := LogScale.mul_pow_le q (L := L) (c := 2) (by norm_num) k
    have hB : Fintype.card (Fin b ⊕ Fin b) ≤ L ^ (k + 1) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    have hB' : Fintype.card (Fin (e + b) ⊕ Fin (e + b)) ≤ L ^ (k + 1) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    have h1 := (PowBlock.diag_cases (f := fun c (w : Word (Fin b ⊕ Fin b) q) => (Xs (toLex c)).nxt
      (toLex fun i => w (.inl i)) (toLex fun i => w (.inr i))) (fun c => (h (toLex c)).nxt.mono (Nat.le_succ k)) he
        hB).diag_sub sndLabel
    have h2 := (h1.mono (show 2 * (k + 1) + 4 ≤ 2 * k + 11 by omega)).diag_ite
      ((PowBlock.diag_const (q := q) (B := Fin (e + b) ⊕ Fin (e + b)) (L := L) (z := 0) (by simp)).mono (by omega))
      ((fast_eq (PathSum.Coefs.leadPair (Nat.le_add_right e b)) ((Nat.le_add_right e b).trans hb)).mono_exp (by omega))
      (hB'.trans (LogScale.pow_le_pow q (by omega)))
    refine PowBlock.mono (k := 2 * (2 * k + 11) + 4) ?_ (by omega)
    convert h2 using 3 with w

end Cases

/-! ### Processors -/

/-- **Processors.** A block on the spins of `Z` and on the digits of a record applies the operation `F r` to every record
`r` of the domain `D`. -/
def Proc {V : Type*} [Fintype V] [DecidableEq V] {q b : ℕ} [NeZero q] (L k : ℕ) (Z : Finset V)
    (F : Rec b q → Op V q) (D : Rec b q → Prop) : Prop :=
  ∃ A : Word (Fin b) q → Op Z q, PowBlock L k (choice A) ∧ ∀ r, D r → F r = embed Z (A (ofLex r))

namespace Proc
variable {V : Type*} [Fintype V] [DecidableEq V] {q b c e : ℕ} [NeZero q] {L k k' : ℕ} [hL : LogScale q L]
  [hq : Fact (2 ≤ q)] {Z Z' : Finset V} {F : Rec b q → Op V q} {D D' : Rec b q → Prop}

include hL in
theorem mono (h : Proc L k Z F D) (hk : k ≤ k') : Proc L k' Z F D := by
  obtain ⟨A, h1, h2⟩ := h
  exact ⟨A, h1.mono hk, h2⟩

omit hL hq in
/-- A smaller domain. -/
theorem anti (h : Proc L k Z F D) (hD : ∀ r, D' r → D r) : Proc L k Z F D' := by
  obtain ⟨A, h1, h2⟩ := h
  exact ⟨A, h1, fun r hr => h2 r (hD r hr)⟩

omit hL hq in
theorem congr {F' : Rec b q → Op V q} (h : Proc L k Z F D) (hF : ∀ r, D r → F' r = F r) : Proc L k Z F' D := by
  obtain ⟨A, h1, h2⟩ := h
  exact ⟨A, h1, fun r hr => (hF r hr).trans (h2 r hr)⟩

include hL hq in
/-- The zero operation. -/
theorem zero : Proc L 1 Z (fun _ => 0) D := by
  refine ⟨fun _ => 0, ?_, fun r _ => by rw [map_zero]⟩
  have h4 := PowBlock.scalar (V := Z ⊕ Fin b) (L := L) hq.out (z := 0) (by simp)
  convert h4 using 1
  ext i j
  simp [choice]

include hL hq in
/-- **Checks.** The operation is zero if the record does not have the property `p`. The domain may be changed for the
records with the property. -/
theorem check (h : Proc L k Z F D) {p : Rec b q → Prop} [DecidablePred p]
    (hp : Fast L 1 k (Code.word q (Fin b)) Code.bool fun w => decide (p (toLex w))) (hZ : #Z + b ≤ L ^ k)
    (hD : ∀ r, D' r → p r → D r) : Proc L (2 * k + 6) Z (fun r => if p r then F r else 0) D' := by
  obtain ⟨A, h1, h2⟩ := h
  have h3 : PowBlock L (k + 1) (choice fun _ : Word (Fin b) q => (0 : Op Z q)) := by
    have h4 := (PowBlock.scalar (V := Z ⊕ Fin b) (L := L) hq.out (z := 0) (by simp)).mono (show 1 ≤ k + 1 by omega)
    convert h4 using 1
    ext i j
    simp [choice]
  refine ⟨fun w => if p (toLex w) then A w else 0, ?_, fun r hr => ?_⟩
  · exact (PowBlock.ite (h1.mono (Nat.le_succ k)) h3 (hp.mono_exp (Nat.le_succ k)) (by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact hZ.trans (LogScale.pow_le_pow q (Nat.le_succ k)))).mono (by omega)
  · change (if p r then F r else 0) = embed Z (if p r then A (ofLex r) else 0)
    split_ifs with hpr
    · exact h2 r (hD r hr hpr)
    · rw [map_zero]

include hL hq in
/-- Adjoints, with complementary digits. -/
theorem star_flip (h : Proc L k Z F D) (hb : b ≤ L ^ k) :
    Proc L (k + 4) Z (fun r => (F (PathSum.flip r))ᴴ) fun r => D (PathSum.flip r) := by
  obtain ⟨A, h1, h2⟩ := h
  have h3 := h1.digits (c := 1) (by norm_num) (fun j : Fin b => ![j]) (fun _ u => Fin.rev (u 0)) (by simpa using hb)
    (by simpa using hb)
  refine ⟨fun w => (A fun i => Fin.rev (w i))ᴴ, ?_, fun r hr => ?_⟩
  · exact hasFamily_zero_iff.mp (HasBlock.hasFamily h3).conjTranspose
  · change (F (PathSum.flip r))ᴴ = _
    rw [h2 _ hr, ← embed_conjTranspose]; rfl

omit hL hq in
/-- A part of the digits. -/
theorem sub (h : Proc L k Z F D) (p : Fin b ↪ Fin c) :
    Proc L k Z (fun ρ : Rec c q => F (toLex fun i => ofLex ρ (p i))) fun ρ => D (toLex fun i => ofLex ρ (p i)) := by
  obtain ⟨A, h1, h2⟩ := h
  exact ⟨fun w => A fun i => w (p i), hasFamily_zero_iff.mp ((HasBlock.hasFamily h1).reindex p), fun ρ hρ => h2 _ hρ⟩

include hL in
/-- Processors for every value of a few digits. -/
theorem cases {F : Rec e q → Rec b q → Op V q} {D : Rec e q → Rec b q → Prop} (h : ∀ u, Proc L k Z (F u) (D u))
    (he : e ≤ 14) (hZ : #Z + b ≤ L ^ k) :
    Proc L (2 * k + 4) Z (fun ρ : Rec (e + b) q => F (PathSum.fst ρ) (PathSum.snd ρ))
      fun ρ => D (PathSum.fst ρ) (PathSum.snd ρ) := by
  choose A h1 h2 using h
  have h3 := (PowBlock.cases (A := fun c w => A (toLex c) w) (fun c => h1 (toLex c)) he
    (by rwa [Fintype.card_coe, Fintype.card_fin]))
  exact ⟨fun w => A (toLex fun i => w (Fin.castAdd b i)) fun i => w (Fin.natAdd e i),
    hasFamily_zero_iff.mp ((HasBlock.hasFamily h3).reindex sndFst), fun ρ hρ => h2 _ _ hρ⟩

omit hL hq in
/-- A larger region. -/
theorem mono_region (h : Proc L k Z F D) (hZ : Z ⊆ Z') : Proc L k Z' F D := by
  obtain ⟨A, h1, h2⟩ := h
  refine ⟨fun w => extendOp (Subtype.impEmbedding (· ∈ Z) (· ∈ Z') hZ) (A w), ?_, fun r hr => ?_⟩
  · exact hasFamily_zero_iff.mp ((HasBlock.hasFamily h1).extend _)
  · rw [KernelPhase.embed_extendOp]; exact h2 r hr

omit hq in
include hL in
/-- **Conjugation by an exact circuit.** The region grows by the depth of the circuit. -/
theorem conj {N : ℕ} [NeZero N] {Z Z' : Finset (Site N)} {F : Rec b q → Op (Site N) q} {D : Rec b q → Prop}
    (h : Proc L k Z F D) {U : Op (Site N) q} {d : ℕ} (hU : HasDepth d U) (hd : d ≤ L ^ k) (hZ : nbhd Z d ⊆ Z') :
    Proc L (k + 1) Z' (fun r => Uᴴ * F r * U) D := by
  obtain ⟨A, h1, h2⟩ := h
  obtain ⟨W, hW, h3⟩ := hU.exists_cone Z
  let j : Z' ↪ Site N := Function.Embedding.subtype (· ∈ Z')
  have hj : univ.map j = Z' := by ext x; simp [j]
  have hW2 : FreeDepthOn (univ.map j) d W := by rw [hj]; exact (hW.mono hZ le_rfl).free
  obtain ⟨W₀, -, hW₀⟩ := exists_extendOp j hW2.supportedOn
  have hW1 : FreeDepth d W₀ := FreeDepthOn.of_extend (e := j) (by rw [hW₀]; exact hW2)
  have hZZ : Z ⊆ Z' := (subset_nbhd Z d).trans hZ
  have h4 := (HasBlock.hasFamily h1).extend (Subtype.impEmbedding (· ∈ Z) (· ∈ Z') hZZ)
  have h5 := ((HasFamily.const (B := Fin b) (HasBlock.of_circuit hW1.conjTranspose)).mul h4).mul
    (HasFamily.const (B := Fin b) (HasBlock.of_circuit hW1))
  refine ⟨fun w => W₀ᴴ * extendOp (Subtype.impEmbedding (· ∈ Z) (· ∈ Z') hZZ) (A w) * W₀, ?_, fun r hr => ?_⟩
  · have h6 := LogScale.mul_pow_le q (L := L) (c := 3) (by norm_num) k
    have h7 := hasFamily_zero_iff.mp (h5.of_eq (α' := 1) (ε' := 0) le_rfl le_rfl (by norm_num) (by norm_num)
      fun _ => rfl)
    exact h7.mono (by omega) (by omega)
  · change Uᴴ * F r * U = embed Z' _
    have h8 : embed Z' W₀ = W := by rw [← KernelPhase.extendOp_subtype]; exact hW₀
    have h9 : SupportedOn Z (F r) := by rw [h2 r hr]; exact supportedOn_embed Z _
    rw [h3 _ h9, map_mul, map_mul, embed_conjTranspose, h8, KernelPhase.embed_extendOp, ← h2 r hr]

end Proc


/-! ### Sites read from the last digits -/

section Digits
variable {q : ℕ} {a b e : ℕ}

def lastDigits (m : ℕ) (h : m ≤ b) (ρ : Rec b q) : Rec m q :=
  toLex fun i => ofLex ρ ⟨b - m + i, by omega⟩

theorem lastDigits_join_right (u : Rec e q) (ρ : Rec b q) {m : ℕ} (h : m ≤ e + b) (h' : m ≤ b) :
    lastDigits m h (PathSum.join u ρ) = lastDigits m h' ρ := by
  refine congrArg toLex (funext fun i => ?_)
  show Fin.append (ofLex u) (ofLex ρ) ⟨e + b - m + i, _⟩ = ofLex ρ ⟨b - m + i, _⟩
  have e1 : (⟨e + b - m + i, by omega⟩ : Fin (e + b)) = Fin.natAdd e ⟨b - m + i, by omega⟩ := by
    ext; simp; omega
  rw [e1, Fin.append_right]

theorem lastDigits_snd (ρ : Rec (e + b) q) {m : ℕ} (h : m ≤ e + b) (h' : m ≤ b) :
    lastDigits m h ρ = lastDigits m h' (PathSum.snd ρ) := by
  conv_lhs => rw [← PathSum.join_fst_snd ρ]
  exact lastDigits_join_right _ _ _ _

theorem lastDigits_join_self (ρ : Rec b q) (s : Rec e q) (h : e ≤ b + e) :
    lastDigits e h (PathSum.join ρ s) = s := by
  refine congrArg toLex (funext fun i => ?_)
  show Fin.append (ofLex ρ) (ofLex s) ⟨b + e - e + i, _⟩ = ofLex s i
  have e1 : (⟨b + e - e + i, by omega⟩ : Fin (b + e)) = Fin.natAdd b i := by ext; simp
  rw [e1, Fin.append_right]

def siteOf {N : ℕ} (o : Site N) (s : Rec (a + a) q) : Site N :=
  digitSite o (ofLex (PathSum.fst s)) (ofLex (PathSum.snd s))
end Digits

section Box
variable {N q : ℕ} [NeZero N] [NeZero q] {L k k' : ℕ} [hL : LogScale q L] [hq : Fact (2 ≤ q)] {a b e : ℕ}
  {o : Site N} {Q Q' : Finset (Site N)}

structure IsBox (L k : ℕ) (o : Site N) (a : ℕ) (Q : Finset (Site N)) (X : PathSum (Rec b q) (Site N) q) : Prop where
  le : a + a ≤ b
  coefs : X.Coefs L k
  proc : ∀ x, Proc L k (nbhd {x} (L ^ k) ∩ Q) X.op fun ρ => siteOf o (lastDigits (a + a) le ρ) = x

include hL hq in
theorem fast_relocate {g : Rec b q → Rec (a + a) q}
    (hg : Fast L 1 k (Code.word q (Fin b)) (Code.word q (Fin (a + a))) fun w => ofLex (g (toLex w)))
    (hb : b + (a + a) ≤ L ^ k) : Fast L 1 (k + 6) (Code.word q (Fin (b + (a + a)))) Code.bool
      fun w => decide (PathSum.snd (toLex w) = g (PathSum.fst (toLex w))) := by
  have h1 : Fast L 1 (k + 2) (Code.word q (Fin (b + (a + a)))) (Code.word q (Fin b))
      fun w i => w (Fin.castAdd (a + a) i) :=
    Fast.read (by simp only [Code.size_word, Fintype.card_fin, one_mul]; omega) (Fin.castAdd (a + a))
      fun _ _ => rfl
  have h2 := hg.comp h1
  have h3 : Fast L 1 (k + 2) (Code.word q (Fin (b + (a + a)))) (Code.word q (Fin (a + a)))
      fun w i => w (Fin.natAdd b i) :=
    Fast.read (by simp only [Code.size_word, Fintype.card_fin, one_mul]; omega) (Fin.natAdd b) fun _ _ => rfl
  have h4 := h3.pair h2
  have h5 := Fast.eq_test (a := Code.word q (Fin (a + a))) (L := L) (N := 1) (k := k)
    (by simp only [Code.size_word, Fintype.card_fin]; omega)
  refine ((h5.comp h4).mono_exp (by omega)).congr fun w => ?_
  refine decide_eq_decide.mpr ?_
  constructor
  · intro h; exact congrArg ofLex h
  · intro h; exact congrArg toLex h

omit hq in
include hL in
/-- The number of sites of a ball of radius `L ^ k`, with the digits. -/
theorem card_ball_le (x : Site N) (Q : Finset (Site N)) {m : ℕ} (hm : m ≤ L ^ k) :
    #(nbhd {x} (L ^ k) ∩ Q) + m ≤ L ^ (2 * k + 1) := by
  have h1 := card_nbhd_singleton_le x (L ^ k)
  have h2 := card_le_card (inter_subset_left (s₁ := nbhd {x} (L ^ k)) (s₂ := Q))
  have h3 := LogScale.le q L
  have h4 := LogScale.one_le_pow q (L := L) k
  have h5 : L ^ (2 * k + 1) = L ^ k * L ^ k * L := by rw [pow_succ, two_mul, pow_add]
  have h6 : (2 * L ^ k + 1) ^ 2 + L ^ k ≤ 10 * (L ^ k * L ^ k) := by nlinarith
  have h7 : 10 * (L ^ k * L ^ k) ≤ L ^ k * L ^ k * L := by nlinarith
  omega

include hL hq in
/-- **Relocation.** The digits `g r` of the site of a record, computed by a classical circuit, are appended. -/
theorem IsBox.relocate {Y : PathSum (Rec b q) (Site N) q} (hc : Y.Coefs L k) (g : Rec b q → Rec (a + a) q)
    (hg : Fast L 1 k (Code.word q (Fin b)) (Code.word q (Fin (a + a))) fun w => ofLex (g (toLex w)))
    (hp : ∀ x, Proc L k (nbhd {x} (L ^ k) ∩ Q) Y.op fun ρ => siteOf o (g ρ) = x) (hb : b + (a + a) ≤ L ^ k) :
    IsBox L (4 * k + 20) o a Q (Y.append g) where
  le := by omega
  coefs := (hc.append g).mono (by omega)
  proc x := by
    have h1 := ((hp x).sub (Fin.castAddEmb (a + a))).mono (show k ≤ 2 * k + 7 by omega)
    have h2 := (fast_relocate hg hb).mono_exp (show k + 6 ≤ 2 * k + 7 by omega)
    have hZ : #(nbhd {x} (L ^ k) ∩ Q) + (b + (a + a)) ≤ L ^ (2 * k + 7) :=
      (card_ball_le (q := q) x Q hb).trans (LogScale.pow_le_pow q (by omega))
    have h3 := h1.check (p := fun σ => PathSum.snd σ = g (PathSum.fst σ)) h2 hZ
      (D' := fun σ => siteOf o (lastDigits (a + a) (by omega) σ) = x) fun σ hσ hp => by
        have e1 : lastDigits (a + a) (by omega) σ = PathSum.snd σ := by
          conv_lhs => rw [← PathSum.join_fst_snd σ]
          exact lastDigits_join_self _ _ _
        have hσ' : siteOf o (lastDigits (a + a) (by omega) σ) = x := hσ
        have hp' : PathSum.snd σ = g (PathSum.fst σ) := hp
        rw [e1, hp'] at hσ'
        exact hσ'
    refine ((h3.mono (by omega)).mono_region (inter_subset_inter_right (nbhd_mono subset_rfl
      (LogScale.pow_le_pow q (by omega))))).congr fun σ _ => rfl

namespace IsBox
variable {X : PathSum (Rec b q) (Site N) q}

include hL in
theorem mono (h : IsBox L k o a Q X) (hk : k ≤ k') : IsBox L k' o a Q X where
  le := h.le
  coefs := h.coefs.mono hk
  proc x := ((h.proc x).mono hk).mono_region (inter_subset_inter_right (nbhd_mono subset_rfl
    (LogScale.pow_le_pow q hk)))

include hL hq in
/-- The same path sum for every value of `e` leading digits. -/
theorem glue_const (h : IsBox L k o a Q X) (hb : e + b ≤ L ^ k) :
    IsBox L (2 * k + 14) o a Q (PathSum.glue fun _ : Rec e q => X) where
  le := by have := h.le; omega
  coefs := h.coefs.glue_const hb
  proc x := by
    have h1 := ((h.proc x).sub (Fin.natAddEmb e)).mono (show k ≤ 2 * k + 14 by omega)
    refine ((h1.mono_region (inter_subset_inter_right (nbhd_mono subset_rfl
      (LogScale.pow_le_pow q (by omega))))).anti fun ρ hρ => ?_).congr fun ρ _ => rfl
    have e1 := lastDigits_snd ρ (by have := h.le; omega) h.le
    have hρ' : siteOf o (lastDigits (a + a) (by have := h.le; omega) ρ) = x := hρ
    rw [e1] at hρ'
    exact hρ'

include hL in
/-- Labels with few digits. -/
theorem glue {Xs : Rec e q → PathSum (Rec b q) (Site N) q} (h : ∀ u, IsBox L k o a Q (Xs u)) (he : e ≤ 14)
    (hb : e + b ≤ L ^ k) (hab : a + a ≤ b) : IsBox L (4 * k + 30) o a Q (PathSum.glue Xs) where
  le := by omega
  coefs := PathSum.Coefs.glue (fun u => (h u).coefs) he hb
  proc x := by
    have hZ : #(nbhd {x} (L ^ k) ∩ Q) + b ≤ L ^ (2 * k + 1) := card_ball_le (q := q) x Q (by omega)
    have h1 := Proc.cases (F := fun u => (Xs u).op) (D := fun u ρ => siteOf o (lastDigits (a + a) (h u).le ρ) = x)
      (fun u => ((h u).proc x).mono (show k ≤ 2 * k + 1 by omega)) he hZ
    refine (((h1.mono (by omega)).mono_region (inter_subset_inter_right (nbhd_mono subset_rfl
      (LogScale.pow_le_pow q (by omega))))).anti fun ρ hρ => ?_).congr fun ρ _ => rfl
    have e1 := lastDigits_snd ρ (by omega) hab
    have hρ' : siteOf o (lastDigits (a + a) (by omega) ρ) = x := hρ
    rw [e1] at hρ'
    exact hρ'

include hL hq in
/-- Ordered products over the values of the first `g` digits. -/
theorem chain {g : ℕ} (h : IsBox L k o a Q X) (hg : g ≤ b) (hb : b ≤ L ^ k) :
    IsBox L (4 * k + 48) o a Q (X.chain (lead hg)) where
  le := h.le
  coefs := h.coefs.chain hg hb
  proc x := ((h.mono (show k ≤ 4 * k + 48 by omega)).proc x).congr fun _ _ => rfl

include hL hq in
/-- Alternating products over the epochs, the values of the first `e` digits. -/
theorem alt (h : IsBox L k o a Q X) (he : e ≤ b) (hb : b ≤ L ^ k) :
    IsBox L (4 * k + 80) o a Q (X.alt (fun r => digitNum (ofLex (lead he r))) 0) where
  le := h.le
  coefs := h.coefs.alt he hb
  proc x := ((h.mono (show k ≤ 4 * k + 80 by omega)).proc x).congr fun _ _ => rfl

include hL hq in
/-- **Adjoints.** The digits are complemented, and the digits of the site are appended again. -/
theorem adj (h : IsBox L k o a Q X) (hb : b + (a + a) ≤ L ^ k) :
    IsBox L (4 * (k + 5) + 20) o a Q (X.adj.append fun σ => PathSum.flip (lastDigits (a + a) h.le σ)) := by
  have hc := (h.coefs.adj (by omega)).mono (le_refl (k + 5))
  have hg : Fast L 1 (k + 5) (Code.word q (Fin b)) (Code.word q (Fin (a + a)))
      fun w => ofLex (PathSum.flip (lastDigits (a + a) h.le (toLex w))) := by
    refine (Fast.digitwise (k := k) (c := 1) (by norm_num)
      (fun (j : Fin (a + a)) => ![(⟨b - (a + a) + j.val, by have := h.le; omega⟩ : Fin b)])
      (fun _ u => Fin.rev (u 0)) (by simp only [Code.size_word, Fintype.card_fin, one_mul]; omega)
      fun _ _ => rfl).mono_exp (by omega)
  refine IsBox.relocate hc _ hg (fun x => ?_) (le_trans hb (LogScale.pow_le_pow q (by omega)))
  have h1 := ((h.proc x).star_flip (by omega)).mono (show k + 4 ≤ k + 5 by omega)
  exact (h1.mono_region (inter_subset_inter_right (nbhd_mono subset_rfl
    (LogScale.pow_le_pow q (by omega))))).congr fun _ _ => rfl

include hL hq in
/-- **Conjugation by an exact circuit.** The support grows by the depth `d` of the circuit. -/
theorem conj (h : IsBox L k o a Q X) {U : Op (Site N) q} {d : ℕ} (hU : HasDepth d U) (hd : d ≤ L ^ k)
    (hQ : nbhd Q d ⊆ Q') : IsBox L (k + 1) o a Q' (X.conj U) where
  le := h.le
  coefs := ⟨(h.coefs.mono (Nat.le_succ k)).ini, (h.coefs.mono (Nat.le_succ k)).nxt, (h.coefs.mono (Nat.le_succ k)).fin⟩
  proc x := by
    refine (h.proc x).conj hU hd ?_
    intro y hy
    obtain ⟨z, hz, hzy⟩ := mem_nbhd.mp hy
    obtain ⟨hz1, hz2⟩ := mem_inter.mp hz
    refine mem_inter.mpr ⟨?_, hQ (mem_nbhd.mpr ⟨z, hz2, hzy⟩)⟩
    obtain ⟨w, hw, hwz⟩ := mem_nbhd.mp hz1
    have h1 := LogScale.mul_pow_le q (L := L) (c := 2) (by norm_num) k
    refine mem_nbhd.mpr ⟨w, hw, ?_⟩
    have := Site.dist_triangle w z y
    rw [mem_singleton.mp hw] at hwz this ⊢
    omega

include hL hq in
/-- A factor `c`, `‖c‖ ≤ 1`, for every record. -/
theorem scale (h : IsBox L k o a Q X) {c : ℂ} (hc : ‖c‖ ≤ 1) : IsBox L (k + 2) o a Q (X.scale c) where
  le := h.le
  coefs := by
    have h1 := (PowBlock.diag_const (q := q) (B := Fin b) (L := L) (z := c) hc).mono (show 1 ≤ k + 1 by omega)
    have h2 := (PowBlock.diag_const (q := q) (B := Fin b ⊕ Fin b) (L := L) (z := c) hc).mono
      (show 1 ≤ k + 1 by omega)
    exact ⟨(h1.diag_mul (h.coefs.ini.mono (Nat.le_succ k))).mono (by omega),
      (h2.diag_mul (h.coefs.nxt.mono (Nat.le_succ k))).mono (by omega), h.coefs.fin.mono (by omega)⟩
  proc x := ((h.mono (show k ≤ k + 2 by omega)).proc x).congr fun _ _ => rfl

/-- The places of the digits of the site, the last `a + a` digits. -/
def sitePlaces (h : a + a ≤ b) : (Fin a → Fin b) × (Fin a → Fin b) :=
  (fun i => ⟨b - (a + a) + i.val, by omega⟩, fun i => ⟨b - (a + a) + (a + i.val), by omega⟩)

theorem readSite_sitePlaces (h : a + a ≤ b) (w : Word (Fin b) q) :
    readSite o (sitePlaces h).1 (sitePlaces h).2 w = siteOf o (lastDigits (a + a) h (toLex w)) := rfl

omit hq in
/-- **The format of the executor.** -/
theorem small (h : IsBox L k o a Q X) (hQ : Q ⊆ digitBox q a o) :
    X.Small (L ^ k) (L ^ k) (digitBox q a o) (readSite o (sitePlaces h.le).1 (sitePlaces h.le).2) where
  ini := h.coefs.ini
  nxt := h.coefs.nxt
  fin := h.coefs.fin
  op x := by
    obtain ⟨A, h1, h2⟩ := (h.proc x).mono_region (inter_subset_inter (Subset.refl (nbhd {x} (L ^ k))) hQ)
    exact ⟨A, h1, fun w hw => h2 (toLex w) hw⟩

end IsBox

end Box

end GibbsDepth
