import GibbsDepth.ClassicalJoin
import GibbsDepth.ClassicalGroups
import GibbsDepth.ClassicalBlocks

/-! The t-th operation of every cell. Records are strings of `b` digits. The first `g` digits are the cell, and
the operations of a cell are done in the lexicographic order of the records. -/

noncomputable section
open Matrix Finset
namespace GibbsDepth

variable {q : ℕ} [NeZero q]

/-- The first `g` digits. -/
def cellOf {b g : ℕ} (hg : g ≤ b) (r : Word (Fin b) q) : Word (Fin g) q := fun i => r (Fin.castLE hg i)

/-- The `t`-th operation of the cell `c`. -/
def operation {n b g : ℕ} (hg : g ≤ b) (x : Fin n → Word (Fin b) q) (t : ℕ) (c : Word (Fin g) q) :
    Option (Word (Fin b) q) :=
  (entries (cellOf hg) (x ∘ Tuple.sort fun i => toLex (x i)) c)[t]?

theorem exists_operation_circuit (hq : 2 ≤ q) {n b g : ℕ} (hg : g ≤ b) (hn : 0 < n) (t : Fin n) {J : Type}
    [Fintype J] [DecidableEq J] [Nonempty J] (cell : J → Word (Fin g) q) :
    let L := logSize q (n + Fintype.card J) b
    ∃ (w : ℕ) (_ : w ≤ (n + Fintype.card J) * L ^ 130),
      haveI : Fact (2 ≤ q) := ⟨hq⟩
      Computes (L ^ 131) w ((Code.word q (Fin b)).pi (Fin n)) ((Code.word q (Fin b)).option.pi J)
        fun x j => operation hg x t (cell j) := by
  intro L
  haveI : Fact (2 ≤ q) := ⟨hq⟩
  haveI : NeZero (n + Fintype.card J) := ⟨by omega⟩
  have hL := LogScale.le q L
  have h1 := le_logSize q (n + Fintype.card J) b
  have hb : b ≤ L ^ 1 := by rw [pow_one]; omega
  have hbs : (Code.word q (Fin b)).size ≤ L ^ 1 := by simpa using hb
  have hgs : (Code.word q (Fin g)).size ≤ L ^ 1 := by simpa using hg.trans hb
  -- the cell of a record
  have hkey : Fast L 1 3 (Code.word q (Fin b)) (Code.word q (Fin g)) (cellOf hg) :=
    Fast.read (k := 1) (by simpa using hg.trans hb) (fun i => Fin.castLE hg i) fun _ _ => rfl
  -- the sorted array
  have h2 := Fast.sort (N := n + Fintype.card J) (n := n) (a := Code.word q (Fin b)) (k := 6)
    (key := fun r => toLex r) (hbs.trans (Nat.pow_le_pow_right (by omega) (by omega))) (Fast.le_word hb)
    (by omega)
  -- the requests
  have h3 : Fast L (n + Fintype.card J) 5 ((Code.word q (Fin b)).pi (Fin n))
      (((Code.word q (Fin g)).prod (Code.fin n)).pi J) fun _ j => (cell j, t) := by
    refine Fast.const_array (k := 2) ?_ (by omega) _
    have h4 : Nat.clog q n ≤ L := (Nat.clog_anti_left (by omega) hq).trans
      ((Nat.clog_mono_right 2 (Nat.le_add_right n (Fintype.card J))).trans (by omega))
    simp only [Code.size_prod, Code.size_fin]
    rw [pow_one] at hgs
    nlinarith
  have h5 := Fast.nth (N := n + Fintype.card J) (J := J) (m := n) (k := 3)
    (hbs.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    (hgs.trans (Nat.pow_le_pow_right (by omega) (by omega))) hkey le_rfl
    ((Nat.le_add_right n (Fintype.card J)).trans Records.le)
  exact ⟨_, le_rfl, ((h5.comp (h2.pair h3)).mono_exp (by omega : _ ≤ 130)).computes⟩

end GibbsDepth
