import GibbsDepth.WordPaths
import GibbsDepth.ClassicalDigits

/-!
# Records with big digits

The records of the thermal gates (`GateRecords.lean`) have a fixed number `m` of fields, and every field is a number
below `q ^ d`. Such a record is a string of `m` big digits of base `q ^ d`, `Rec m (q ^ d)`, and its order is the
lexicographic order of the fields. Written in base `q`, it is a string of `m * d` digits (`bigEmb`), with the same
order; the first `d` digits are the first field (`lead_bigEmb`).

* `smallDigits d x`: the `d` digits of base `q` of a number `x < q ^ d`, the most significant first.
* `bigWord`, `lexNum_bigWord`, `bigEmb : Rec m (q ^ d) ↪o Rec (m * d) q`.
* `lead_bigEmb`: the label of an encoded record is read from its first field.
-/

noncomputable section
open Finset

namespace GibbsDepth

namespace GateRecords

variable {q : ℕ} [NeZero q]

/-- The `d` digits of base `q` of a number below `q ^ d`, the most significant first. -/
def smallDigits (d : ℕ) (x : Fin (q ^ d)) : Word (Fin d) q := (lexNum q d).symm x

theorem lexNum_smallDigits (d : ℕ) (x : Fin (q ^ d)) : lexNum q d (smallDigits d x) = x :=
  (lexNum q d).apply_symm_apply x

theorem smallDigits_lt_iff (d : ℕ) (x y : Fin (q ^ d)) :
    toLex (smallDigits d x) < toLex (smallDigits (q := q) d y) ↔ x < y := by
  rw [← lexNum_lt_iff, lexNum_smallDigits, lexNum_smallDigits]

theorem smallDigits_strictMono (d : ℕ) :
    StrictMono fun x : Fin (q ^ d) => toLex (smallDigits (q := q) d x) := fun x y h =>
  (smallDigits_lt_iff d x y).mpr h

/-- **Big digits in base `q`.** The big digit `i` of base `q ^ d` occupies the places `d i, …, d i + d - 1`. -/
def bigWord (d m : ℕ) (w : Word (Fin m) (q ^ d)) : Word (Fin (m * d)) q := fun p =>
  smallDigits d (w (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2

theorem bigWord_apply (d m : ℕ) (w : Word (Fin m) (q ^ d)) (i : Fin m) (j : Fin d) :
    bigWord d m w (finProdFinEquiv (i, j)) = smallDigits d (w i) j := by
  simp [bigWord]

theorem exponent_eq {m d i j : ℕ} (hi : i < m) (hj : j < d) :
    m * d - 1 - (j + d * i) = d * (m - 1 - i) + (d - 1 - j) := by
  obtain ⟨u, rfl⟩ : ∃ u, m = i + 1 + u := ⟨m - i - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, d = j + 1 + v := ⟨d - j - 1, by omega⟩
  have e1 : (i + 1 + u) * (j + 1 + v) - 1 - (j + (j + 1 + v) * i) = (j + 1 + v) * u + v := by
    have : (i + 1 + u) * (j + 1 + v) = (j + (j + 1 + v) * i) + ((j + 1 + v) * u + v) + 1 := by ring
    omega
  rw [e1, show i + 1 + u - 1 - i = u by omega, show j + 1 + v - 1 - j = v by omega]

/-- The number of a string of big digits is the number of its digits in base `q`. -/
theorem lexNum_bigWord (d m : ℕ) (w : Word (Fin m) (q ^ d)) :
    (lexNum q (m * d) (bigWord d m w) : ℕ) = lexNum (q ^ d) m w := by
  rw [lexNum_val, lexNum_val, ← (finProdFinEquiv (m := m) (n := d)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have h1 : ∀ j : Fin d, ((bigWord d m w (finProdFinEquiv (i, j)) : ℕ)) *
      q ^ (m * d - 1 - (finProdFinEquiv (i, j) : ℕ)) =
      ((smallDigits d (w i) j : ℕ) * q ^ (d - 1 - (j : ℕ))) * (q ^ d) ^ (m - 1 - (i : ℕ)) := fun j => by
    rw [bigWord_apply, finProdFinEquiv_apply_val, exponent_eq i.2 j.2, pow_add, ← pow_mul]
    ring
  rw [sum_congr rfl fun j _ => h1 j, ← sum_mul, ← lexNum_val, lexNum_smallDigits]

theorem bigWord_lt_iff (d m : ℕ) (w w' : Word (Fin m) (q ^ d)) :
    toLex (bigWord d m w) < toLex (bigWord d m w') ↔ toLex w < toLex w' := by
  rw [← lexNum_lt_iff, ← lexNum_lt_iff, Fin.lt_def, Fin.lt_def, lexNum_bigWord, lexNum_bigWord]

theorem bigWord_injective (d m : ℕ) : Function.Injective (bigWord (q := q) d m) := fun w w' h => by
  have h1 := lexNum_bigWord d m w
  rw [h, lexNum_bigWord] at h1
  exact (lexNum (q ^ d) m).injective (Fin.ext h1.symm)

/-- **The encoding of records with big digits** as strings of digits of base `q`. It preserves the order. -/
def bigEmb (d m : ℕ) : Rec m (q ^ d) ↪o Rec (m * d) q :=
  OrderEmbedding.ofStrictMono (fun r => toLex (bigWord d m (ofLex r))) fun r r' h =>
    (bigWord_lt_iff d m (ofLex r) (ofLex r')).mpr h

theorem bigEmb_apply (d m : ℕ) (r : Rec m (q ^ d)) : bigEmb d m r = toLex (bigWord d m (ofLex r)) := rfl

/-- **The label of an encoded record** consists of the digits of its first field. -/
theorem lead_bigEmb {d m : ℕ} (hm : 0 < m) (hd : d ≤ m * d) (r : Rec m (q ^ d)) :
    lead hd (bigEmb d m r) = toLex (smallDigits d (ofLex r ⟨0, hm⟩)) := by
  funext j
  change bigWord d m (ofLex r) (Fin.castLE hd j) = _
  have e : Fin.castLE hd j = finProdFinEquiv ((⟨0, hm⟩ : Fin m), j) := by
    ext; simp [finProdFinEquiv_apply_val]
  rw [e, bigWord_apply]
  rfl

end GateRecords

end GibbsDepth
