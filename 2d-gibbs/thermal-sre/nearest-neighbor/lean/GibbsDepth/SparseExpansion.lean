import GibbsDepth.Blocks
import GibbsDepth.GateCalculus

/-!
# Sparse expansions

The common format of the expansions of the thermal gates, of the weak gates of the change of scale, and of the kernel
projections. It is also the input of the executor (`ExecStatement.lean`).

**Path sums.** A record `r : R` stands for one local operation `X.op r`. A path is a list `r₁, …, rₙ` of records with
the coefficient `ini r₁ * nxt r₁ r₂ * ⋯ * nxt rₙ₋₁ rₙ * fin rₙ`. The order of the path is only used for the coefficient.
The operations are multiplied in the order of the records: `R` is linearly ordered, and the smallest record gives the
leftmost factor. Every record has the same weight `ζ`, so the sum is `∑ₙ ζ ^ n ∑_{r₁ … rₙ} coef • word`. All other
numbers are part of the coefficients (moduli at most one) or of the operations (contractions).

**Separators.** Let `P` be a projection and let `ep r < A` be the epoch of the record `r`. In `sepWord` the
operations of different epochs are separated by `P`: the value is `P E₀ P E₁ P ⋯ E_{A-1} P` with the product `E_a` of the
operations of the epoch `a`. For `P = 1` and `A = 1` this is the product of all operations.

**Records as strings.** For circuits the records are strings of `b` digits, `Rec b q`, in the lexicographic order. The
position of the operation can be read from the digits. `PathSum.Small X T S Q loc` says that the coefficients are
small diagonal blocks, and that for every site `x` one small circuit (depth `T`, blanks `S`) on the ball of radius `S` about
`x`, on the digits of the record and on blanks (a processor) executes all operations at `x`. If the side `q ^ a` of the
box is at least `L`, the box is the whole torus, and the coordinates are taken modulo `L`.

**Families.** `Expansion l …` contains expansions of the changes `g - 1` of all gates `g` of the list `l` in one path sum.
The leading digits of a record are the label of the gate. They increase along the list and are constant along a path.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase

/-! ### Path sums -/

/-- **Path sums.** Coefficients and operations of the records, see the head of the file. -/
structure PathSum (R V : Type*) (q : ℕ) where
  /-- The factor of the first record of a path. -/
  ini : R → ℂ
  /-- The factor of two consecutive records. -/
  nxt : R → R → ℂ
  /-- The factor of the last record. -/
  fin : R → ℂ
  /-- The operation of a record. -/
  op : R → Op V q

namespace PathSum

section Defs
variable {R V : Type*} {q : ℕ} (X : PathSum R V q)

/-- The factors of a path behind its first record. -/
def tail : R → List R → ℂ
  | r, [] => X.fin r
  | r, s :: l => X.nxt r s * tail s l

/-- The coefficient of a path. The empty path has the coefficient one. -/
def coef : List R → ℂ
  | [] => 1
  | r :: l => X.ini r * X.tail r l

/-- The paths that start with a record of the class `γ`. -/
def only {ι : Type*} [DecidableEq ι] (gid : R → ι) (γ : ι) : PathSum R V q :=
  { X with ini := fun r => if gid r = γ then X.ini r else 0 }

variable [Fintype V] [DecidableEq V] [LinearOrder R]

/-- The product of the operations of a list of records, in the order of the records. -/
def word (l : List R) : Op V q := ((l.insertionSort (· ≤ ·)).map X.op).prod

/-- The product `P E₀ P E₁ P ⋯ E_{A-1} P`, where `E_a` is the product of the operations of the epoch `a`. -/
def sepWord (ep : R → ℕ) (A : ℕ) (P : Op V q) (l : List R) : Op V q :=
  P * ((List.range A).map fun a => X.word (l.filter fun r => decide (ep r = a)) * P).prod

variable [Fintype R]

/-- The sum over the paths with `n` records. -/
def part (n : ℕ) : Op V q := ∑ v : Fin n → R, X.coef (List.ofFn v) • X.word (List.ofFn v)

/-- The sum over the paths with `n` records, with separators. -/
def sepPart (ep : R → ℕ) (A : ℕ) (P : Op V q) (n : ℕ) : Op V q :=
  ∑ v : Fin n → R, X.coef (List.ofFn v) • X.sepWord ep A P (List.ofFn v)

/-- The sum over all nonempty paths, with the weight `ζ` for every record. -/
def sum (ζ : ℝ) : Op V q := ∑' n : ℕ, (ζ : ℂ) ^ (n + 1) • X.part (n + 1)

/-- **The input of the executor**: the sum over all paths with at most `m` records, including the empty path, with
separators. -/
def run (ep : R → ℕ) (A : ℕ) (P : Op V q) (ζ : ℝ) (m : ℕ) : Op V q :=
  ∑ n ∈ range (m + 1), (ζ : ℂ) ^ n • X.sepPart ep A P n

end Defs

end PathSum

/-! ### Records as strings of digits -/

/-- Records that are strings of `b` digits, in the lexicographic order. -/
abbrev Rec (b q : ℕ) := Lex (Word (Fin b) q)

/-- The number with the digits `w` in the base `q`. The first digit is the most significant one. -/
def digitNum {a q : ℕ} (w : Word (Fin a) q) : ℕ := ∑ i, (w i : ℕ) * q ^ (a - 1 - (i : ℕ))

/-- The first `g` digits of a record. -/
def lead {b q g : ℕ} (hg : g ≤ b) (r : Rec b q) : Rec g q := toLex fun i => ofLex r (Fin.castLE hg i)

/-- The site with given digits of the two coordinates, relative to the corner `o`. -/
def digitSite {L a q : ℕ} (o : Site L) (u v : Word (Fin a) q) : Site L :=
  (o.1 + (digitNum u : ZMod L), o.2 + (digitNum v : ZMod L))

/-- The box of side `q ^ a` with the corner `o`. Its sites are the sites `digitSite o u v`. -/
def digitBox {L : ℕ} (q a : ℕ) (o : Site L) : Finset (Site L) := box o.1 o.2 (q ^ a) (q ^ a)

/-- The site that is read from the digits of a record at the places `px` and `py`. -/
def readSite {L a b q : ℕ} (o : Site L) (px py : Fin a → Fin b) (w : Word (Fin b) q) : Site L :=
  digitSite o (fun i => w (px i)) fun i => w (py i)

/-! ### Small circuits -/

/-- **Small local circuits for a path sum.** The number `T` bounds depths, and `S` bounds numbers of blanks and radii. The
three coefficients are blocks of diagonal operators on the digits. For every site `x` there is one processor: a circuit on
the ball of radius `S` about `x` (inside `Q`), on the digits of a record and on blanks, whose matrix element between
blanks applies the operation of every record at `x`. It may do anything on the other records. -/
structure PathSum.Small {L q b : ℕ} [NeZero L] [NeZero q] (X : PathSum (Rec b q) (Site L) q) (T S : ℕ)
    (Q : Finset (Site L)) (loc : Word (Fin b) q → Site L) : Prop where
  ini : HasBlock T S 1 (diagonal fun w : Word (Fin b) q => X.ini (toLex w))
  nxt : HasBlock T S 1 (diagonal fun w : Word (Fin b ⊕ Fin b) q =>
    X.nxt (toLex fun i => w (.inl i)) (toLex fun i => w (.inr i)))
  fin : HasBlock T S 1 (diagonal fun w : Word (Fin b) q => X.fin (toLex w))
  op : ∀ x, ∃ A : Word (Fin b) q → Op (nbhd {x} S ∩ Q : Finset (Site L)) q, HasBlock T S 1 (choice A) ∧
    ∀ w, loc w = x → X.op (toLex w) = embed (nbhd {x} S ∩ Q) (A w)

/-! ### Expansions of the gates of a list -/

/-- **Expansions of the gates of a list.** One path sum on strings of `b` digits expands the changes `g - 1` of all
gates `g` of `l`, up to the error `δ`. The first `g` digits of a record are the label of the gate. The labels `lab k`
increase along the list, they are constant along a path, and labels that are not used give no contribution. All
operations lie in the box of side `q ^ a` with the corner `o`. -/
structure Expansion {L q : ℕ} [NeZero L] [NeZero q] (l : List (Gate (Site L) q)) (o : Site L)
    (a T S g b : ℕ) (ζ δ : ℝ) where
  X : PathSum (Rec b q) (Site L) q
  px : Fin a → Fin b
  py : Fin a → Fin b
  g_le : g ≤ b
  lab : Fin l.length → Rec g q
  small : X.Small T S (digitBox q a o) (readSite o px py)
  same : ∀ r r', lead g_le r ≠ lead g_le r' → X.nxt r r' = 0
  lab_mono : StrictMono lab
  value : ∀ k, ‖(X.only (lead g_le) (lab k)).sum ζ - ((l.get k).op - 1)‖ ≤ δ
  rest : ∀ γ, (∀ k, lab k ≠ γ) → (X.only (lead g_le) γ).sum ζ = 0

end GibbsDepth
