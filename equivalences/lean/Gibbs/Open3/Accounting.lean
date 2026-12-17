import Gibbs.Open3.LocalLog
import Gibbs.Open3.Allocate

/-!
# A uniform comparison for sums of connected logarithms

The set X can be the fixed syndrome or the side line. The same estimate
therefore applies to the real mixture and to the two oriented complex sums.
-/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open Gibbs.Bicolor hiding count
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d k n R L a c r : ℕ} {Λ C X Y D F P T Ω : Region d}
  {A B : Flags d} {U V : Finset (Region d)} {M N : Sensor Λ} {x : Site d}
  {Z : Code Λ} {s t b : Bits Λ} {p : Site d → ℂ} {μ : ℂ} {γ : ℝ}

namespace Bath
variable {H : Bath Λ} {I J : Sensor Λ} {q : ℝ}

open Gas Real
variable {T₀ : ℕ} {g g' : Gas.Parameters d 50 480}

variable {Q : Index d} {N₀ : ℕ} {w w' : Flags d → ℂ} {K C : ℝ}

variable {δ : Index d → ℝ} {D₀ : ℕ}
  {α : Type} [DecidableEq α] {B' : Finset α} {patches : α → Region d} {t' : α → ℝ}

structure Control (Λ P : Region d) (g g' : Gas.Parameters d 50 480)
    (δ : Index d → ℝ) : Prop where
  all : ∀ Q ∈ book Λ, |δ Q| ≤ 2 * g.majorant Q
  cheap : ∀ Q ∈ book Λ, Disjoint (area Q) P → |δ Q| ≤ 2 * g'.majorant Q

lemma control (r : Regular H) (m : Simple M) (h : Fits H M g.activity)
    (b : Fits H.bare M g'.activity) (U : ListOf d) :
    Control Λ H.paths g g' (fun Q => H.entry M Q U) :=
  ⟨fun _ i => entry_bound r m h i U,fun _ i j => cheap_entry r m b i j U⟩

structure Tails (Λ : Region d) (n N₀ : ℕ) (g g' : Gas.Parameters d 50 480) : Prop where
  rate : 1 ≤ g.a
  long : 2 * (exp (-(g.a-1)*N₀) * Λ.card) ≤ 1
  ordinary : 2 * (exp (-g'.a*n) * Λ.card) ≤ 1

lemma Tails.sum (h : Tails Λ n N₀ g g') :
    ∑ Q ∈ Bath.long Λ N₀, 2 * g.majorant Q * exp (count Q) ≤ 1 :=
  (long_tail h.rate _ _).trans h.long

lemma Control.tail (h : Control Λ P g g' δ) (a : Tails Λ n N₀ g g')
    {E : Finset (Index d)} (i : E ⊆ long Λ N₀) :
    |∑ Q ∈ E, δ Q| ≤ 1 := by
  refine pay_subset i ?_ ?_ a.sum
  · exact fun _ j => (h.all _ (long_sub (i j))).trans
      (le_mul_of_one_le_right (mul_nonneg zero_le_two (g.majorant_nonneg _))
        (one_le_exp (Nat.cast_nonneg _)))
  exact fun _ _ => mul_nonneg (mul_nonneg zero_le_two (g.majorant_nonneg _)) (exp_pos _).le

def Far (P : Region d) (n : ℕ) (Q : Index d) := Disjoint (area Q) P ∧ n ≤ count Q

lemma Control.far (h : Control Λ P g g' δ) (a : Tails Λ n N₀ g g')
    {E : Finset (Index d)} (i : E ⊆ book Λ) (k : ∀ Q ∈ E, Far P n Q) :
    ∑ Q ∈ E, δ Q ≤ 1 := by
  refine le_trans (sum_le_sum fun Q j => (le_abs_self _).trans
    (h.cheap _ (i j) (k Q j).1)) ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (g'.total_tail' (sparse _) flags_loc i
    (fun Q j => Nat.cast_le.mpr (k Q j).2)) zero_le_two).trans a.ordinary

lemma Control.near (h : Control Λ P g g' δ) (a : Tails Λ n N₀ g g')
    {E : Finset (Index d)} (i : E ⊆ book Λ) (c : Toll d D₀ C)
    (k : ∀ Q ∈ E, ReachesSet area count D₀ X Q) :
    ∑ Q ∈ E, δ Q ≤ 2 * (C * X.card) := by
  refine le_trans (sum_le_sum fun Q j => (le_abs_self _).trans (h.all _ (i j))) ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (g.nearby (sparse _) flags_loc a.rate c i k) zero_le_two

structure Account (Λ P X : Region d) (n N₀ D₀ : ℕ) (δ : Index d → ℝ)
    (B' : Finset α) (patches : α → Region d) (t' : α → ℝ) : Prop where
  sub : ∀ b ∈ B', patches b ⊆ Λ
  separate : (B' : Set α).PairwiseDisjoint patches
  pay : ∀ b ∈ B', ∑ Q ∈ book (patches b), δ Q ≤ t' b
  cover : ∀ Q ∈ short Λ N₀, δ Q ≠ 0 → (∀ b ∈ B', ¬area Q ⊆ patches b) →
    ReachesSet area count D₀ X Q ∨ Far P n Q

omit [DecidableEq α] in
lemma book_disjoint (i : Disjoint X Y) : Disjoint (book X) (book Y) := by
  apply disjoint_left.mpr
  intro Q x y
  obtain ⟨a,b⟩ := Gas.populated x
  exact disjoint_left.mp i (area_sub x b) (area_sub y b)

omit [DecidableEq α] in
theorem Account.short_sum (h : Account Λ P X n N₀ D₀ δ B' patches t')
    (b : Control Λ P g g' δ) (a : Tails Λ n N₀ g g') (c : Toll d D₀ C) :
    ∑ Q ∈ short Λ N₀, δ Q ≤ (∑ z ∈ B', t' z) + (2 * (C * X.card)+1) + 1 := by
  have l : ∀ z ∈ B', book (patches z) ⊆ book Λ := by
    intro z i
    rw [restrict_book (h.sub _ i)]
    exact filter_subset ..
  have p : (B' : Set α).PairwiseDisjoint (fun z => book (patches z)) :=
    fun _ i _ j e => book_disjoint (h.separate i j e)
  refine allocate (p := ReachesSet area count D₀ X) (q := Far P n)
    (divided Λ N₀).symm l p h.pay ?_ (fun _ i => b.near a i c) (fun _ i => b.far a i)
      (fun _ i => b.tail a i)
  intro Q i j k
  apply h.cover Q i j
  intro z u v
  apply k z u
  rw [restrict_book (h.sub _ u)]
  exact mem_filter.mpr ⟨short_sub i,v⟩

omit [DecidableEq α] in
theorem Account.total (h : Account Λ P X n N₀ D₀ δ B' patches t')
    (b : Control Λ P g g' δ) (a : Tails Λ n N₀ g g') (c : Toll d D₀ C) :
    ∑ Q ∈ book Λ, δ Q ≤ (∑ z ∈ B', t' z) + 2 * (C * X.card) + 3 := by
  have s := h.short_sum b a c
  have t := (abs_le.mp (b.tail a (Subset.refl _))).2
  rw [← divided Λ N₀,sum_union (Bath.separate _ _)]
  linarith

end Bath
end Gibbs.Open3
