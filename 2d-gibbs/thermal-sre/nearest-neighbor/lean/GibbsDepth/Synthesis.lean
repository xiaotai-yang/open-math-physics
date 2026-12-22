import GibbsDepth.Routing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.InformationTheory.Hamming

/-!
# Exact synthesis of block unitaries

`exact_synthesis` is the main result of this file. Every unitary supported on a nonempty
connected region `Λ` is a product of at most `exp(C |Λ|)` layers of one-site and
nearest-neighbor gates inside `Λ`, with a constant `C` that depends only on the local
dimension `q`. The synthesis is exact, it uses no other site, and it keeps the global phase.
`ConnectedRegion.depthOn` has the explicit bound `(144 q²)^|Λ|`.

The proof follows Sections 21.3 and 22.1 of the paper.

* `Synth.exists_twoProd`: elimination writes a unitary matrix of size `N`, up to a phase, as
  at most `3 N²` relative phases `diag(e^{it}, e^{-it})` and real rotations on pairs of basis
  words. The phase of the last word is spread over the relative phases, as in Eq. (539).
* `ConnectedRegion.depthOn_two`: a two-level gate on two words at Hamming distance `k` is
  conjugated to words at distance one by induction on `k`.
* `Synth.lift_two`: for two words that differ only at `x` it is a gate at `x` that is
  controlled by all other sites of `Λ`.
* `Synth.ctl_insert`: the controls are added one by one with a commutator. Both one-parameter
  groups consist of commutators, since `g t = [g (t / 2), B]` when `B` inverts `g`. So no
  diagonalization in `SU(q)` is needed.
* `ConnectedRegion.depthOn_pair`: a gate with one control between distant sites is brought to
  neighboring sites by swaps along a path in `Λ`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
namespace Synth

/-! ### Two-level matrices -/

section TwoLevel
variable {ι : Type*} [DecidableEq ι]

/-- The basis vectors `i` and `j` as the columns of a matrix. -/
def cols (i j : ι) : Matrix ι (Fin 2) ℂ := (1 : Matrix ι ι ℂ).submatrix id ![i, j]

/-- The `2 × 2` matrix `g` on the span of the basis vectors `i` and `j`, and the identity on
all other basis vectors. -/
def two (i j : ι) (g : Matrix (Fin 2) (Fin 2) ℂ) : Matrix ι ι ℂ :=
  1 + cols i j * (g - 1) * (cols i j)ᴴ

variable {i j : ι} {g h : Matrix (Fin 2) (Fin 2) ℂ}

theorem cols_isometry [Fintype ι] (hij : i ≠ j) : (cols i j)ᴴ * cols i j = 1 := by
  have : Function.Injective ![i, j] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  rw [cols, conjTranspose_submatrix, conjTranspose_one,
    ← submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.one_mul, submatrix_one _ this]

@[simp] theorem two_one : two i j 1 = 1 := by simp [two]

theorem two_star : (two i j g)ᴴ = two i j gᴴ := by
  simp [two, conjTranspose_mul, Matrix.mul_assoc]

theorem cols_mulVec (w : Fin 2 → ℂ) (k : ι) :
    (cols i j *ᵥ w) k = (if k = i then w 0 else 0) + if k = j then w 1 else 0 := by
  simp [cols, mulVec, dotProduct, one_apply]

variable [Fintype ι]

theorem two_mul (hij : i ≠ j) : two i j (g * h) = two i j g * two i j h := by
  have e : cols i j * (g - 1) * (cols i j)ᴴ * (cols i j * (h - 1) * (cols i j)ᴴ) =
      cols i j * ((g - 1) * (h - 1)) * (cols i j)ᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (cols i j)ᴴ, cols_isometry hij, Matrix.one_mul]
  have e' : g * h - 1 = (g - 1) + (h - 1) + (g - 1) * (h - 1) := by noncomm_ring
  rw [two, two, two, e', Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, ← e]
  noncomm_ring

/-- Conjugation by a unitary that maps the pair `(i, j)` to `(i', j')`. -/
theorem two_conj {i' j' : ι} {T : Matrix ι ι ℂ} (hT : T * Tᴴ = 1)
    (hc : T * cols i j = cols i' j') : T * two i j g * Tᴴ = two i' j' g := by
  rw [two, two, ← hc, conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hT]
  simp only [Matrix.mul_assoc]

theorem cols_star_mulVec (v : ι → ℂ) : (cols i j)ᴴ *ᵥ v = ![v i, v j] := by
  funext a
  fin_cases a <;> simp [cols, mulVec, dotProduct, one_apply]

theorem two_mulVec (hij : i ≠ j) (v : ι → ℂ) (k : ι) :
    (two i j g *ᵥ v) k = if k = i then g 0 0 * v i + g 0 1 * v j
      else if k = j then g 1 0 * v i + g 1 1 * v j else v k := by
  rw [two, add_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, cols_star_mulVec,
    Pi.add_apply, cols_mulVec]
  by_cases h₁ : k = i
  · subst h₁
    simp [hij, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · by_cases h₂ : k = j
    · subst h₂
      simp [h₁, mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [h₁, h₂]

theorem two_unitary (hij : i ≠ j) (hg : g * gᴴ = 1) : two i j g ∈ unitary (Matrix ι ι ℂ) := by
  have hg' : gᴴ * g = 1 := mul_eq_one_comm.mp hg
  rw [Unitary.mem_iff, star_eq_conjTranspose, two_star, ← two_mul hij, ← two_mul hij, hg, hg']
  exact ⟨two_one, two_one⟩

/-- A two-level matrix fixes the other basis vectors. -/
theorem two_fix (hij : i ≠ j) {k : ι} (hi : k ≠ i) (hj : k ≠ j) :
    two i j g *ᵥ Pi.single k 1 = Pi.single k 1 := by
  funext l
  rw [two_mulVec hij]
  by_cases h₁ : l = i
  · subst h₁; simp [hi.symm, hj.symm]
  · by_cases h₂ : l = j
    · subst h₂; simp [hi.symm, hj.symm]
    · simp [h₁, h₂]

end TwoLevel

/-! ### Two one-parameter groups -/

/-- A unitary one-parameter group `g` and a unitary `B` that inverts it by conjugation. Then
`g t` is the commutator of `g (t / 2)` and `B`. -/
structure Flow {κ : Type*} [Fintype κ] [DecidableEq κ] (g : ℝ → Matrix κ κ ℂ)
    (B : Matrix κ κ ℂ) : Prop where
  add : ∀ s t, g (s + t) = g s * g t
  zero : g 0 = 1
  star : ∀ t, (g t)ᴴ = g (-t)
  unit : B * Bᴴ = 1
  flip : ∀ t, B * g t * Bᴴ = g (-t)

namespace Flow
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {g : ℝ → Matrix κ κ ℂ} {B : Matrix κ κ ℂ}

theorem cancel (h : Flow g B) (t : ℝ) : g t * g (-t) = 1 := by
  rw [← h.add, add_neg_cancel, h.zero]

theorem commutator (h : Flow g B) (t : ℝ) :
    g (t / 2) * B * g (-(t / 2)) * Bᴴ = g t := by
  rw [Matrix.mul_assoc (g (t / 2)), Matrix.mul_assoc (g (t / 2)), h.flip, neg_neg, ← h.add,
    add_halves]

/-- A one-parameter group of two-level matrices. -/
theorem two {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    {g : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {B : Matrix (Fin 2) (Fin 2) ℂ} (h : Flow g B) :
    Flow (fun t => two i j (g t)) (Synth.two i j B) where
  add s t := by rw [h.add, two_mul hij]
  zero := by rw [h.zero, two_one]
  star t := by rw [two_star, h.star]
  unit := by rw [two_star, ← two_mul hij, h.unit, two_one]
  flip t := by rw [two_star, ← two_mul hij, ← two_mul hij, h.flip]

end Flow

/-- The relative phase `diag(e^{it}, e^{-it})`. -/
def turn (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (t * Complex.I), 0; 0, Complex.exp (-(t * Complex.I))]

/-- The real rotation by the angle `t`. -/
def rot (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos t : ℂ), -(Real.sin t : ℂ); (Real.sin t : ℂ), (Real.cos t : ℂ)]

/-- The swap inverts the relative phase. -/
theorem turn_flow : Flow turn !![0, 1; 1, 0] where
  add s t := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [turn, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;> ring_nf
  zero := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [turn]
  star t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [turn, ← Complex.exp_conj]
  unit := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  flip t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [turn, Matrix.mul_apply, Fin.sum_univ_two]

/-- A reflection inverts the rotation. -/
theorem rot_flow : Flow rot !![1, 0; 0, -1] where
  add s t := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot, Matrix.mul_apply, Fin.sum_univ_two, Complex.cos_add, Complex.sin_add] <;> ring
  zero := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot]
  star t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot, ← Complex.cos_conj, ← Complex.sin_conj]
  unit := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  flip t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Elimination with two-level matrices -/

section Elimination
variable {ι : Type*} [DecidableEq ι] {s s' : Finset ι} {m n : ℕ} {U W : Matrix ι ι ℂ} {i j : ι}

/-- A relative phase or a real rotation on two basis vectors in `s`. -/
def IsTwo (s : Finset ι) (A : Matrix ι ι ℂ) : Prop :=
  ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ t, A = two i j (turn t) ∨ A = two i j (rot t)

theorem IsTwo.conjTranspose {A : Matrix ι ι ℂ} (h : IsTwo s A) : IsTwo s Aᴴ := by
  obtain ⟨i, hi, j, hj, hij, t, rfl | rfl⟩ := h
  · exact ⟨i, hi, j, hj, hij, -t, .inl (by rw [two_star, turn_flow.star])⟩
  · exact ⟨i, hi, j, hj, hij, -t, .inr (by rw [two_star, rot_flow.star])⟩

variable [Fintype ι]

/-- A product of at most `n` relative phases and real rotations on basis vectors in `s`. -/
def TwoProd (s : Finset ι) (n : ℕ) (U : Matrix ι ι ℂ) : Prop :=
  ∃ l : List (Matrix ι ι ℂ), l.length ≤ n ∧ (∀ A ∈ l, IsTwo s A) ∧ U = l.prod

theorem IsTwo.unitary {A : Matrix ι ι ℂ} (h : IsTwo s A) : A ∈ unitary (Matrix ι ι ℂ) := by
  obtain ⟨i, hi, j, hj, hij, t, rfl | rfl⟩ := h
  · exact two_unitary hij (by rw [turn_flow.star, turn_flow.cancel])
  · exact two_unitary hij (by rw [rot_flow.star, rot_flow.cancel])

theorem IsTwo.fix {A : Matrix ι ι ℂ} (h : IsTwo s A) {k : ι} (hk : k ∉ s) :
    A *ᵥ Pi.single k 1 = Pi.single k 1 := by
  obtain ⟨i, hi, j, hj, hij, t, rfl | rfl⟩ := h
  all_goals exact two_fix hij (fun e => hk (e ▸ hi)) fun e => hk (e ▸ hj)

namespace TwoProd

theorem one (s : Finset ι) (n : ℕ) : TwoProd s n (1 : Matrix ι ι ℂ) :=
  ⟨[], Nat.zero_le _, by simp, by simp⟩

theorem of_isTwo {A : Matrix ι ι ℂ} (h : IsTwo s A) : TwoProd s 1 A :=
  ⟨[A], by simp, by simpa using h, by simp⟩

theorem mono (h : TwoProd s m U) (hs : s ⊆ s') (hn : m ≤ n) : TwoProd s' n U := by
  obtain ⟨l, hl, hA, hU⟩ := h
  refine ⟨l, hl.trans hn, fun A hm => ?_, hU⟩
  obtain ⟨i, hi, j, hj, h⟩ := hA A hm
  exact ⟨i, hs hi, j, hs hj, h⟩

theorem mul (h : TwoProd s m U) (h' : TwoProd s n W) : TwoProd s (m + n) (U * W) := by
  obtain ⟨l, hl, hA, rfl⟩ := h
  obtain ⟨l', hl', hA', rfl⟩ := h'
  exact ⟨l ++ l', by rw [List.length_append]; omega,
    fun A hm => (List.mem_append.mp hm).elim (hA A) (hA' A), by simp⟩

theorem conjTranspose (h : TwoProd s n U) : TwoProd s n Uᴴ := by
  obtain ⟨l, hl, hA, rfl⟩ := h
  refine ⟨(l.map Matrix.conjTranspose).reverse, by simpa using hl, fun A' hm' => ?_,
    conjTranspose_list_prod _⟩
  obtain ⟨A, hm, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm')
  exact (hA A hm).conjTranspose

theorem unitary (h : TwoProd s n U) : U ∈ unitary (Matrix ι ι ℂ) := by
  obtain ⟨l, -, hA, rfl⟩ := h
  exact list_prod_mem fun A hm => (hA A hm).unitary

theorem fix (h : TwoProd s n U) {k : ι} (hk : k ∉ s) : U *ᵥ Pi.single k 1 = Pi.single k 1 := by
  obtain ⟨l, -, hA, rfl⟩ := h
  induction l with
  | nil => rw [List.prod_nil, one_mulVec]
  | cons A l ih =>
    rw [List.prod_cons, ← mulVec_mulVec, ih fun B hB => hA B (by simp [hB]),
      (hA A (by simp)).fix hk]

end TwoProd

/-- Two phases and a rotation map `(x, y)` to `(r, 0)` with `r ≥ 0`. -/
theorem exists_pair (x y : ℂ) : ∃ φ θ ψ r : ℝ, 0 ≤ r ∧
    turn φ *ᵥ (rot θ *ᵥ (turn ψ *ᵥ ![x, y])) = ![(r : ℂ), 0] := by
  let w : ℂ := ⟨‖x‖, ‖y‖⟩
  let σ : ℝ := (x.arg + y.arg) / 2
  have hx : Complex.exp ((((y.arg - x.arg) / 2 : ℝ) : ℂ) * Complex.I) * x =
      Complex.exp (σ * Complex.I) * ‖x‖ := by
    have e : ((((y.arg - x.arg) / 2 : ℝ) : ℂ) * Complex.I) + x.arg * Complex.I =
        σ * Complex.I := by simp only [σ]; push_cast; ring
    rw [← e, Complex.exp_add, mul_assoc, mul_comm (Complex.exp (x.arg * Complex.I)),
      Complex.norm_mul_exp_arg_mul_I]
  have hy : Complex.exp (-((((y.arg - x.arg) / 2 : ℝ) : ℂ) * Complex.I)) * y =
      Complex.exp (σ * Complex.I) * ‖y‖ := by
    have e : -((((y.arg - x.arg) / 2 : ℝ) : ℂ) * Complex.I) + y.arg * Complex.I =
        σ * Complex.I := by simp only [σ]; push_cast; ring
    rw [← e, Complex.exp_add, mul_assoc, mul_comm (Complex.exp (y.arg * Complex.I)),
      Complex.norm_mul_exp_arg_mul_I]
  have hc : ((‖w‖ : ℝ) : ℂ) * (Real.cos w.arg : ℂ) = ‖x‖ := by
    rw [← Complex.ofReal_mul, Complex.norm_mul_cos_arg]
  have hs : ((‖w‖ : ℝ) : ℂ) * (Real.sin w.arg : ℂ) = ‖y‖ := by
    rw [← Complex.ofReal_mul, Complex.norm_mul_sin_arg]
  have hσ : Complex.exp (-(σ * Complex.I)) * Complex.exp (σ * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  refine ⟨-σ, -w.arg, (y.arg - x.arg) / 2, ‖w‖, norm_nonneg w, ?_⟩
  have h₁ : turn ((y.arg - x.arg) / 2) *ᵥ ![x, y] =
      ![Complex.exp (σ * Complex.I) * ‖x‖, Complex.exp (σ * Complex.I) * ‖y‖] := by
    rw [← hx, ← hy]
    funext a
    fin_cases a <;> simp [turn, mulVec, dotProduct, Fin.sum_univ_two]
  have h₂ : rot (-w.arg) *ᵥ ![Complex.exp (σ * Complex.I) * ‖x‖,
      Complex.exp (σ * Complex.I) * ‖y‖] = ![Complex.exp (σ * Complex.I) * ‖w‖, 0] := by
    rw [← hc, ← hs]
    funext a
    fin_cases a
    · simp only [rot, Real.cos_neg, Real.sin_neg, mulVec, dotProduct, Fin.sum_univ_two]
      simp
      linear_combination (Complex.exp (σ * Complex.I) * ‖w‖) * Complex.cos_sq_add_sin_sq w.arg
    · simp only [rot, Real.cos_neg, Real.sin_neg, mulVec, dotProduct, Fin.sum_univ_two]
      simp
      ring
  rw [h₁, h₂]
  funext a
  fin_cases a
  · simp only [turn, mulVec, dotProduct, Fin.sum_univ_two]
    simp
    linear_combination (‖w‖ : ℂ) * hσ
  · simp [turn, mulVec, dotProduct, Fin.sum_univ_two]

/-- Clear the coordinate `j` of a vector and make the coordinate `i` nonnegative. -/
theorem exists_step (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (v : ι → ℂ) :
    ∃ (T : Matrix ι ι ℂ) (r : ℝ), TwoProd s 3 T ∧ 0 ≤ r ∧ (T *ᵥ v) i = r ∧ (T *ᵥ v) j = 0 ∧
      ∀ k, k ≠ i → k ≠ j → (T *ᵥ v) k = v k := by
  obtain ⟨φ, θ, ψ, r, hr, h⟩ := exists_pair (v i) (v j)
  have e (g : Matrix (Fin 2) (Fin 2) ℂ) (w : ι → ℂ) (x : Fin 2 → ℂ) (hx : g *ᵥ ![w i, w j] = x) :
      (two i j g *ᵥ w) i = x 0 ∧ (two i j g *ᵥ w) j = x 1 ∧
        ∀ k, k ≠ i → k ≠ j → (two i j g *ᵥ w) k = w k := by
    subst hx
    refine ⟨?_, ?_, fun k h₁ h₂ => ?_⟩
    · rw [two_mulVec hij, if_pos rfl]
      simp [mulVec, dotProduct, Fin.sum_univ_two]
    · rw [two_mulVec hij, if_neg hij.symm, if_pos rfl]
      simp [mulVec, dotProduct, Fin.sum_univ_two]
    · rw [two_mulVec hij, if_neg h₁, if_neg h₂]
  let v₁ := two i j (turn ψ) *ᵥ v
  let v₂ := two i j (rot θ) *ᵥ v₁
  let v₃ := two i j (turn φ) *ᵥ v₂
  obtain ⟨a₁, b₁, c₁⟩ := e (turn ψ) v _ rfl
  have h₁ : ![v₁ i, v₁ j] = turn ψ *ᵥ ![v i, v j] := by
    funext a; fin_cases a
    · exact a₁
    · exact b₁
  obtain ⟨a₂, b₂, c₂⟩ := e (rot θ) v₁ _ rfl
  have h₂ : ![v₂ i, v₂ j] = rot θ *ᵥ ![v₁ i, v₁ j] := by
    funext a; fin_cases a
    · exact a₂
    · exact b₂
  obtain ⟨a₃, b₃, c₃⟩ := e (turn φ) v₂ ![(r : ℂ), 0] (by rw [h₂, h₁, h])
  have hv : (two i j (turn φ) * two i j (rot θ) * two i j (turn ψ)) *ᵥ v = v₃ := by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine ⟨two i j (turn φ) * two i j (rot θ) * two i j (turn ψ), r, ?_, hr, ?_, ?_, ?_⟩
  · exact ((TwoProd.of_isTwo ⟨i, hi, j, hj, hij, φ, .inl rfl⟩).mul
      (.of_isTwo ⟨i, hi, j, hj, hij, θ, .inr rfl⟩)).mul (.of_isTwo ⟨i, hi, j, hj, hij, ψ, .inl rfl⟩)
  · rw [hv]; exact a₃
  · rw [hv]; exact b₃
  · intro k h₁ h₂
    rw [hv]
    exact (c₃ k h₁ h₂).trans ((c₂ k h₁ h₂).trans (c₁ k h₁ h₂))

/-- Map a vector supported on `insert i s` to a nonnegative multiple of the basis vector `i`. -/
theorem exists_clear (hi : i ∉ s) (v : ι → ℂ) (hv : ∀ k, k ∉ insert i s → v k = 0)
    (h : s.Nonempty ∨ ∃ r : ℝ, 0 ≤ r ∧ v i = r) :
    ∃ (T : Matrix ι ι ℂ) (r : ℝ), TwoProd (insert i s) (3 * #s) T ∧ 0 ≤ r ∧
      T *ᵥ v = Pi.single i (r : ℂ) := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    obtain ⟨r, hr, hvi⟩ := h.resolve_left not_nonempty_empty
    refine ⟨1, r, .one _ _, hr, funext fun k => ?_⟩
    rw [one_mulVec]
    by_cases hk : k = i
    · subst hk; rw [Pi.single_eq_same, hvi]
    · rw [Pi.single_eq_of_ne hk, hv k (by simpa using hk)]
  | insert j s hj ih =>
    rw [mem_insert, not_or] at hi
    obtain ⟨T₁, r₁, h₁, hr₁, hvi, hvj, hvk⟩ := exists_step (s := insert i (insert j s))
      (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) hi.1 v
    obtain ⟨T₂, r, h₂, hr, hT⟩ := ih hi.2 (T₁ *ᵥ v) (fun k hk => by
      by_cases hkj : k = j
      · rw [hkj, hvj]
      · rw [mem_insert, not_or] at hk
        rw [hvk k hk.1 hkj, hv k (by simp [hk.1, hk.2, hkj])]) (.inr ⟨r₁, hr₁, hvi⟩)
    refine ⟨T₂ * T₁, r, ?_, hr, by rw [← mulVec_mulVec, hT]⟩
    exact ((h₂.mono (insert_subset_insert i (subset_insert j s)) le_rfl).mul h₁).mono
      subset_rfl (by rw [card_insert_of_notMem hj]; omega)

theorem two_diagonal (hij : i ≠ j) (a b : ℂ) :
    two i j !![a, 0; 0, b] = diagonal fun k => if k = i then a else if k = j then b else 1 := by
  refine ext_of_mulVec_single fun k => funext fun l => ?_
  rw [two_mulVec hij, mulVec_diagonal]
  by_cases h₁ : l = i
  · subst h₁; simp
  · by_cases h₂ : l = j
    · subst h₂; simp [h₁]
    · simp [h₁, h₂]

/-- The phases of a basis vector relative to many others. -/
theorem exists_star_phase (hi : i ∉ s) (t : ℝ) :
    TwoProd univ #s (diagonal fun k => if k = i then Complex.exp (t * Complex.I) ^ #s
      else if k ∈ s then Complex.exp (-(t * Complex.I)) else 1 : Matrix ι ι ℂ) := by
  induction s using Finset.induction_on with
  | empty =>
    convert TwoProd.one (ι := ι) univ _ using 1
    rw [← diagonal_one]
    congr 1
    funext k
    simp
  | insert j s hj ih =>
    rw [mem_insert, not_or] at hi
    rw [card_insert_of_notMem hj, add_comm]
    convert (TwoProd.of_isTwo (s := univ)
      ⟨i, mem_univ i, j, mem_univ j, hi.1, t, .inl rfl⟩).mul (ih hi.2) using 1
    rw [turn, two_diagonal hi.1, diagonal_mul_diagonal]
    congr 1
    funext k
    by_cases h₁ : k = i
    · subst h₁; simp [pow_add]
    · by_cases h₂ : k = j
      · subst h₂; simp [h₁, hj]
      · simp [h₁, h₂]

/-- A phase on one basis vector is a product of relative phases, up to a global phase. This
plays the role of Eq. (539). -/
theorem exists_one_phase (i : ι) {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ TwoProd univ (Fintype.card ι)
      (z • diagonal fun k => if k = i then w else 1 : Matrix ι ι ℂ) := by
  have hN : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq w hN
  have hζ₁ : ‖ζ‖ = 1 := by
    have := congrArg norm hζ
    rw [norm_pow, hw] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hN.ne').mp this
  have hexp : Complex.exp (ζ.arg * Complex.I) = ζ := by
    have := Complex.norm_mul_exp_arg_mul_I ζ
    rwa [hζ₁, Complex.ofReal_one, one_mul] at this
  have h0 : ζ ≠ 0 := fun h => by simp [h] at hζ₁
  refine ⟨ζ⁻¹, by rw [norm_inv, hζ₁, inv_one], ?_⟩
  have hc : #(univ.erase i) + 1 = Fintype.card ι := by
    rw [card_erase_of_mem (mem_univ i), card_univ]; omega
  convert (exists_star_phase (s := univ.erase i) (notMem_erase i univ) ζ.arg).mono subset_rfl
    (show _ ≤ Fintype.card ι by omega) using 1
  rw [← diagonal_smul]
  congr 1
  funext k
  rw [Complex.exp_neg, hexp, Pi.smul_apply, smul_eq_mul]
  by_cases h : k = i
  · subst h
    rw [if_pos rfl, if_pos rfl, ← hζ, ← hc, pow_succ]
    field_simp
  · simp [h]

/-- A column of a unitary that is a multiple of a basis vector is a phase. -/
theorem norm_eq_one_of_single (hU : U ∈ unitary (Matrix ι ι ℂ)) {c : ℂ}
    (h : U *ᵥ Pi.single i 1 = Pi.single i c) : ‖c‖ = 1 := by
  have h₁ (k : ι) : U k i = (Pi.single i c : ι → ℂ) k := by
    rw [← h, mulVec_single_one]; rfl
  have h₂ : (Uᴴ * U) i i = 1 := by
    rw [← star_eq_conjTranspose, (Unitary.mem_iff.mp hU).1, one_apply_eq]
  rw [mul_apply, Finset.sum_eq_single i (fun k _ hk => by
    rw [h₁ k, Pi.single_eq_of_ne hk, mul_zero]) (fun hk => absurd (mem_univ i) hk),
    conjTranspose_apply, h₁, Pi.single_eq_same, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq] at h₂
  have h₃ : ‖c‖ ^ 2 = 1 := by exact_mod_cast h₂
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).mp h₃

/-- A unitary that fixes the basis vector `k` has no entry in row `k` off the diagonal. -/
theorem row_eq_zero_of_fix (hU : U ∈ unitary (Matrix ι ι ℂ)) {k : ι}
    (h : U *ᵥ Pi.single k 1 = Pi.single k 1) (hik : k ≠ i) : U k i = 0 := by
  have h₁ (l : ι) : U l k = (Pi.single k 1 : ι → ℂ) l := by
    rw [← h, mulVec_single_one]; rfl
  have h₂ : (Uᴴ * U) k i = 0 := by
    rw [← star_eq_conjTranspose, (Unitary.mem_iff.mp hU).1, one_apply_ne hik]
  rwa [mul_apply, Finset.sum_eq_single k (fun l _ hl => by
    rw [conjTranspose_apply, h₁ l, Pi.single_eq_of_ne hl, star_zero, zero_mul])
    (fun hk => absurd (mem_univ k) hk), conjTranspose_apply, h₁, Pi.single_eq_same, star_one,
    one_mul] at h₂

/-- Elimination of the columns in `s` one after the other. -/
theorem exists_twoProd_of_fix (s : Finset ι) (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hfix : ∀ k, k ∉ s → U *ᵥ Pi.single k 1 = Pi.single k 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ TwoProd univ (#s * (3 * Fintype.card ι)) (z • U) := by
  induction s using Finset.induction_on generalizing U with
  | empty =>
    have : U = 1 := ext_of_mulVec_single fun k => by rw [hfix k (notMem_empty k), one_mulVec]
    exact ⟨1, norm_one, by rw [this, one_smul]; exact .one _ _⟩
  | insert i s hi ih =>
    let v := U *ᵥ Pi.single i 1
    have hv (k : ι) : v k = U k i := by simp only [v, mulVec_single_one]; rfl
    have hv0 (k : ι) (hk : k ∉ insert i s) : v k = 0 := by
      rw [hv]
      exact row_eq_zero_of_fix hU (hfix k hk) fun e => hk (e ▸ mem_insert_self i s)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have hvi : v = Pi.single i (v i) := funext fun k => by
        by_cases hk : k = i
        · subst hk; rw [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hk, hv0 k (by simpa using hk)]
      obtain ⟨z, hz, h⟩ := exists_one_phase i (norm_eq_one_of_single hU hvi)
      have hd : U = diagonal fun k => if k = i then v i else 1 := by
        refine ext_of_mulVec_single fun k => funext fun l => ?_
        rw [mulVec_diagonal]
        by_cases hk : k = i
        · subst hk
          rw [show U *ᵥ Pi.single k 1 = v from rfl, hvi]
          by_cases hl : l = k
          · subst hl; simp
          · simp [hl]
        · rw [hfix k (by simpa using hk)]
          by_cases hl : l = k
          · subst hl; simp [hk]
          · simp [hl]
      exact ⟨z, hz, by rw [hd]; exact h.mono subset_rfl (by simp; omega)⟩
    · obtain ⟨T, r, hT, hr, hTv⟩ := exists_clear hi v hv0 (.inl hs)
      have hTU : T * U ∈ unitary (Matrix ι ι ℂ) := mul_mem hT.unitary hU
      have hTi : (T * U) *ᵥ Pi.single i 1 = Pi.single i (r : ℂ) := by rw [← mulVec_mulVec, hTv]
      have hr1 : r = 1 := by
        have := norm_eq_one_of_single hTU hTi
        rwa [Complex.norm_real, Real.norm_of_nonneg hr] at this
      obtain ⟨z, hz, h⟩ := ih hTU fun k hk => by
        by_cases hki : k = i
        · subst hki; rw [hTi, hr1, Complex.ofReal_one]
        · have hk' : k ∉ insert i s := by simp [hk, hki]
          rw [← mulVec_mulVec, hfix k hk', hT.fix hk']
      refine ⟨z, hz, ?_⟩
      have e : z • U = Tᴴ * (z • (T * U)) := by
        rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
          (Unitary.mem_iff.mp hT.unitary).1, Matrix.one_mul]
      rw [e]
      refine ((hT.conjTranspose.mono (subset_univ _) le_rfl).mul h).mono subset_rfl ?_
      rw [card_insert_of_notMem hi, add_mul, one_mul, add_comm]
      have : #s ≤ Fintype.card ι := card_le_univ s
      omega

/-- **Two-level synthesis.** Up to a phase, every unitary matrix of size `N` is a product of at
most `3 N²` relative phases and real rotations on pairs of basis vectors. -/
theorem exists_twoProd (hU : U ∈ unitary (Matrix ι ι ℂ)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ TwoProd univ (3 * Fintype.card ι ^ 2) (z • U) := by
  obtain ⟨z, hz, h⟩ := exists_twoProd_of_fix univ hU fun k hk => absurd (mem_univ k) hk
  exact ⟨z, hz, h.mono subset_rfl (by rw [card_univ]; exact le_of_eq (by ring))⟩

/-- The quarter turn exchanges two basis vectors up to a sign. -/
theorem two_rot_cols {u v w : ι} (huv : u ≠ v)
    (huw : u ≠ w) (hwv : w ≠ v) :
    two w v (rot (Real.pi / 2)) * cols u w = cols u v := by
  refine ext_of_mulVec_single fun a => funext fun k => ?_
  have hc (i j : ι) : cols i j *ᵥ Pi.single a 1 = Pi.single (![i, j] a) 1 := by
    funext k
    rw [cols_mulVec]
    fin_cases a <;> simp [Pi.single_apply]
  rw [← mulVec_mulVec, hc, hc]
  fin_cases a
  · exact congrFun (two_fix hwv huw huv) k
  · change (two w v (rot (Real.pi / 2)) *ᵥ Pi.single w 1) k = (Pi.single v 1 : ι → ℂ) k
    rw [two_mulVec hwv]
    by_cases h₁ : k = w
    · subst h₁; simp [rot, hwv, hwv.symm]
    · by_cases h₂ : k = v
      · subst h₂; simp [rot, h₁]
      · simp [h₁, h₂]

end Elimination

/-! ### Controlled one-site operators -/

section Controlled
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The operator that acts at the site `x` by the matrix `F r`, where `r` is the word of
letters at the other sites. -/
def mux (x : V) (F : Word {y // y ≠ x} q → Matrix (Fin q) (Fin q) ℂ) : Op V q :=
  (blockDiagonal F).submatrix (Equiv.funSplitAt x (Fin q)) (Equiv.funSplitAt x (Fin q))

open Classical in
theorem mux_apply (x : V) (F : Word {y // y ≠ x} q → Matrix (Fin q) (Fin q) ℂ)
    (i j : Word V q) :
    mux x F i j = if AgreeOff {x} i j then F (fun y => i y) (i x) (j x) else 0 := by
  have h : ((fun y : {y // y ≠ x} => i y) = fun y : {y // y ≠ x} => j y) ↔ AgreeOff {x} i j :=
    ⟨fun e y hy => congrFun e ⟨y, fun h => hy (mem_singleton.mpr h)⟩,
      fun e => funext fun y => e y fun h => y.2 (mem_singleton.mp h)⟩
  rw [mux, submatrix_apply, blockDiagonal_apply]
  exact if_congr h rfl rfl

theorem mux_one (x : V) : mux x (fun _ => 1) = (1 : Op V q) := by
  rw [mux, show (fun _ => 1 : Word {y // y ≠ x} q → Matrix (Fin q) (Fin q) ℂ) = 1 from rfl,
    blockDiagonal_one, submatrix_one_equiv]

theorem mux_mul (x : V) (F G : Word {y // y ≠ x} q → Matrix (Fin q) (Fin q) ℂ) :
    mux x F * mux x G = mux x fun r => F r * G r := by
  rw [mux, mux, mux, submatrix_mul_equiv, ← blockDiagonal_mul]

theorem mux_star (x : V) (F : Word {y // y ≠ x} q → Matrix (Fin q) (Fin q) ℂ) :
    (mux x F)ᴴ = mux x fun r => (F r)ᴴ := by
  rw [mux, mux, conjTranspose_submatrix, blockDiagonal_conjTranspose]

/-- The matrix `M` at the site `x` if the letters on `S` are those of the word `c`, and the
identity otherwise. -/
def ctl (x : V) (S : Finset V) (c : Word V q) (M : Matrix (Fin q) (Fin q) ℂ) : Op V q :=
  mux x fun r => if ∀ y : {y // y ≠ x}, (y : V) ∈ S → r y = c y then M else 1

variable {x : V} {S : Finset V} {c : Word V q} {M : Matrix (Fin q) (Fin q) ℂ}

theorem ctl_star : (ctl x S c M)ᴴ = ctl x S c Mᴴ := by
  rw [ctl, ctl, mux_star]
  congr 1
  funext r
  split_ifs
  · rfl
  · exact conjTranspose_one

theorem ctl_unitary (hM : M * Mᴴ = 1) : ctl x S c M ∈ unitary (Op V q) := by
  have h (M' : Matrix (Fin q) (Fin q) ℂ) (h' : M' * M'ᴴ = 1) :
      ctl x S c M' * (ctl x S c M')ᴴ = 1 := by
    rw [ctl_star, ctl, ctl, mux_mul, ← mux_one x]
    congr 1
    funext r
    split_ifs
    · exact h'
    · exact Matrix.one_mul 1
  have := h M hM
  rw [Unitary.mem_iff, star_eq_conjTranspose]
  exact ⟨mul_eq_one_comm.mp this, this⟩

theorem ctl_supportedOn : SupportedOn (insert x S) (ctl x S c M) where
  zero i j h := by
    rw [ctl, mux_apply, if_neg]
    exact fun e => h fun y hy => e y fun h' => hy (by rw [mem_singleton.mp h']; simp)
  same i j i' j' h₁ h₂ h₃ h₄ := by
    classical
    have hx := mem_insert_self x S
    rw [ctl, mux_apply, mux_apply, h₃ x hx, h₄ x hx]
    have e₁ : AgreeOff {x} i j ↔ AgreeOff {x} i' j' := by
      constructor
      · intro e y hy
        by_cases hS : y ∈ insert x S
        · rw [← h₃ y hS, ← h₄ y hS, e y hy]
        · exact h₂ y hS
      · intro e y hy
        by_cases hS : y ∈ insert x S
        · rw [h₃ y hS, h₄ y hS, e y hy]
        · exact h₁ y hS
    have e₂ : (∀ y : {y // y ≠ x}, (y : V) ∈ S → i y = c y) ↔
        ∀ y : {y // y ≠ x}, (y : V) ∈ S → i' y = c y :=
      forall_congr' fun y => imp_congr_right fun hy => by rw [h₃ _ (mem_insert_of_mem hy)]
    exact if_congr e₁ (by rw [if_congr e₂ rfl rfl]) rfl

/-- One more control, by a commutator with a gate that has a single control. -/
theorem ctl_insert {g : ℝ → Matrix (Fin q) (Fin q) ℂ} {B : Matrix (Fin q) (Fin q) ℂ}
    (h : Flow g B) (s : V) (t : ℝ) :
    ctl x (insert s S) c (g t) =
      ctl x S c (g (t / 2)) * ctl x {s} c B * (ctl x S c (g (t / 2)))ᴴ * (ctl x {s} c B)ᴴ := by
  rw [ctl_star, ctl_star, ctl, ctl, ctl, ctl, ctl, mux_mul, mux_mul, mux_mul]
  congr 1
  funext r
  have e : (∀ y : {y // y ≠ x}, (y : V) ∈ insert s S → r y = c y) ↔
      (∀ y : {y // y ≠ x}, (y : V) ∈ S → r y = c y) ∧
        ∀ y : {y // y ≠ x}, (y : V) ∈ ({s} : Finset V) → r y = c y := by
    simp only [mem_insert, mem_singleton]
    exact ⟨fun h => ⟨fun y hy => h y (.inr hy), fun y hy => h y (.inl hy)⟩,
      fun h y hy => hy.elim (h.2 y) (h.1 y)⟩
  rw [if_congr e rfl rfl]
  by_cases h₁ : ∀ y : {y // y ≠ x}, (y : V) ∈ S → r y = c y
  · by_cases h₂ : ∀ y : {y // y ≠ x}, (y : V) ∈ ({s} : Finset V) → r y = c y
    · rw [if_pos ⟨h₁, h₂⟩, if_pos h₁, if_pos h₂, if_pos h₁, if_pos h₂, h.star, h.commutator]
    · rw [if_neg fun h => h₂ h.2, if_pos h₁, if_neg h₂, if_pos h₁, if_neg h₂, h.star,
        Matrix.mul_one, Matrix.mul_one, h.cancel]
  · by_cases h₂ : ∀ y : {y // y ≠ x}, (y : V) ∈ ({s} : Finset V) → r y = c y
    · rw [if_neg fun h => h₁ h.1, if_neg h₁, if_pos h₂, if_neg h₁, if_pos h₂, Matrix.one_mul,
        Matrix.mul_one, h.unit]
    · rw [if_neg fun h => h₁ h.1, if_neg h₁, if_neg h₂, if_neg h₁, if_neg h₂]
      simp

end Controlled

/-! ### Two-level gates on the words of a region -/

section Words
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {Λ : Finset V}

theorem two_apply {ι : Type*} [DecidableEq ι] (i j : ι) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (k l : ι) : two i j g k l = (1 : Matrix ι ι ℂ) k l +
      ∑ a, ∑ b, if k = ![i, j] a ∧ l = ![i, j] b then (g - 1) a b else 0 := by
  rw [two, add_apply, mul_apply]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_apply, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [conjTranspose_apply, cols, submatrix_apply, submatrix_apply, one_apply, one_apply]
  by_cases h₁ : k = ![i, j] a <;> by_cases h₂ : l = ![i, j] b <;> simp [h₁, h₂]

/-- A two-level gate on two words that differ at one site is a controlled gate at that site. -/
theorem lift_two {u v : Word {x // x ∈ Λ} q} {x : {x // x ∈ Λ}} (hx : ∀ y, y ≠ x → u y = v y)
    {c : Word V q} (hc : ∀ y : {x // x ∈ Λ}, c y = u y) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    CircAux.lift Λ (two u v g) = ctl (x : V) (Λ.erase x) c (two (u x) (v x) g) := by
  classical
  ext i j
  have h1 : (1 : Op V q) i j = if AgreeOff Λ i j then
      (1 : Op {x // x ∈ Λ} q) (fun y => i y) (fun y => j y) else 0 := by
    rw [← CircAux.lift_apply, CircAux.lift_one]
  have h2 : (1 : Op V q) i j = if AgreeOff {(x : V)} i j then
      (1 : Matrix (Fin q) (Fin q) ℂ) (i x) (j x) else 0 := by
    rw [← mux_one (x : V), mux_apply]
  have hL : CircAux.lift Λ (two u v g) i j = (1 : Op V q) i j + ∑ a, ∑ b,
      if AgreeOff Λ i j ∧ (fun y : {x // x ∈ Λ} => i y) = ![u, v] a ∧
        (fun y : {x // x ∈ Λ} => j y) = ![u, v] b then (g - 1) a b else 0 := by
    rw [CircAux.lift_apply, h1, two_apply]
    by_cases h : AgreeOff Λ i j <;> simp [h]
  have hR : ctl (x : V) (Λ.erase x) c (two (u x) (v x) g) i j = (1 : Op V q) i j + ∑ a, ∑ b,
      if AgreeOff {(x : V)} i j ∧ (∀ y : {y // y ≠ (x : V)}, (y : V) ∈ Λ.erase x → i y = c y) ∧
        i x = ![u x, v x] a ∧ j x = ![u x, v x] b then (g - 1) a b else 0 := by
    rw [ctl, mux_apply, h2]
    by_cases h : AgreeOff {(x : V)} i j
    · by_cases h' : ∀ y : {y // y ≠ (x : V)}, (y : V) ∈ Λ.erase x → i y = c y
      · rw [if_pos h, if_pos h', if_pos h, two_apply]
        simp only [h, eq_true h', true_and]
      · rw [if_pos h, if_neg h', if_pos h]
        simp only [h', false_and, and_false, if_false, sum_const_zero, add_zero]
    · simp only [h, false_and, if_false, sum_const_zero, add_zero]
  rw [hL, hR]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => if_congr ?_ rfl rfl
  have huv (a : Fin 2) (y : {x // x ∈ Λ}) (hy : y ≠ x) : (![u, v] a) y = u y := by
    fin_cases a
    · rfl
    · exact (hx y hy).symm
  have huvx (a : Fin 2) : (![u, v] a) x = ![u x, v x] a := by fin_cases a <;> rfl
  constructor
  · rintro ⟨h, hi, hj⟩
    have hi' (y : {x // x ∈ Λ}) : i y = (![u, v] a) y := congrFun hi y
    have hj' (y : {x // x ∈ Λ}) : j y = (![u, v] b) y := congrFun hj y
    refine ⟨fun y hy => ?_, fun y hy => ?_, ?_, ?_⟩
    · by_cases hyΛ : y ∈ Λ
      · have hne : (⟨y, hyΛ⟩ : {x // x ∈ Λ}) ≠ x := fun e =>
          hy (mem_singleton.mpr (congrArg Subtype.val e))
        have e₁ := hi' ⟨y, hyΛ⟩
        have e₂ := hj' ⟨y, hyΛ⟩
        rw [huv a _ hne] at e₁
        rw [huv b _ hne] at e₂
        exact e₁.trans e₂.symm
      · exact h y hyΛ
    · have hyΛ := mem_of_mem_erase hy
      have hne : (⟨y, hyΛ⟩ : {x // x ∈ Λ}) ≠ x := fun e => y.2 (congrArg Subtype.val e)
      have e₁ := hi' ⟨y, hyΛ⟩
      rw [huv a _ hne] at e₁
      exact e₁.trans (hc ⟨y, hyΛ⟩).symm
    · rw [hi', huvx]
    · rw [hj', huvx]
  · rintro ⟨h, hi, hix, hjx⟩
    have hi' (y : {x // x ∈ Λ}) (hy : y ≠ x) : i y = u y := by
      have hne : (y : V) ≠ x := fun e => hy (Subtype.ext e)
      rw [← hc y]
      exact hi ⟨y, hne⟩ (mem_erase.mpr ⟨hne, y.2⟩)
    refine ⟨fun y hy => h y fun e => hy (by rw [mem_singleton.mp e]; exact x.2),
      funext fun y => ?_, funext fun y => ?_⟩
    · by_cases hy : y = x
      · subst hy; rw [hix, huvx]
      · rw [hi' y hy, huv a y hy]
    · by_cases hy : y = x
      · subst hy; rw [hjx, huvx]
      · have hne : (y : V) ≠ x := fun e => hy (Subtype.ext e)
        rw [← h y fun e => hne (mem_singleton.mp e), hi' y hy, huv b y hy]

end Words

end Synth

/-! ### Connected regions -/

section Region
open CircAux Synth
variable {L q : ℕ}

/-- Any two sites of `Λ` are joined by a path of sites in `Λ` at consecutive distance one. -/
def ConnectedRegion (Λ : Finset (Site L)) : Prop :=
  ∀ x ∈ Λ, ∀ y ∈ Λ, Relation.ReflTransGen
    (fun u v => u ∈ Λ ∧ v ∈ Λ ∧ Site.dist u v = 1) x y

/-- The nearest-neighbor graph on the sites of `Λ`. -/
def nnGraph (Λ : Finset (Site L)) : SimpleGraph {x // x ∈ Λ} where
  Adj x y := Site.dist (x : Site L) y = 1
  symm x y h := (CircAux.dist_comm (y : Site L) x).trans h
  loopless := ⟨fun x h => by rw [CircAux.dist_self] at h; omega⟩

variable {Λ : Finset (Site L)}

/-- In a connected region two sites are joined by a path with fewer steps than the region has
sites. -/
theorem ConnectedRegion.exists_walk (h : ConnectedRegion Λ) (x y : {x // x ∈ Λ}) :
    ∃ p : (nnGraph Λ).Walk x y, p.length < #Λ := by
  have key (z : Site L) (hz : Relation.ReflTransGen
      (fun u v => u ∈ Λ ∧ v ∈ Λ ∧ Site.dist u v = 1) x z) :
      ∀ hm : z ∈ Λ, (nnGraph Λ).Reachable x ⟨z, hm⟩ := by
    induction hz with
    | refl => exact fun _ => .refl _
    | tail _ hbc ih =>
      exact fun hm => (ih hbc.1).trans (SimpleGraph.Adj.reachable (G := nnGraph Λ) hbc.2.2)
  obtain ⟨p⟩ := key y (h x x.2 y y.2) y.2
  exact ⟨p.toPath, by simpa using p.toPath.2.length_lt⟩

variable [NeZero L]

/-- A gate on two sites joined by a path of `n` steps in `Λ` has depth at most `2 n`. The
swaps along the path bring the two sites together and back. -/
theorem depthOn_walk {x y : {x // x ∈ Λ}} (p : (nnGraph Λ).Walk x y) (hxy : x ≠ y)
    {W : Op (Site L) q} (hW : W ∈ unitary (Op (Site L) q))
    (hs : SupportedOn {(x : Site L), (y : Site L)} W) : DepthOn Λ (2 * p.length) W := by
  induction p generalizing W with
  | nil => exact absurd rfl hxy
  | @cons x z y hxz p ih =>
    have hd : Site.dist (x : Site L) z = 1 := hxz
    rw [SimpleGraph.Walk.length_cons]
    by_cases hzy : z = y
    · subst hzy
      refine (DepthOn.gate (.inr ⟨x, z, hd, rfl⟩) ?_ hs hW).mono_depth (by omega)
      exact insert_subset x.2 (singleton_subset_iff.mpr z.2)
    · let σ := Equiv.swap (x : Site L) z
      have hσ : DepthOn Λ 1 (permOp σ : Op (Site L) q) := depthOn_swap x.2 z.2 hd
      have hσu := Unitary.mem_iff.mp (permOp_unitary (q := q) σ)
      rw [star_eq_conjTranspose] at hσu
      have hy : σ (y : Site L) = y :=
        Equiv.swap_apply_of_ne_of_ne (fun h => hxy (Subtype.ext h.symm))
          fun h => hzy (Subtype.ext h.symm)
      have hs' : SupportedOn {(z : Site L), (y : Site L)}
          (permOp σ * W * (permOp σ)ᴴ) := by
        have := permOp_conj_supportedOn hs σ
        rwa [map_insert, map_singleton, Equiv.coe_toEmbedding, Equiv.swap_apply_left, hy] at this
      have := ih hzy (mul_mem (mul_mem (permOp_unitary σ) hW)
        (Unitary.star_mem (permOp_unitary σ))) hs'
      have e : W = (permOp σ)ᴴ * (permOp σ * W * (permOp σ)ᴴ) * permOp σ := by
        simp only [Matrix.mul_assoc]
        rw [hσu.1, Matrix.mul_one, ← Matrix.mul_assoc, hσu.1, Matrix.one_mul]
      rw [e]
      exact ((hσ.conjTranspose.mul this).mul hσ).mono_depth (by omega)

/-- Any two-site gate in a connected region. -/
theorem ConnectedRegion.depthOn_pair (h : ConnectedRegion Λ) {x y : Site L} (hx : x ∈ Λ)
    (hy : y ∈ Λ) (hxy : x ≠ y) {W : Op (Site L) q} (hW : W ∈ unitary (Op (Site L) q))
    (hs : SupportedOn {x, y} W) : DepthOn Λ (2 * #Λ) W := by
  obtain ⟨p, hp⟩ := h.exists_walk ⟨x, hx⟩ ⟨y, hy⟩
  exact (depthOn_walk p (fun e => hxy (congrArg Subtype.val e)) hW hs).mono_depth
    (by omega)

/-- A one-parameter group at one site, controlled by the letters on `S`. -/
theorem ConnectedRegion.depthOn_ctl (h : ConnectedRegion Λ) {x : Site L} (hx : x ∈ Λ)
    {S : Finset (Site L)} (hS : S ⊆ Λ) (hxS : x ∉ S) {g : ℝ → Matrix (Fin q) (Fin q) ℂ}
    {B : Matrix (Fin q) (Fin q) ℂ} (hg : Flow g B) (c : Word (Site L) q) (t : ℝ) :
    DepthOn Λ (4 ^ #S * (2 * #Λ + 1)) (ctl x S c (g t)) := by
  induction S using Finset.induction_on generalizing t with
  | empty =>
    refine (DepthOn.gate (.inl ⟨x, rfl⟩) (singleton_subset_iff.mpr hx) ?_
      (ctl_unitary ?_)).mono_depth (by simp)
    · simpa using ctl_supportedOn (x := x) (S := ∅) (c := c) (M := g t)
    · rw [hg.star, hg.cancel]
  | insert s S hs ih =>
    rw [mem_insert, not_or] at hxS
    have hsΛ : s ∈ Λ := hS (mem_insert_self s S)
    have h₁ := ih ((subset_insert s S).trans hS) hxS.2 (t / 2)
    have h₂ : DepthOn Λ (2 * #Λ) (ctl x {s} c B) :=
      h.depthOn_pair hx hsΛ hxS.1 (ctl_unitary hg.unit) ctl_supportedOn
    rw [ctl_insert hg]
    refine (((h₁.mul h₂).mul h₁.conjTranspose).mul h₂.conjTranspose).mono_depth ?_
    rw [card_insert_of_notMem hs, pow_succ]
    have : 1 ≤ 4 ^ #S := Nat.one_le_pow _ _ (by norm_num)
    nlinarith

/-- Two-level gates on two words of `Λ` that differ at one site. -/
theorem ConnectedRegion.depthOn_two_one (h : ConnectedRegion Λ) {u v : Word {x // x ∈ Λ} q}
    {x : {x // x ∈ Λ}} (hx : ∀ y, y ≠ x → u y = v y) (hne : u x ≠ v x)
    {g : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {B : Matrix (Fin 2) (Fin 2) ℂ} (hg : Flow g B) (t : ℝ) :
    DepthOn Λ (4 ^ #Λ * (2 * #Λ + 1)) (CircAux.lift Λ (two u v (g t))) := by
  let c : Word (Site L) q := fun y => if hy : y ∈ Λ then u ⟨y, hy⟩ else u x
  have hc (y : {x // x ∈ Λ}) : c y = u y := by simp [c, y.2]
  rw [lift_two hx hc]
  refine (h.depthOn_ctl x.2 (erase_subset _ _) (notMem_erase _ _) (hg.two hne) c t).mono_depth ?_
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (card_erase_le))

/-- Two-level gates on any two words of `Λ`, by induction on their Hamming distance. -/
theorem ConnectedRegion.depthOn_two (h : ConnectedRegion Λ) (k : ℕ)
    {u v : Word {x // x ∈ Λ} q} (huv : u ≠ v) (hk : hammingDist u v ≤ k)
    {g : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {B : Matrix (Fin 2) (Fin 2) ℂ} (hg : Flow g B) (t : ℝ) :
    DepthOn Λ (3 ^ k * (4 ^ #Λ * (2 * #Λ + 1))) (CircAux.lift Λ (two u v (g t))) := by
  induction k generalizing u v g B t with
  | zero => exact absurd (hammingDist_eq_zero.mp (Nat.le_zero.mp hk)) huv
  | succ k ih =>
    obtain ⟨x, hx⟩ : ∃ x, u x ≠ v x := by
      by_contra! hn
      exact huv (funext hn)
    -- `w` agrees with `v` at `x` and with `u` at the other sites
    let w : Word {x // x ∈ Λ} q := Function.update u x (v x)
    have hwx : w x = v x := Function.update_self _ _ _
    have hw (y : {x // x ∈ Λ}) (hy : y ≠ x) : w y = u y := Function.update_of_ne hy _ _
    have huw : u ≠ w := fun e => hx (by rw [← hwx, ← e])
    have h₁ (t : ℝ) {g : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {B : Matrix (Fin 2) (Fin 2) ℂ}
        (hg : Flow g B) := h.depthOn_two_one (u := u) (v := w) (x := x)
          (fun y hy => (hw y hy).symm) (by rwa [hwx]) hg t
    have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
    by_cases hwv : w = v
    · rw [← hwv]
      refine (h₁ t hg).mono_depth ?_
      exact Nat.le_mul_of_pos_left _ (by positivity)
    · have hd : hammingDist w v ≤ k := by
        have hlt : hammingDist w v < hammingDist u v := by
          refine card_lt_card ⟨fun y hy => ?_, fun hs => ?_⟩
          · rw [mem_filter_univ] at hy ⊢
            by_cases hyx : y = x
            · subst hyx; exact absurd hwx hy
            · rwa [← hw y hyx]
          · have := hs ((mem_filter_univ x).mpr hx)
            rw [mem_filter_univ] at this
            exact this hwx
        omega
      have hT := ih hwv hd rot_flow (Real.pi / 2)
      have hTu : two w v (rot (Real.pi / 2)) * (two w v (rot (Real.pi / 2)))ᴴ = 1 := by
        rw [two_star, ← two_mul hwv, rot_flow.star, rot_flow.cancel, two_one]
      rw [← two_conj hTu (two_rot_cols huv huw hwv), CircAux.lift_mul, CircAux.lift_mul,
        CircAux.lift_star]
      refine ((hT.mul (h₁ t hg)).mul hT.conjTranspose).mono_depth ?_
      have := Nat.mul_le_mul_right (4 ^ #Λ * (2 * #Λ + 1)) hpos
      rw [pow_succ]
      linarith

/-- **Synthesis up to a phase.** The bound is explicit. -/
theorem ConnectedRegion.exists_phase_depthOn (h : ConnectedRegion Λ) {U : Op (Site L) q}
    (hU : U ∈ unitary (Op (Site L) q)) (hs : SupportedOn Λ U) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      DepthOn Λ (3 * (q ^ #Λ) ^ 2 * (3 ^ #Λ * (4 ^ #Λ * (2 * #Λ + 1)))) (z • U) := by
  rcases isEmpty_or_nonempty (Word (Site L) q) with he | hne
  · have : U = 1 := by ext i; exact he.elim i
    exact ⟨1, norm_one, by rw [this, one_smul]; exact .one _ _⟩
  obtain ⟨u, rfl⟩ := CircAux.exists_lift hs
  have hu : u ∈ unitary (Op {x // x ∈ Λ} q) := by
    have h₁ := Unitary.mem_iff.mp hU
    rw [star_eq_conjTranspose, ← CircAux.lift_star, ← CircAux.lift_mul, ← CircAux.lift_mul,
      ← CircAux.lift_one (Z := Λ)] at h₁
    exact Unitary.mem_iff.mpr ⟨CircAux.lift_injective hne h₁.1, CircAux.lift_injective hne h₁.2⟩
  obtain ⟨z, hz, l, hl, hA, he⟩ := exists_twoProd hu
  refine ⟨z, hz, ?_⟩
  have hprod (l : List (Op {x // x ∈ Λ} q)) :
      CircAux.lift Λ l.prod = (l.map (CircAux.lift Λ)).prod := by
    induction l with
    | nil => simp
    | cons A l ih => rw [List.prod_cons, CircAux.lift_mul, ih, List.map_cons, List.prod_cons]
  rw [← CircAux.lift_smul, he, hprod]
  refine (DepthOn.list_prod (d := 3 ^ #Λ * (4 ^ #Λ * (2 * #Λ + 1))) fun A hAm => ?_).mono_depth ?_
  · obtain ⟨A, hAl, rfl⟩ := List.mem_map.mp hAm
    obtain ⟨i, -, j, -, hij, t, rfl | rfl⟩ := hA A hAl
    · exact h.depthOn_two #Λ hij (by simpa using hammingDist_le_card_fintype (x := i) (y := j))
        turn_flow t
    · exact h.depthOn_two #Λ hij (by simpa using hammingDist_le_card_fintype (x := i) (y := j))
        rot_flow t
  · rw [List.length_map]
    refine Nat.mul_le_mul_right _ (hl.trans (le_of_eq ?_))
    simp

/-! ### The synthesis theorem -/

/-- A circuit on the empty region is the identity. -/
theorem DepthOn.eq_one_of_empty {d : ℕ} {U : Op (Site L) q} (h : DepthOn ∅ d U) : U = 1 := by
  obtain ⟨layers, -, hW, rfl⟩ := h
  refine List.prod_eq_one fun W hm => ?_
  obtain ⟨gates, -, hg, rfl⟩ := hW W hm
  have : gates = [] := List.eq_nil_iff_forall_not_mem.mpr fun g hm => by
    obtain ⟨h₁, h₂, -⟩ := hg g hm
    have h₃ := subset_empty.mp h₁
    rcases h₂ with ⟨x, hx⟩ | ⟨x, y, -, hx⟩
    · exact singleton_ne_empty x (hx.symm.trans h₃)
    · exact insert_ne_empty x {y} (hx.symm.trans h₃)
  simp [this]

theorem synthesis_bound {n q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    3 * (q ^ n) ^ 2 * (3 ^ n * (4 ^ n * (2 * n + 1))) + 1 ≤ (144 * q ^ 2) ^ n := by
  have h₁ : ∀ m : ℕ, 2 * (m + 1) + 1 ≤ 3 ^ (m + 1) := fun m => by
    induction m with
    | zero => norm_num
    | succ m ih => rw [pow_succ]; omega
  have h₂ : 2 * n + 1 ≤ 3 ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact h₁ m
  have h₃ : 4 ≤ 4 ^ n := by
    calc 4 = 4 ^ 1 := (pow_one 4).symm
      _ ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h₄ : 1 ≤ (q ^ n) ^ 2 * (3 ^ n * (4 ^ n * 3 ^ n)) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h₅ : (144 * q ^ 2) ^ n = 4 ^ n * ((q ^ n) ^ 2 * (3 ^ n * (4 ^ n * 3 ^ n))) := by
    rw [show 144 = 4 * (3 * (4 * 3)) by norm_num, mul_pow, mul_pow, mul_pow, mul_pow]
    ring
  calc 3 * (q ^ n) ^ 2 * (3 ^ n * (4 ^ n * (2 * n + 1))) + 1
      ≤ 3 * (q ^ n) ^ 2 * (3 ^ n * (4 ^ n * 3 ^ n)) +
          (q ^ n) ^ 2 * (3 ^ n * (4 ^ n * 3 ^ n)) := by gcongr
    _ = 4 * ((q ^ n) ^ 2 * (3 ^ n * (4 ^ n * 3 ^ n))) := by ring
    _ ≤ (144 * q ^ 2) ^ n := by rw [h₅]; exact Nat.mul_le_mul_right _ h₃

/-- **Exact synthesis, explicit form.** Every unitary supported on a nonempty connected region
`Λ` is a circuit inside `Λ` of depth at most `(144 q²)^|Λ|`. -/
theorem ConnectedRegion.depthOn (h : ConnectedRegion Λ) (hne : Λ.Nonempty) {U : Op (Site L) q}
    (hU : U ∈ unitary (Op (Site L) q)) (hs : SupportedOn Λ U) :
    DepthOn Λ ((144 * q ^ 2) ^ #Λ) U := by
  obtain ⟨x, hx⟩ := hne
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have : U = 1 := by ext i; exact (i x).elim0
    rw [this]; exact .one _ _
  obtain ⟨z, hz, hd⟩ := h.exists_phase_depthOn hU hs
  have hz0 : z ≠ 0 := fun e => by simp [e] at hz
  -- the phase is absorbed by a gate at one site
  have hg : DepthOn Λ 1 (z⁻¹ • (1 : Op (Site L) q)) := by
    refine .gate (.inl ⟨x, rfl⟩) (singleton_subset_iff.mpr hx) (CircAux.smul _ (CircAux.one _)) ?_
    have hzz : star z⁻¹ * z⁻¹ = 1 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        norm_inv, hz]
      norm_num
    rw [Unitary.mem_iff, star_smul, star_one, smul_mul_smul_comm, smul_mul_smul_comm, one_mul,
      mul_comm z⁻¹, hzz, one_smul]
    exact ⟨rfl, rfl⟩
  have e : U = z⁻¹ • (1 : Op (Site L) q) * (z • U) := by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hz0, one_mul, one_smul]
  rw [e]
  refine (hg.mul hd).mono_depth ?_
  rw [add_comm]
  exact synthesis_bound (card_pos.mpr ⟨x, hx⟩) hq

/-- **Exact synthesis.** For every local dimension `q` there is a constant `C` such that on
every torus each unitary supported on a nonempty connected region `Λ` is a circuit inside `Λ`
of depth at most `exp(C |Λ|)`. No phase is lost and no other site is used. -/
theorem exact_synthesis (q : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (Λ : Finset (Site L)),
    ConnectedRegion Λ → Λ.Nonempty → ∀ U ∈ unitary (Op (Site L) q), SupportedOn Λ U →
      DepthOn Λ ⌈Real.exp (C * #Λ)⌉₊ U := by
  have hpos : (0 : ℝ) < 144 * q ^ 2 + 2 := by positivity
  refine ⟨Real.log (144 * q ^ 2 + 2), Real.log_pos (by nlinarith [sq_nonneg (q : ℝ)]),
    fun L _ Λ h hne U hU hs => (h.depthOn hne hU hs).mono_depth ?_⟩
  have : (((144 * q ^ 2) ^ #Λ : ℕ) : ℝ) ≤ ⌈Real.exp (Real.log (144 * q ^ 2 + 2) * #Λ)⌉₊ := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log hpos]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  exact_mod_cast this

/-- The same statement for every connected region, the empty one included, up to a phase. -/
theorem exact_synthesis_phase (q : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (Λ : Finset (Site L)),
    ConnectedRegion Λ → ∀ U ∈ unitary (Op (Site L) q), SupportedOn Λ U →
      ∃ θ : ℂ, ‖θ‖ = 1 ∧ DepthOn Λ ⌈Real.exp (C * #Λ)⌉₊ (θ • U) := by
  obtain ⟨C, hC, hsyn⟩ := exact_synthesis q
  refine ⟨C, hC, fun L _ Λ h U hU hs => ?_⟩
  rcases Λ.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨z, hz, hd⟩ := h.exists_phase_depthOn hU hs
    exact ⟨z, hz, by rw [hd.eq_one_of_empty]; exact .one _ _⟩
  · exact ⟨1, norm_one, by rw [one_smul]; exact hsyn L Λ h hne U hU hs⟩

/-! ### Boxes are connected -/

omit [NeZero L] in
/-- A box that fits in the torus is connected. -/
theorem box_connected {a b : ZMod L} {n₁ n₂ : ℕ} (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L) :
    ConnectedRegion (box a b n₁ n₂) := by
  let r : Site L → Site L → Prop := fun u v =>
    u ∈ box a b n₁ n₂ ∧ v ∈ box a b n₁ n₂ ∧ Site.dist u v = 1
  have hsymm : Symmetric r := fun u v ⟨hu, hv, h⟩ => ⟨hv, hu, by rw [dist_comm]; exact h⟩
  let pt (i j : ℕ) : Site L := (a + (i : ZMod L), b + (j : ZMod L))
  have hrow (i : ℕ) (hi : i < n₁) (j : ℕ) (hj : j < n₂) :
      Relation.ReflTransGen r (pt i 0) (pt i j) := by
    induction j with
    | zero => exact .refl
    | succ j ih =>
      refine (ih (by omega)).tail ⟨mem_box.mpr ⟨i, hi, j, by omega, rfl⟩,
        mem_box.mpr ⟨i, hi, j + 1, hj, rfl⟩, ?_⟩
      simp only [pt]
      rw [Site.dist, sub_self, cyc_zero, zero_add]
      exact cyc_step b (by omega) (by omega) (by omega) (by omega) (by omega)
  have hcol (h0 : 0 < n₂) (i : ℕ) (hi : i < n₁) :
      Relation.ReflTransGen r (pt 0 0) (pt i 0) := by
    induction i with
    | zero => exact .refl
    | succ i ih =>
      refine (ih (by omega)).tail ⟨mem_box.mpr ⟨i, by omega, 0, h0, rfl⟩,
        mem_box.mpr ⟨i + 1, hi, 0, h0, rfl⟩, ?_⟩
      simp only [pt]
      rw [Site.dist, sub_self, cyc_zero, add_zero]
      exact cyc_step a (by omega) (by omega) (by omega) (by omega) (by omega)
  intro x hx y hy
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_box.mp hx
  obtain ⟨i', hi', j', hj', rfl⟩ := mem_box.mp hy
  have h0 : 0 < n₂ := by omega
  exact (Relation.ReflTransGen.symmetric hsymm ((hcol h0 i hi).trans (hrow i hi j hj))).trans
    ((hcol h0 i' hi').trans (hrow i' hi' j' hj'))

/-- Every unitary supported in a box is a circuit inside the box. -/
theorem depthOn_of_supportedOn_box {a b : ZMod L} {n₁ n₂ : ℕ} (h₁ : n₁ ≤ L) (h₂ : n₂ ≤ L)
    (h₁' : 0 < n₁) (h₂' : 0 < n₂) {U : Op (Site L) q} (hU : U ∈ unitary (Op (Site L) q))
    (hs : SupportedOn (box a b n₁ n₂) U) :
    DepthOn (box a b n₁ n₂) ((144 * q ^ 2) ^ (n₁ * n₂)) U := by
  have := (box_connected h₁ h₂).depthOn ⟨_, mem_box.mpr ⟨0, h₁', 0, h₂', rfl⟩⟩ hU hs
  rwa [card_box h₁ h₂] at this

end Region

end GibbsDepth
