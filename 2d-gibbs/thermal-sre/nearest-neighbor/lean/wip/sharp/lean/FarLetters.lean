import GibbsDepth.StepWords

/-!
# Near and far letters: norms of the dense factors and weights of the far letters

A bin of a restoration step is `Y U(τ)` with the truncated main propagator `U(τ)` and the propagator `Y` of the letters
(`StepWords.lean`). The letters are split into NEAR letters, whose support stays in the zone of the block of the step,
and FAR letters. The near words join the dense factor `U' = (1 + N) U(τ)`; only far letters are conjugated by dense
factors, and their rarity pays for the norms of these factors.

* `norm_truncProp_le_exp`, `norm_truncInv_mul_tsum_le_exp`: the norms of `U(τ)` and of its inverse from a bound for the norm of
  the polynomial generator. For a step this bound is `flowConst ‖P‖` plus the weight of the other legs
  (`TermLabels.Terms.norm_genSum_Dmain_le`), since a step generator is a kernel integral of unitary conjugates of `P`.
* `NearFar.nearSum_mul_nearInvSum`, `NearFar.near_weight_le`: the inverse of the propagator `1 + N` of the near letters as
  a convergent sum of near words, with weights.
* `NearFar.far_weight_le`: the words with a far letter, where every far letter carries a dressing `exp (Λ rad x)`.
* `events_of_far`: a far leg has many residual events. `TermLabels.Terms.far_legs_le`, `far_letters_le`: the weight of the
  far legs and letters with their dressing.
* `norm_list_prod_le_exp`: products of factors, and `TermLabels.Terms.norm_nearSum_mul_truncProp_le`,
  `norm_truncInv_mul_nearInvSum_le` for the dense factor `U'` of a bin and its inverse.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

/-! ### The truncated propagator -/

section Trunc
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem norm_list_prod_le_exp {ι : Type*} {f : ι → Matrix n n ℂ} {m : ι → ℝ} {l : List ι}
    (h : ∀ x ∈ l, ‖f x‖ ≤ Real.exp (m x)) : ‖(l.map f).prod‖ ≤ Real.exp (l.map m).sum := by
  sorry

/-- The error of the truncation of the main propagator at the degree `N`: `e^{m |τ|} ∑ |τ| ^ i ‖R_i‖`. -/
def truncErr (D : ℕ → Matrix n n ℂ) (N M : ℕ) (m τ : ℝ) : ℝ :=
  Real.exp (m * |τ|) * ∑ i ∈ range (N + M + 1), |τ| ^ i * ‖remPart D N i‖

/-- **The norm of the truncated main propagator.** If the polynomial generator has norm at most `m`, then
`‖U(τ)‖ ≤ exp (|τ| (m + truncErr))`: the norms of the coefficients of the generator do not enter. -/
theorem norm_truncProp_le_exp {D : ℕ → Matrix n n ℂ} {N M : ℕ} (hD : ∀ i, M < i → D i = 0) {m τ : ℝ}
    (hm : ∀ s, |s| ≤ |τ| → ‖genSum D M s‖ ≤ m) :
    ‖truncProp D N τ‖ ≤ Real.exp (|τ| * (m + truncErr D N M m τ)) := by
  sorry

/-- **The norm of the inverse** `U(τ)⁻¹ = Ũ(τ) ∑_k Q(τ) ^ k`. -/
theorem norm_truncInv_mul_tsum_le_exp {D : ℕ → Matrix n n ℂ} {N M : ℕ} (hD : ∀ i, M < i → D i = 0) {m τ : ℝ}
    (hm : ∀ s, |s| ≤ |τ| → ‖genSum D M s‖ ≤ m)
    (hτ : ∑ i ∈ range (2 * N + 1), |τ| ^ i * ‖defectPart D N i‖ ≤ 1 / 2)
    (hr : |τ| * truncErr D N M m τ ≤ 1 / 2) :
    ‖truncInv D N τ * ∑' k : ℕ, defectSum D N τ ^ k‖ ≤ Real.exp (|τ| * (m + 2 * truncErr D N M m τ)) := by
  sorry

end Trunc

/-! ### Words of near letters and words with a far letter -/

namespace NearFar

section Defs
variable {α : Type*} (deg : α → ℕ) (far : α → Prop) [DecidablePred far]

/-- The coefficient of a word of near letters. -/
def nearCoef (τ : ℝ) (w : List α) : ℝ := if ∀ x ∈ w, ¬ far x then IntervalDyson.coef deg τ w else 0

/-- The coefficient of a word of the inverse series of the near letters. -/
def nearInvCoef (τ : ℝ) (w : List α) : ℝ :=
  if ∀ x ∈ w, ¬ far x then (-1) ^ w.length * IntervalDyson.coef deg τ w else 0

/-- The coefficient of a word with a far letter. -/
def farCoef (τ : ℝ) (w : List α) : ℝ := if ∃ x ∈ w, far x then IntervalDyson.coef deg τ w else 0

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The propagator `1 + N` of the near letters. -/
def nearSum (O : α → Matrix n n ℂ) (τ : ℝ) : Matrix n n ℂ := ∑' w : List α, nearCoef deg far τ w • (w.map O).prod

/-- Its inverse `(1 + N)⁻¹`. -/
def nearInvSum (O : α → Matrix n n ℂ) (τ : ℝ) : Matrix n n ℂ :=
  ∑' w : List α, nearInvCoef deg far τ w • (w.map O).reverse.prod

end Defs

section Words
variable {α : Type*} [Countable α] {deg : α → ℕ} {far : α → Prop} [DecidablePred far]

/-- **The weights of the near words**, for both series. -/
theorem near_weight_le {ℓ : α → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x) {τ : ℝ} (h : Summable fun x => ℓ x * |τ| ^ deg x) :
    (Summable fun w : List α => |nearCoef deg far τ w| * (w.map ℓ).prod) ∧
    (∀ w : List α, |nearInvCoef deg far τ w| = |nearCoef deg far τ w|) ∧
    ∑' w : List α, |nearCoef deg far τ w| * (w.map ℓ).prod ≤
      Real.exp (|τ| * ∑' x, if far x then 0 else ℓ x * |τ| ^ deg x) := by
  sorry

/-- **The words with a far letter**, with a dressing `exp (Λ rad x)` for every far letter. In particular the dressing
`exp (Λ R)` of the largest radius `R` of a far letter of the word is included. -/
theorem far_weight_le {ℓ : α → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x) (rad : α → ℕ) {Λ τ : ℝ} (hΛ : 0 ≤ Λ)
    (h : Summable fun x => ℓ x * |τ| ^ deg x)
    (hf : Summable fun x => if far x then ℓ x * |τ| ^ deg x * Real.exp (Λ * rad x) else 0) :
    (Summable fun w : List α => |farCoef deg far τ w| * (w.map ℓ).prod *
      Real.exp (Λ * ((w.map fun x => if far x then rad x else 0).sum : ℕ))) ∧
    ∑' w : List α, |farCoef deg far τ w| * (w.map ℓ).prod *
        Real.exp (Λ * ((w.map fun x => if far x then rad x else 0).sum : ℕ)) ≤
      |τ| * (∑' x, if far x then ℓ x * |τ| ^ deg x * Real.exp (Λ * rad x) else 0) *
        Real.exp (|τ| * ((∑' x, if far x then 0 else ℓ x * |τ| ^ deg x) +
          ∑' x, if far x then ℓ x * |τ| ^ deg x * Real.exp (Λ * rad x) else 0)) := by
  sorry

variable {n : Type*} [Fintype n] [DecidableEq n] {O : α → Matrix n n ℂ}

/-- **The inverse of the near propagator** is the sum of the near words with signs and in reversed order. -/
theorem nearSum_mul_nearInvSum {τ : ℝ} (h : Summable fun x => ‖O x‖ * |τ| ^ deg x) :
    nearSum deg far O τ * nearInvSum deg far O τ = 1 ∧ nearInvSum deg far O τ * nearSum deg far O τ = 1 := by
  sorry

theorem norm_nearSum_le {τ : ℝ} (h : Summable fun x => ‖O x‖ * |τ| ^ deg x) :
    ‖nearSum deg far O τ‖ ≤ Real.exp (|τ| * ∑' x, if far x then 0 else ‖O x‖ * |τ| ^ deg x) ∧
    ‖nearInvSum deg far O τ‖ ≤ Real.exp (|τ| * ∑' x, if far x then 0 else ‖O x‖ * |τ| ^ deg x) := by
  sorry

end Words

end NearFar

/-! ### The counts of a far leg -/

/-- **A far leg has many residual events.** Let `c₁`, `c₂` be the radii added by a full step and by a residual event. If
the radius of a leg with at most `Kmax` full steps leaves the zone, then `side ≤ 16 c₂ n` for its `n` residual events,
and the events also pay for the radius of the full steps. -/
theorem events_of_far {K₀ Kmax k n c₁ c₂ side r₀ : ℕ} (hK : K₀ ≤ Kmax) (hside : 16 * ((Kmax + 1) * c₁ + r₀) ≤ side)
    (hk : k ≤ Kmax) (hfar : side / 8 < max ((K₀ + 1) * c₁) ((k + 1) * c₁ + c₂ * n) + r₀) :
    side / (16 * c₂) ≤ n ∧ (Kmax + 1) * c₁ ≤ c₂ * n := by
  sorry

namespace TermLabels
open Leg KernelMoments

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q Λ : ℕ}

/-- The radius of the bound of a leg, for the radii `c₁` of a full step and `c₂` of a residual event. -/
def legRad (c₁ c₂ : ℕ) (p : Atom ι) : ℕ := (p.2.1 + 1) * c₁ + c₂ * legRes p.2.2

/-- The radius of a letter, with the cone of the main part. -/
def glRad (K₀ c₁ c₂ : ℕ) : GLetter ι → ℕ
  | Sum.inl x => max ((K₀ + 1) * c₁) (legRad c₁ c₂ x.2.1)
  | Sum.inr _ => (K₀ + 1) * c₁

section RestWeight
variable (G : TermLabels V ι Λ) (h : ι → Op V q) (kS : ℕ) (Z : Finset V) (P : Op V q) (ν : ℝ → ℂ) (a : ℝ)
  (c : Cuts)

open Classical in
/-- The weight of the legs outside the main part at the radius `η`. -/
def restWeight (η : ℝ) : ℝ :=
  ∑' p : Atom ι, if p ∈ mainLegs ι c.K₀ c.N₀ c.m₀ c.nw then 0 else ‖G.stepLeg h kS Z P ν a p‖ * η ^ legIns p.2.2

end RestWeight

variable {G : TermLabels V ι Λ} {h : ι → Op V q} {b : ℝ} {kS : ℕ} {Z : Finset V} {P : Op V q} {ν : ℝ → ℂ}
  {a : ℝ}

/-- **The norm of the polynomial generator of the main part**: `flowConst ‖P‖`, a constant times the norm of the slope and
independent of the Hamiltonian, plus the weight of the other legs. -/
theorem Terms.norm_genSum_Dmain_le (hh : G.Terms h b) (hb : 0 ≤ b) (kS : ℕ) (hPZ : SupportedOn Z P)
    (hP : P.IsHermitian) (hν : RapidKernel ν) (ha : 0 < a) (c : Cuts) {s τ : ℝ} (hs : |s| ≤ |τ|) :
    ‖genSum (G.Dmain h kS Z P ν a c) c.nw s‖ ≤ flowConst * ‖P‖ + G.restWeight h kS Z P ν a c |τ| := by
  sorry

/-- **The long legs with a factor that grows with their length.** The factor `exp (e^{k a} / 10)` for a leg with `k` full
steps is absorbed by the doubly exponential decay of the kernel. -/
theorem Terms.stepLeg_weight_long_le (hh : G.Terms h b) (hb : 0 ≤ b) (kS : ℕ) (hPZ : SupportedOn Z P) {N : ℕ}
    (hZ : #(G.reach (suzuki Λ kS) Z) ≤ N) (hν : RapidKernel ν) {θ η β : ℝ} (hθ : 0 ≤ θ) (hη : 0 ≤ η)
    (ha : 0 < a) (hβ : 0 ≤ β) (hm : 2 * G.eventMass h kS Z P 1 θ η a ≤ β * a) (k₀ : ℕ) :
    Summable (fun p : Atom ι => if k₀ ≤ p.2.1 then ‖G.stepLeg h kS Z P ν a p‖ * θ ^ legRes p.2.2 *
      η ^ legIns p.2.2 * Real.exp (1 / 10 * Real.exp (p.2.1 * a)) else 0) ∧
    ∑' p : Atom ι, (if k₀ ≤ p.2.1 then ‖G.stepLeg h kS Z P ν a p‖ * θ ^ legRes p.2.2 *
      η ^ legIns p.2.2 * Real.exp (1 / 10 * Real.exp (p.2.1 * a)) else 0) ≤
      tailConst * (2 * (a + 5) * ‖P‖ *
        Real.exp (2 * (suzuki Λ kS).total * N * b * a + β * a + β * Real.log (10 * β + 1)) *
          Real.exp (-(1 / 5) * Real.exp (k₀ * a))) := by
  sorry

/-- **The weight of the far legs with their dressing.** `θ` is the weight per residual event that the events can afford:
the legs with at most `Kmax` full steps gain a factor `e^{2 Λ c₂} / θ` for every one of at least `side / (16 c₂)` events,
the longer legs are suppressed by the kernel. -/
theorem Terms.far_legs_le (hh : G.Terms h b) (hb : 0 ≤ b) (kS : ℕ) (hPZ : SupportedOn Z P) {N : ℕ}
    (hZ : #(G.reach (suzuki Λ kS) Z) ≤ N) (hν : RapidKernel ν) (ha : 0 < a) {Λd θ η β : ℝ} (hΛ : 0 ≤ Λd)
    (hη : 0 ≤ η) (hβ : 0 ≤ β) (hm : 2 * G.eventMass h kS Z P 1 θ η a ≤ β * a) {K₀ Kmax c₁ c₂ side r₀ : ℕ}
    (hK : K₀ ≤ Kmax) (hside : 16 * ((Kmax + 1) * c₁ + r₀) ≤ side) (hθ : Real.exp (2 * Λd * c₂) ≤ θ)
    (hlong : ∀ k : ℕ, Kmax < k → Λd * c₁ * (k + 1) ≤ 1 / 10 * Real.exp (k * a)) :
    Summable (fun p : Atom ι => if side / 8 < max ((K₀ + 1) * c₁) (legRad c₁ c₂ p) + r₀ then
      ‖G.stepLeg h kS Z P ν a p‖ * η ^ legIns p.2.2 *
        Real.exp (Λd * (max ((K₀ + 1) * c₁) (legRad c₁ c₂ p) : ℕ)) else 0) ∧
    ∑' p : Atom ι, (if side / 8 < max ((K₀ + 1) * c₁) (legRad c₁ c₂ p) + r₀ then
      ‖G.stepLeg h kS Z P ν a p‖ * η ^ legIns p.2.2 *
        Real.exp (Λd * (max ((K₀ + 1) * c₁) (legRad c₁ c₂ p) : ℕ)) else 0) ≤
      tailConst * (2 * (a + 5) * ‖P‖ *
        Real.exp (2 * (suzuki Λ kS).total * N * b * a + β * a + β * Real.log (10 * β + 1))) *
          ((Real.exp (2 * Λd * c₂) / θ) ^ (side / (16 * c₂)) +
            Real.exp (-(1 / 5) * Real.exp ((Kmax + 1 : ℕ) * a))) := by
  sorry

end TermLabels

end GibbsDepth
