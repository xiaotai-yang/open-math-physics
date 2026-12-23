import GibbsDepth.RegionClassical
import GibbsDepth.ClassicalBlocks
import GibbsDepth.GateInterpreter

/-!
# Numbers of the regions, tables and phases

* `PhaseDepth d w φ`: an exact circuit that multiplies every word `x` by `φ x` and returns its blanks. Such
  circuits can be composed on the same blanks (`PhaseDepth.mul`), and they are blocks at scale one
  (`PhaseDepth.hasBlock`).
* `Computes.add`: two clean classical circuits on the same blanks, one after the other; the outputs are
  added.
* `computes_table`: a constant table on the sites is read at computed sites. The sites lie in blocks of
  side `B`; the blocks are read one site after the other, so the blanks do not grow with `B`.
* `phaseDepth_uses`: the product of the phases `u p g` over computed uses `(p, g)`, with the same costs.
* `Fast.entries_prod`: for many requests, the product of the values of the entries with the requested key.
* `Exec.Setup.hasBlock_start`: the number of the region `(0, 0)`: the validity of the key, the coefficient
  of the path and the power of `q⁻¹` of the padding.
-/

noncomputable section
open Matrix Finset

namespace GibbsDepth
open WordPhase (synthDepth)

/-! ### Exact phases -/

section Phases
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {d d₁ d₂ w : ℕ}

/-- **An exact phase circuit**: a free circuit of depth at most `d` with `w` blanks that multiplies every
word `x` by the number `φ x` and returns its blanks. -/
def PhaseDepth (d w : ℕ) (φ : Word V q → ℂ) : Prop :=
  ∃ U : Op (V ⊕ Fin w) q, FreeDepth d U ∧ U * blankIn w = blankIn w * diagonal φ

theorem PhaseDepth.mul {φ₁ φ₂ : Word V q → ℂ} (h₁ : PhaseDepth d₁ w φ₁) (h₂ : PhaseDepth d₂ w φ₂) :
    PhaseDepth (d₁ + d₂) w fun x => φ₁ x * φ₂ x := by
  obtain ⟨U₁, hU₁, e₁⟩ := h₁
  obtain ⟨U₂, hU₂, e₂⟩ := h₂
  refine ⟨U₂ * U₁, by rw [add_comm]; exact FreeDepthOn.mul hU₂ hU₁, ?_⟩
  rw [Matrix.mul_assoc, e₁, ← Matrix.mul_assoc, e₂, Matrix.mul_assoc, diagonal_mul_diagonal]
  congr 2
  funext x
  ring

theorem PhaseDepth.mono {φ : Word V q → ℂ} (h : PhaseDepth d w φ) {d' : ℕ} (hd : d ≤ d') :
    PhaseDepth d' w φ := by
  obtain ⟨U, hU, e⟩ := h
  exact ⟨U, hU.mono_depth hd, e⟩

theorem PhaseDepth.one : PhaseDepth (V := V) (q := q) 0 w fun _ => 1 :=
  ⟨1, FreeDepthOn.one _ _, by rw [Matrix.one_mul, diagonal_one, Matrix.mul_one]⟩

theorem PhaseDepth.prod {ι : Type*} (l : List ι) {D : ι → ℕ} {φ : ι → Word V q → ℂ}
    (h : ∀ i ∈ l, PhaseDepth (D i) w (φ i)) : PhaseDepth (l.map D).sum w fun x =>
        (l.map fun i => φ i x).prod := by
  induction l with
  | nil => simpa using PhaseDepth.one (V := V) (q := q) (w := w)
  | cons i l ih =>
    have h1 := (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
    simpa using h1

theorem PhaseDepth.hasBlock {φ : Word V q → ℂ} (h : PhaseDepth d w φ) : HasBlock d w 1 (diagonal φ) := by
  obtain ⟨U, hU, e⟩ := h
  refine ⟨one_pos, U, hU, ?_⟩
  rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, blankIn, addWord_star_mul_self, Matrix.one_mul,
    Complex.ofReal_one, inv_one, one_smul]

/-- Phases of the single letters. -/
theorem PhaseDepth.letters [Fact (2 ≤ q)] (u : V → Fin q → ℂ) (hu : ∀ v a, ‖u v a‖ = 1) :
    PhaseDepth (Fintype.card V * synthDepth q 1) 0 fun x => ∏ v, u v (x v) := by
  sorry

end Phases

/-! ### Clean classical circuits one after the other -/

section Add
variable {q : ℕ} [NeZero q] {α β : Type*} {a : Code q α} {b : Code q β} {d₁ d₂ w : ℕ}

/-- Two clean circuits one after the other: the outputs are added letterwise. -/
theorem Computes.add {f f₁ f₂ : α → β} (h₁ : Computes d₁ w a b f₁) (h₂ : Computes d₂ w a b f₂)
    (hf : ∀ x, b.enc (f x) = b.enc (f₁ x) + b.enc (f₂ x)) : Computes (d₁ + d₂) w a b f := by
  obtain ⟨σ₁, hσ₁, e₁⟩ := h₁
  obtain ⟨σ₂, hσ₂, e₂⟩ := h₂
  refine ⟨σ₂ * σ₁, by rw [add_comm]; exact hσ₂.mul hσ₁, fun x y => ?_⟩
  rw [Equiv.Perm.mul_apply, e₁, e₂, hf, add_assoc]

/-- **A phase of a computed value.** The value `f x` is computed, the phase `ψ` of its letters is applied,
and the value is computed back. -/
theorem Computes.phase {V : Type} [Fintype V] [DecidableEq V] {f : Word V q → β} {d d' w : ℕ}
    (h : Computes d w (Code.word q V) b f) {ψ : Word b.Idx q → ℂ} (hψ : PhaseDepth d' 0 ψ) :
    PhaseDepth (2 * d + d') (b.size + w) fun x => ψ (b.enc (f x)) := by
  sorry

end Add

/-! ### Tables on the sites and products of phases -/

section Tables
variable {q : ℕ} [NeZero q] [Fact (2 ≤ q)] {α β : Type} {a : Code q α} {Λ N W k : ℕ} [LogScale q Λ]
  [Records Λ N]

/-- **A constant table on the sites, read at computed sites.** The sites are pairs of numbers below
`q ^ W`. Every requested site lies in one of the blocks `blk i` of side `B`, i.e. its coordinates divided
by `B` are `blk i`. The sites of a block are read one after the other, so the depth has the factor `B ^ 2`,
and the blanks are those of `n + #J` records. -/
theorem computes_table {J : Type} [Fintype J] [DecidableEq J] {bc : Code q β} (T : ℕ × ℕ → β) {B n : ℕ}
    (blk : Fin n → ℕ × ℕ) (hB : 0 < B) {r : α → J → Option (ℕ × ℕ)}
    (hr : Fast Λ N k a (((numCode q W).prod (numCode q W)).option.pi J)
      fun x j => (r x j).map fun p => (numOf q W p.1, numOf q W p.2))
    (hin : ∀ x j p, r x j = some p → p.1 < q ^ W ∧ p.2 < q ^ W ∧ ∃ i, blk i = (p.1 / B, p.2 / B))
    (hbc : bc.size ≤ Λ ^ k) (hW : W ≤ Λ ^ k) (hN : n + Fintype.card J ≤ N) :
    Computes (B ^ 2 * Λ ^ (k + 300)) (N * Λ ^ (k + 300)) a (bc.option.pi J) fun x j => (r x j).map T := by
  sorry

/-- **Products of phases over computed uses.** Every use `i` is void or a site `p` with a label `g`; the
phase is the product of `u p g` over all uses. The sites lie in the blocks `blk i` of side `B`, as in
`computes_table`. -/
theorem phaseDepth_uses {V I G : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Fintype G]
    [DecidableEq G] (gc : Code q G) (u : ℕ × ℕ → G → ℂ) (hu : ∀ p g, ‖u p g‖ = 1) {B n : ℕ}
    (blk : Fin n → ℕ × ℕ) (hB : 0 < B) {use : Word V q → I → Option ((ℕ × ℕ) × G)}
    (huse : Fast Λ N k (Code.word q V) ((((numCode q W).prod (numCode q W)).prod gc).option.pi I)
      fun x i => (use x i).map fun pg => ((numOf q W pg.1.1, numOf q W pg.1.2), pg.2))
    (hin : ∀ x i p g, use x i = some (p, g) → p.1 < q ^ W ∧ p.2 < q ^ W ∧ ∃ c, blk c = (p.1 / B, p.2 / B))
    (hgc : gc.size ≤ Λ ^ k) (hW : W ≤ Λ ^ k) (hN : n * Fintype.card G + Fintype.card I ≤ N) :
    PhaseDepth (B ^ 2 * Λ ^ (k + 300)) (N * Λ ^ (k + 300))
      fun x => ∏ i, ((use x i).map fun pg => u pg.1 pg.2).getD 1 := by
  sorry

end Tables

/-! ### Products within groups, for requests -/

section Groups
variable {q : ℕ} [NeZero q] [Fact (2 ≤ q)] {α κ M : Type} {a : Code q α} {κc : Code q κ} {c : Code q M}
  {Λ N n k : ℕ} [LogScale q Λ] [Records Λ N] [Monoid M]

/-- **The product of the values of the entries with a requested key**, in the order of the array. -/
theorem Fast.entries_prod [DecidableEq κ] {J : Type} [Fintype J] [DecidableEq J] {key : α → κ} {val : α → M}
    (ha : a.size ≤ Λ ^ k) (hκ : κc.size ≤ Λ ^ k) (hc : c.size ≤ Λ ^ k) (hkey : Fast Λ 1 k a κc key)
    (hval : Fast Λ 1 k a c val) (hmul : Fast Λ 1 k (c.prod c) c fun p => p.1 * p.2)
    (hn : n + Fintype.card J ≤ N) :
    Fast Λ N (k + 300) ((a.pi (Fin n)).prod (κc.pi J)) (c.pi J)
      fun p j => ((entries key p.1 (p.2 j)).map val).prod := by
  sorry

end Groups

/-! ### The number of the region `(0, 0)` -/

namespace Exec.Setup
variable {L q a b S e T m Λ N W : ℕ} [NeZero L] [NeZero q] [Fact (2 ≤ q)] [LogScale q Λ] [Records Λ N]
  (𝒟 : Setup L q a b S e)

/-- **The number of the region `(0, 0)`**: zero if the used slots are not the first ones, and otherwise the
coefficient of the path of the used records times the power `q⁻¹ ^ padExp` of the padding. -/
theorem hasBlock_start {Q : Finset (Site L)} {loc : Word (Fin b) q → Site L} (hX : 𝒟.X.Small T S Q loc)
    (hD : shifts S * stride S ≤ 𝒟.D) (hW : 𝒟.NumBound W m) (hΛ : b + 2 * winCard S + 8 * W + 8 ≤ Λ)
    (hN : shifts S * (8 * m + 8) ≤ N) :
    HasBlock (Λ ^ 1000 * (T + 1)) (N * Λ ^ 1000 * (S + 1)) 1
      (diagonal fun κ : Word (KeyDigits m b S) q => if UsesFirst (nUsed κ) κ then
        𝒟.X.coef (List.ofFn fun i => recOf (usedSlots κ i)) *
          ((q : ℂ)⁻¹) ^ 𝒟.padExp (𝒟.tr (usedSlots κ)) (usedSlots κ) else 0) := by
  sorry

end Exec.Setup

end GibbsDepth
