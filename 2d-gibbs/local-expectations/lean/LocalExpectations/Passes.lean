import GibbsDepth.Assembly
import GibbsDepth.OrientedBase

/-!
# The two passes with uniform bounds and local data

This file fixes the form in which the measurement of Section 4.3 uses the thermal decomposition. It contains
definitions only.

`GibbsDepth.DiskPass` and `GibbsDepth.CorridorPass` are the two passes of Section 4.1: the cuts at the disks and,
for every set `exc` of junctions that are not replaced and every choice `ξ` of replacements, the cuts at the
corridors. `K i` is the matrix with `K i (K i)† = Σ_i`, and `S i` is the positive sum `S_i` of the paper. The
labels of the measurement need more than the existence of these passes:
* `PassBounds`: the matrices `K i`, their inverses and the inverses of the references `S i` are bounded by one
  number `B`, which does not depend on the volume;
* `UniformPasses`: every single term of the references is bounded below, their number is bounded, and the data at
  a corridor depend only on the replacements at its two ends.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

/-- Uniform bounds for one pass of cuts. -/
structure PassBounds {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {I : Type*} [Fintype I] {δ Λ : ℝ} {c : ℕ}
    (P : CutPass V q I δ Λ c) (B : ℝ) : Prop where
  isUnit_K : ∀ i, IsUnit (P.K i)
  norm_K : ∀ i, ‖P.K i‖ ≤ B
  norm_inv_K : ∀ i, ‖(P.K i)⁻¹‖ ≤ B
  norm_S : ∀ i, ‖P.S i‖ ≤ B
  S_ge : ∀ i, ((B⁻¹ : ℝ) : ℂ) • (1 : Op V q) ≤ P.S i

variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {n : ℕ} [NeZero n]

/-- The outside weight of one replacement of the disk `v`, one term of the reference `S v`. -/
def diskTerm {sq : Site L → Vtx n} {δ Λ : ℝ} {c : ℕ} {η : ℝ} {ρ : ℕ} (D : DiskPass q sq δ Λ c η ρ) (v : Vtx n)
    (ξ : D.Ξ v) : Op (Site L) q :=
  (D.a v ξ : ℂ) • Transport.ptrace (D.used v) ((D.M v ξ)ᴴ * D.M v ξ * (D.g v * (D.g v)ᴴ))

/-- **The two passes with uniform bounds and local data.** The number `B` bounds the matrices of all cuts, and
there are at most `N₁` replacements of a disk and exactly `N₂` products in the reference of a corridor. The
operators `P₁ j`, `P₂ j` act on the two sides of the corridor. -/
structure UniformPasses (q : ℕ) [NeZero q] {L n : ℕ} [NeZero L] [NeZero n] (sq : Site L → Vtx n)
    (δ₁ Λ₁ δ₂ Λ₂ η : ℝ) (c₁ c₂ ρ : ℕ) (B : ℝ) (N₁ N₂ : ℕ) where
  /-- The first pass. -/
  D : DiskPass q sq δ₁ Λ₁ c₁ η ρ
  /-- The second pass over every outcome of the first. -/
  C : ∀ (exc : Finset (Vtx n)) (ξ : ∀ v, D.Ξ v), CorridorPass D δ₂ Λ₂ c₂ exc ξ
  bounds₁ : PassBounds D.toCutPass B
  bounds₂ : ∀ exc ξ, PassBounds (C exc ξ).toCutPass B
  nonempty_Ξ : ∀ v, Nonempty (D.Ξ v)
  card_Ξ : ∀ v, Fintype.card (D.Ξ v) ≤ N₁
  /-- Every replacement has a weight that is bounded below as an operator. -/
  term_ge : ∀ v ξ, ((B⁻¹ : ℝ) : ℂ) • (1 : Op (Site L) q) ≤ diskTerm D v ξ
  /-- The factors on the first side of a corridor. -/
  P₁ : ∀ exc, (∀ v, D.Ξ v) → Tested exc → Fin N₂ → Op (Site L) q
  /-- The factors on the second side of a corridor. -/
  P₂ : ∀ exc, (∀ v, D.Ξ v) → Tested exc → Fin N₂ → Op (Site L) q
  P₁_ge : ∀ exc ξ e j, ((B⁻¹ : ℝ) : ℂ) • (1 : Op (Site L) q) ≤ P₁ exc ξ e j
  P₂_ge : ∀ exc ξ e j, ((B⁻¹ : ℝ) : ℂ) • (1 : Op (Site L) q) ≤ P₂ exc ξ e j
  supp_P₁ : ∀ exc ξ e j,
    SupportedOn {x ∈ (C exc ξ).zone e \ (C exc ξ).N e | sq x = side1 e.1} (P₁ exc ξ e j)
  supp_P₂ : ∀ exc ξ e j,
    SupportedOn {x ∈ (C exc ξ).zone e \ (C exc ξ).N e | sq x = side2 e.1} (P₂ exc ξ e j)
  S_eq₂ : ∀ exc ξ e, (C exc ξ).S e = ∑ j, P₁ exc ξ e j * P₂ exc ξ e j
  /-- The regions of a corridor do not depend on the outcome of the first pass. -/
  local_region : ∀ exc ξ exc' ξ' (e : Edg n) (h : e.1 ∉ exc ∧ tip e ∉ exc) (h' : e.1 ∉ exc' ∧ tip e ∉ exc'),
    (C exc ξ).zone ⟨e, h⟩ = (C exc' ξ').zone ⟨e, h'⟩ ∧ (C exc ξ).N ⟨e, h⟩ = (C exc' ξ').N ⟨e, h'⟩
  /-- The matrices of a corridor depend only on the replacements at its two ends. -/
  local_data : ∀ exc ξ exc' ξ' (e : Edg n) (h : e.1 ∉ exc ∧ tip e ∉ exc) (h' : e.1 ∉ exc' ∧ tip e ∉ exc'),
    ξ e.1 = ξ' e.1 → ξ (tip e) = ξ' (tip e) →
      (C exc ξ).K ⟨e, h⟩ = (C exc' ξ').K ⟨e, h'⟩ ∧
        P₁ exc ξ ⟨e, h⟩ = P₁ exc' ξ' ⟨e, h'⟩ ∧ P₂ exc ξ ⟨e, h⟩ = P₂ exc' ξ' ⟨e, h'⟩
  diam_region₁ : ∀ v, DiamLE (D.zone v ∪ D.N v) ρ
  diam_region₂ : ∀ exc ξ e, DiamLE ((C exc ξ).zone e ∪ (C exc ξ).N e) ρ

/-- **The passes exist at a fixed temperature, uniformly in the volume.** The powers `h₁`, `h₂` are fixed first.
For every power `a` there are a cell size `s`, a pitch `m`, a bound `B` and a size `L₀` such that for all tori of
side at least `L₀` and all interactions with bound `b`, the oriented amplitude has the two passes with these
bounds. The accuracy of the first pass is below the fourth power of the number `λ` that Lemma 3 allows for `ℓ = 2`,
and that of the second pass is any power of `1 / m`. The radius `ρ` can be any number of at least `10 m`. -/
def UniformPassesAt (q R : ℕ) [NeZero q] (b : ℝ) : Prop :=
  ∃ h₁ h₂ c₁ c₂ : ℕ, ∀ a : ℕ, ∃ (s m L₀ N₁ N₂ : ℕ) (B : ℝ), 2 ≤ m ∧ (a : ℝ) * Real.log m ≤ (s : ℝ) ^ (1 / 8 : ℝ) ∧
    a * (1 + b) ≤ Real.log s ∧ 1 ≤ B ∧ ∀ (L : ℕ) [NeZero L] (H : Interaction L q R b), L₀ ≤ L →
      ∀ ρ : ℕ, 10 * m ≤ ρ → ∃ (G : Scales L R) (n : ℕ) (_ : NeZero n) (sq : Site L → Vtx n)
        (P : UniformPasses q sq (1 / 10 ^ 30) ((m : ℝ) ^ h₁) (1 / (m : ℝ) ^ a) ((m : ℝ) ^ h₂)
          (Real.exp (-(s : ℝ) ^ (1 / 8 : ℝ))) c₁ c₂ ρ B N₁ N₂),
        G.M = 10000 ∧ G.s = s ∧ 2 ≤ n ∧ P.D.A = G.tiltAmp H ∧
          ∀ x y, Site.dist x y ≤ (supDist (sq x) (sq y) + 1) * (4 * m)

end LocalExpectations
