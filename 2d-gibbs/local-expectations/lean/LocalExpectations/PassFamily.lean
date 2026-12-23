import LocalExpectations.Passes

/-!
# The passes of all Hamiltonians on one torus, with local data

The program reads the operations of the measurement from finite tables. So the matrices of the two passes at a
junction or at an edge may depend only on the terms of the Hamiltonian near this place. This file fixes the
form of this statement. It contains definitions only.

* `PassFamily`: the two passes for every interaction `H` on one torus. The regions, colors and mixed sites do
  not depend on `H`, and the color `color₂ e` of a corridor does not depend on the set `exc`. The replacements
  of a disk have the numbers `Fin N₁`, by the bijections `ι H v`. So a choice of replacements is a function
  `x : Vtx n → Fin N₁` that does not depend on `H`.
* `local₁`: the matrices of the first pass at `v` depend only on the terms contained in `near₁ v`.
* `local₂`: the matrices of the second pass at `e` depend only on the terms contained in `near₂ e` and on the
  numbers of the replacements at the two ends of `e`. In particular they do not depend on the set `exc`.
* `LocalPassesAt`: such families exist at a fixed temperature, uniformly in the volume. It implies
  `UniformPassesAt`.

The outside factors `RO` and the amplitudes `A` are not local. They are explicit functions of `H`.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

/-- **The passes of all Hamiltonians on one torus, with local data.** -/
structure PassFamily (q R : ℕ) [NeZero q] (b : ℝ) {L n : ℕ} [NeZero L] [NeZero n] (sq : Site L → Vtx n)
    (δ₁ Λ₁ δ₂ Λ₂ η : ℝ) (c₁ c₂ ρ : ℕ) (B : ℝ) (N₁ N₂ : ℕ) where
  /-- The two passes of every Hamiltonian. -/
  P : Interaction L q R b → UniformPasses q sq δ₁ Λ₁ δ₂ Λ₂ η c₁ c₂ ρ B N₁ N₂
  /-- The numbering of the replacements of a disk. -/
  ι : ∀ H v, Fin N₁ ≃ (P H).D.Ξ v
  /-- The terms in this set determine the matrices of the first pass at `v`. -/
  near₁ : Vtx n → Finset (Site L)
  /-- The terms in this set and the replacements at the two ends determine the matrices of the second pass at
  the edge. -/
  near₂ : Edg n → Finset (Site L)
  diam_near₁ : ∀ v, DiamLE (near₁ v) ρ
  diam_near₂ : ∀ e, DiamLE (near₂ e) ρ
  subset_near₁ : ∀ H v, (P H).D.zone v ∪ (P H).D.N v ⊆ near₁ v
  subset_near₂ : ∀ H exc ξ e, ((P H).C exc ξ).zone e ∪ ((P H).C exc ξ).N e ⊆ near₂ e.1
  /-- The surroundings of an edge contain the surroundings of its two ends. -/
  near₁_subset : ∀ e, near₁ e.1 ⊆ near₂ e ∧ near₁ (tip e) ⊆ near₂ e
  /-- The geometry of the first pass does not depend on the Hamiltonian. -/
  geom₁ : ∀ H H', (P H).D.N = (P H').D.N ∧ (P H).D.zone = (P H').D.zone ∧ (P H).D.cone = (P H').D.cone ∧
    (P H).D.color = (P H').D.color ∧ (P H).D.used = (P H').D.used ∧ (P H).D.x₀ = (P H').D.x₀
  /-- The geometry of the second pass does not depend on the Hamiltonian and on the replacements. -/
  geom₂ : ∀ H H' exc ξ ξ', ((P H).C exc ξ).N = ((P H').C exc ξ').N ∧
    ((P H).C exc ξ).zone = ((P H').C exc ξ').zone ∧ ((P H).C exc ξ).cone = ((P H').C exc ξ').cone ∧
      ((P H).C exc ξ).color = ((P H').C exc ξ').color
  /-- The colors of the corridors. They do not depend on the set `exc` either. -/
  color₂ : Edg n → Fin c₂
  color_eq : ∀ H exc ξ e, ((P H).C exc ξ).color e = color₂ e.1
  /-- The matrices of the first pass are local functions of the Hamiltonian. -/
  local₁ : ∀ H H' v, (∀ Z ⊆ near₁ v, H.term Z = H'.term Z) →
    (P H).D.u v = (P H').D.u v ∧ (P H).D.g v = (P H').D.g v ∧ (P H).D.T v = (P H').D.T v ∧
      (P H).D.K v = (P H').D.K v ∧ (P H).D.S v = (P H').D.S v ∧ (P H).D.Rin v = (P H').D.Rin v ∧
        ∀ j, (P H).D.a v (ι H v j) = (P H').D.a v (ι H' v j) ∧
          (P H).D.M v (ι H v j) = (P H').D.M v (ι H' v j)
  /-- The matrices of the second pass are local functions of the Hamiltonian and of the replacements. -/
  local₂ : ∀ H H' exc exc' (x x' : Vtx n → Fin N₁) (e : Edg n) (h : e.1 ∉ exc ∧ tip e ∉ exc)
    (h' : e.1 ∉ exc' ∧ tip e ∉ exc'), (∀ Z ⊆ near₂ e, H.term Z = H'.term Z) →
      x e.1 = x' e.1 → x (tip e) = x' (tip e) →
        ((P H).C exc fun v => ι H v (x v)).u ⟨e, h⟩ = ((P H').C exc' fun v => ι H' v (x' v)).u ⟨e, h'⟩ ∧
        ((P H).C exc fun v => ι H v (x v)).g ⟨e, h⟩ = ((P H').C exc' fun v => ι H' v (x' v)).g ⟨e, h'⟩ ∧
        ((P H).C exc fun v => ι H v (x v)).T ⟨e, h⟩ = ((P H').C exc' fun v => ι H' v (x' v)).T ⟨e, h'⟩ ∧
        ((P H).C exc fun v => ι H v (x v)).K ⟨e, h⟩ = ((P H').C exc' fun v => ι H' v (x' v)).K ⟨e, h'⟩ ∧
        ((P H).C exc fun v => ι H v (x v)).S ⟨e, h⟩ = ((P H').C exc' fun v => ι H' v (x' v)).S ⟨e, h'⟩ ∧
        ((P H).C exc fun v => ι H v (x v)).Rin ⟨e, h⟩ =
          ((P H').C exc' fun v => ι H' v (x' v)).Rin ⟨e, h'⟩ ∧
        (P H).P₁ exc (fun v => ι H v (x v)) ⟨e, h⟩ = (P H').P₁ exc' (fun v => ι H' v (x' v)) ⟨e, h'⟩ ∧
        (P H).P₂ exc (fun v => ι H v (x v)) ⟨e, h⟩ = (P H').P₂ exc' (fun v => ι H' v (x' v)) ⟨e, h'⟩

/-- **The passes exist at a fixed temperature, uniformly in the volume and with local data.** The numbers are
those of `UniformPassesAt`. For every large torus there is one mesh for all interactions with bound `b`. -/
def LocalPassesAt (q R : ℕ) [NeZero q] (b : ℝ) : Prop :=
  ∃ h₁ h₂ c₁ c₂ : ℕ, ∀ a : ℕ, ∃ (s m L₀ N₁ N₂ : ℕ) (B : ℝ), 2 ≤ m ∧
    (a : ℝ) * Real.log m ≤ (s : ℝ) ^ (1 / 8 : ℝ) ∧ a * (1 + b) ≤ Real.log s ∧ 1 ≤ B ∧
    ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ ρ : ℕ, 10 * m ≤ ρ →
      ∃ (G : Scales L R) (n : ℕ) (_ : NeZero n) (sq : Site L → Vtx n)
        (F : PassFamily q R b sq (1 / 10 ^ 30) ((m : ℝ) ^ h₁) (1 / (m : ℝ) ^ a) ((m : ℝ) ^ h₂)
          (Real.exp (-(s : ℝ) ^ (1 / 8 : ℝ))) c₁ c₂ ρ B N₁ N₂),
        G.M = 10000 ∧ G.s = s ∧ 1600 * 10000 ^ 2 * s ≤ m ∧ 2 ≤ n ∧
          (∀ H, (F.P H).D.A = G.tiltAmp H) ∧ ∀ x y, Site.dist x y ≤ (supDist (sq x) (sq y) + 1) * (4 * m)

/-- The passes with local data are passes with uniform bounds. -/
theorem LocalPassesAt.uniformPassesAt {q R : ℕ} [NeZero q] {b : ℝ} (h : LocalPassesAt q R b) :
    UniformPassesAt q R b := by
  obtain ⟨h₁, h₂, c₁, c₂, h⟩ := h
  refine ⟨h₁, h₂, c₁, c₂, fun a => ?_⟩
  obtain ⟨s, m, L₀, N₁, N₂, B, hm, hms, hs, hB, h⟩ := h a
  refine ⟨s, m, L₀, N₁, N₂, B, hm, hms, hs, hB, fun L _ H hL ρ hρ => ?_⟩
  obtain ⟨G, n, hn, sq, F, hM, hGs, -, hn2, hA, hsq⟩ := h L hL ρ hρ
  exact ⟨G, n, hn, sq, F.P H, hM, hGs, hn2, hA H, hsq⟩

end LocalExpectations
