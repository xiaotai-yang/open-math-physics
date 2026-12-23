import GibbsDepth.ScaleCircuits

/-!
# The change of scale with circuits, from a start length to an end length

The statement of the change of scale with circuits (Proposition 15 in another form). It is NOT proved yet, see
`SharpReduction.lean`. It is used on large tori, and on small tori above and below the temperature threshold, so
the start length `x` and the end length `l` are parameters.

* `CircuitResolutionF`: `CircuitResolution` of `FastInputs.lean` with a common factor `F` in the depth of the
  circuits. `F` is the depth of the exact synthesis at the start length, `e^{O(x²)}`; it enters neither the
  diameters nor the number of blank sites.
* `CircuitScalesStatement q r₀`: from the geometric resolution at the start length `x` (Proposition 1, as in
  `PolylogDepth.exists_amplitudes`) to a resolution with circuits at the end length `l`. Two changes of scale
  `x → l₁ → l` are made inside, with `l₁ = max ((log l)², x^p₁)`. The conditions are
  - `x ^ p₂ ≤ l`: room for the intermediate length,
  - `C₂ log log l ≤ x`: the weak changes at `x` are below `l₁^(-110)` (Eq. (408) for the first step),
  - `l ^ p₂ ≤ L`: the torus contains the patches and the borrowed sites at the end length. No condition
    relates `l` to the budget `E` or to the temperature, except `log s ≥ C₀ (1 + b)` and `1 + b ≤ x`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

open LengthSteps WordPhase

section Def
variable {L q : ℕ} [NeZero L]

/-- **A resolution with circuits and a common factor `F` in the depth.** This is `CircuitResolution` of
`FastInputs.lean`, except that the unitary gates form an exact circuit of depth `F ℓ ^ p`, and in addition
every single frame gate has an exact circuit of depth `F ℓ ^ p` on its own support (used for the small tori).
-/
def CircuitResolutionF (k K ℓ p F : ℕ) (c : ℝ) (W : Gate (Site L) q → Prop) (A : Op (Site L) q) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (a : Z → ℝ) (hs ws us : Z → List (List (Gate (Site L) q)))
    (w : Z → Word (Site L) q),
    (∀ z, 0 ≤ a z) ∧
    (∀ z, CircuitBranch k (ℓ ^ p) (Real.exp (-(c * (ℓ * Real.log ℓ)))) (F * ℓ ^ p) W (hs z ++ ws z) (us z)) ∧
    (∀ z, ∀ g ∈ (us z).flatten, DepthOn g.supp (F * ℓ ^ p) g.op) ∧
    (∀ z, ∃ (ρ : ℕ) (vs ds : List (List (Gate (Site L) q))), ℓ ≤ ρ ∧ ρ ≤ ℓ ^ p ∧
      IdealBranch k K ℓ ρ c (w z) (hs z) (ws z) (us z) vs ds) ∧
    A = ∑ z, (a z : ℂ) • ket (gprod ((hs z ++ ws z).flatten ++ (us z).flatten) *ᵥ Pi.single (w z) 1)

/-- With `F = 1` this gives `CircuitResolution`. -/
theorem CircuitResolutionF.circuitResolution_one {k K ℓ p : ℕ} {c : ℝ} {W : Gate (Site L) q → Prop}
    {A : Op (Site L) q} (h : CircuitResolutionF k K ℓ p 1 c W A) : CircuitResolution k K ℓ p c W A := by
  obtain ⟨Z, _, a, hs, ws, us, w, ha, hb, -, hi, hA⟩ := h
  exact ⟨Z, inferInstance, a, hs, ws, us, w, ha, by simpa only [one_mul] using hb, hi, hA⟩

/-- A larger factor in the depth. -/
theorem CircuitResolutionF.mono_depth {k K ℓ p F F' : ℕ} {c : ℝ} {W : Gate (Site L) q → Prop}
    {A : Op (Site L) q} (h : CircuitResolutionF k K ℓ p F c W A) (hF : F * ℓ ^ p ≤ F' * ℓ ^ p) :
    CircuitResolutionF k K ℓ p F' c W A := by
  obtain ⟨Z, _, a, hs, ws, us, w, ha, hb, hg, hi, hA⟩ := h
  refine ⟨Z, inferInstance, a, hs, ws, us, w, ha, fun z => ?_, fun z g hgz => (hg z g hgz).mono_depth hF, hi,
    hA⟩
  obtain ⟨h1, h2, h3, h4, h5, ⟨ls, hl, hW, hU⟩⟩ := hb z
  exact ⟨h1, h2, h3, h4, h5, ⟨ls, hl.trans hF, hW, hU⟩⟩

end Def

/-- The depth of the exact synthesis of a gate of diameter at most `d`, with one work spin. -/
def startFactor (q d : ℕ) : ℕ := synthDepth q ((2 * d + 1) ^ 2 + 1)

/-- **The change of scale with circuits from a start length `x` to an end length `l`.** The input constants
`k₀`, `Kx`, `c₀` are those of the geometric resolution at the start length, and `C₁`, `c₁` those of
Proposition 5 (`Facts`). Then there are output constants, independent of the temperature, of `x` and of `l`,
such that the geometric resolution at `x` gives a resolution with circuits at `l`: at most `k` layers of weak
gates with exact data at the scale `e^{-c l log l}` (cost `F l^p`, work `l^p`), an exact circuit of depth `F
l^p` with `F = startFactor q (K' x)` (`K'` an output constant), all diameters at most `l^p`, and
an ideal list for the top level. -/
def CircuitScalesStatement (q r₀ : ℕ) [NeZero q] : Prop :=
  ∀ (k₀ Kx C₁ : ℕ) (c₀ c₁ : ℝ), 0 < c₀ → 0 < c₁ → 1 ≤ C₁ →
    ∃ (k K K' p p₂ X₀ : ℕ) (c C₀ C₂ : ℝ), 0 < c ∧
      ∀ {L : ℕ} [NeZero L] {J β : ℝ} (H : Interaction L q r₀ J) (hβ : 0 ≤ β) (G : Scales L r₀) (x l : ℕ),
        G.M = 10000 → C₀ * (1 + β * J) ≤ Real.log G.s → Facts C₁ c₁ G (scaled H hβ) →
        X₀ ≤ x → G.s ≤ x → 1 + β * J ≤ x → x ^ p₂ ≤ l → C₂ * Real.log (Real.log l) ≤ x → l ^ p₂ ≤ L →
        BranchSum k₀ (Kx * x) (Real.exp (-(c₀ * (x * Real.log x))))
          (ampProd G (scaled H hβ) (cut G x) * (ampProd G (scaled H hβ) (cut G x))ᴴ) →
        CircuitResolutionF k K l p (startFactor q (K' * x)) c
          (ExactData (startFactor q (K' * x)) (l ^ p) (Real.exp (-(c * (l * Real.log l)))))
          (ampProd G (scaled H hβ) (cut G l) * (ampProd G (scaled H hβ) (cut G l))ᴴ)

end GibbsDepth
