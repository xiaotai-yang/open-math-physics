import JointAreaLaws.Subadditivity
import JointAreaLaws.Schatten
import Mathlib.Analysis.Convex.Topology

/-!
# Finite separability and the geometry of the manuscript

The Hamiltonian of `JointAreaLaws.Box.Local` is the dimensionless energy βH.
Subsystem comparisons use the density matrices and are independent of the spectral frame.
-/
noncomputable section
open Matrix Finset Gibbs JointAreaLaws CkgGap Real
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ThermalSeparability

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The ordinary finite convex hull of product density matrices. -/
def Separable (X : Op (α × β)) : Prop :=
  X ∈ convexHull ℝ {Y | ∃ (σ : State α) (τ : State β), Y = (σ.prod τ).mat}

/-- A witness to the unhalved trace bound with both marginals fixed exactly. -/
def Approx (ρ : State (α × β)) (ε : ℝ) : Prop :=
  ∃ γ : State (α × β), Separable γ.mat ∧
    (left γ).mat = (left ρ).mat ∧ (right γ).mat = (right ρ).mat ∧
    trNorm (ρ.mat - γ.mat) ≤ ε

theorem product_separable (σ : State α) (τ : State β) : Separable (σ.prod τ).mat :=
  subset_convexHull ℝ _ ⟨σ, τ, rfl⟩

theorem trNorm_state (ρ : State α) : trNorm ρ.mat = 1 := by
  rw [trNorm_of_posSemidef ρ.psd, ρ.trace_mat, Complex.one_re]

theorem trace_diameter (ρ σ : State α) : trNorm (ρ.mat - σ.mat) ≤ 2 := by
  have h := sx_smul (show (0 : ℝ) ≤ 1 from zero_le_one) (-1) σ.mat
  simp only [sx_one, neg_smul, one_smul, norm_neg, norm_one, one_mul] at h
  rw [sub_eq_add_neg]
  exact (trNorm_add_le _ _).trans_eq (by rw [h, trNorm_state, trNorm_state]; norm_num)

theorem Approx.mono {ρ : State (α × β)} {ε δ : ℝ} (h : Approx ρ ε) (he : ε ≤ δ) :
    Approx ρ δ := by
  obtain ⟨γ, hs, hl, hr, hγ⟩ := h
  exact ⟨γ, hs, hl, hr, hγ.trans he⟩

theorem Approx.cap {ρ : State (α × β)} {ε : ℝ} (h : Approx ρ ε) :
    Approx ρ (min 2 ε) := by
  obtain ⟨γ, hs, hl, hr, hγ⟩ := h
  exact ⟨γ, hs, hl, hr, le_min (trace_diameter _ _) hγ⟩

theorem Approx.exact {ρ : State (α × β)} (h : Separable ρ.mat) : Approx ρ 0 := by
  refine ⟨ρ, h, rfl, rfl, le_of_eq ?_⟩
  exact (trNorm_eq_zero_iff _).mpr (sub_self _)

theorem approx_two (ρ : State (α × β)) : Approx ρ 2 := by
  refine ⟨(left ρ).prod (right ρ), product_separable _ _, ?_, ?_, trace_diameter _ _⟩
  · rw [left_mat, State.prod_mat]
    change matPtrace2 (matKron _ _) = _
    rw [matPtrace2_matKron, State.trace_mat, one_smul]
  · rw [right_mat, State.prod_mat]
    change matPtrace1 (matKron _ _) = _
    rw [matPtrace1_matKron, State.trace_mat, one_smul]

variable {D d : ℕ} (Λ : Box D d)

/-- Inner boundary sites. A site is counted once regardless of the number of edges. -/
def inner (A : Λ.Region) : Λ.Region :=
  A.filter fun x => ∃ y : Λ.Point, y ∉ A ∧ Λ.distance x y = 1

def area (A C : Λ.Region) := min (inner Λ A).card (inner Λ C).card

/-- The actual state on the ordered pair of disjoint regions. -/
def joint (ρ : State Λ.Config) {A C : Λ.Region} (dis : Disjoint A C) :
    State (Λ.Basis A × Λ.Basis C) :=
  (Λ.reduce ρ (A ∪ C)).relabel (Λ.partition rfl dis)

/-- A single-site wave function at every site. -/
abbrev Factors := (x : Λ.Point) → Fin (Λ.spin x + 1) → ℂ

def word (v : Factors Λ) (i : Λ.Config) : ℂ := ∏ x, v x (i x)

/-- Rank-one positive matrix, with no normalization built in. -/
def ket (v : α → ℂ) : Op α := vecMulVec v (star v)

omit [DecidableEq α] in
theorem ket_psd (v : α → ℂ) : (ket v).PosSemidef :=
  posSemidef_vecMulVec_self_star v

/-- Convex hull of normalized pure products, allowing the scale to be
stored outside the local factors. -/
def FullySeparable (ρ : State Λ.Config) : Prop :=
  ρ.mat ∈ convexHull ℝ {X | X.trace = 1 ∧ ∃ (v : Factors Λ) (c : ℝ),
    0 ≤ c ∧ X = (c : ℂ) • ket (word Λ v)}

end ThermalSeparability
