import GibbsDepth.Assembly
import GibbsDepth.FreeCircuits

/-!
# The branches of the measurement at a fixed label pattern

The measured copy of the Gibbs amplitude has three registers at every site (`Reg`). A label pattern fixes the
replacements of the good disks, the operators at the exceptional disks and corridors, and the components at
the good corridors (`Pattern`). `Pattern.matrix` is the matrix `Φ` of this branch, with rows on the physical
sites and columns on the registers, and `Pattern.vector` is the same as a vector. The weights of the
components are positive numbers and are left out.

This file has only the definitions. `BranchVector.lean` proves that the vector is prepared by local gates.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations

/-- The registers of the measured copy. At every site there are three: the copy itself (`0`), the copy of an
opened disk (`1`), and the rows of an opened disk (`2`). -/
abbrev Reg (L : ℕ) := Site L × Fin 3

/-- All spins of the branch vector: the physical sites and the registers. -/
abbrev Spins (L : ℕ) := Site L ⊕ Reg L

/-- The position of a spin on the torus. -/
def Spins.pos {L : ℕ} : Spins L → Site L := Sum.elim id Prod.fst

section Pattern
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {n : ℕ} [NeZero n] {sq : Site L → Vtx n} {δ₁ Λ₁ δ₂ Λ₂ η : ℝ}
  {c₁ c₂ ρ : ℕ} {D : DiskPass q sq δ₁ Λ₁ c₁ η ρ} {exc : Finset (Vtx n)} {ξ : ∀ v, D.Ξ v}

/-- The sites of the opened disks. -/
def opened (D : DiskPass q sq δ₁ Λ₁ c₁ η ρ) (exc : Finset (Vtx n)) : Finset (Site L) := excᶜ.biUnion D.used

/-- The sites of the replaced disks. -/
def replaced (D : DiskPass q sq δ₁ Λ₁ c₁ η ρ) (exc : Finset (Vtx n)) : Finset (Site L) := excᶜ.biUnion D.N

/-- The register that the second pass reads at a site. -/
def second (D : DiskPass q sq δ₁ Λ₁ c₁ η ρ) (exc : Finset (Vtx n)) : Site L ↪ Reg L where
  toFun x := (x, if x ∈ opened D exc then 1 else 0)
  inj' _ _ h := (Prod.ext_iff.mp h).1

/-- **The replacement of all good disks**, the product of the components `C_ξ` with the weights `a` left out.
The copy keeps the insides of the disks. Off the insides it is the matrix of `∏ M_ξ ∏ g`, with rows of the
used sites in register `2` and their columns in register `1`. -/
def replacement (D : DiskPass q sq δ₁ Λ₁ c₁ η ρ) (exc : Finset (Vtx n)) (ξ : ∀ v, D.Ξ v) :
    Matrix (Word (Site L) q) (Word (Reg L) q) ℂ := of fun w w' =>
  if (∀ x ∈ replaced D exc, w x = w' (x, 0)) ∧ ∀ x ∉ opened D exc, w' (x, 1) = 0 ∧ w' (x, 2) = 0 then
    (cprod excᶜ (fun v => D.M v (ξ v)) * cprod excᶜ D.g)
      (fun x => if x ∈ opened D exc then w' (x, 2) else if x ∈ replaced D exc then 0 else w x)
      (fun x => if x ∈ opened D exc then w' (x, 1) else if x ∈ replaced D exc then 0 else w' (x, 0))
  else 0

/-- **A label pattern.** At the exceptional places there are arbitrary invertible operators. At the good
places there are small changes `H`, and at the good corridors also one product `E₁ E₂` over the two sides. The
labelling `lab` of the squares separates the exceptional groups, as in `CorridorPass.source`. -/
structure Pattern (C : CorridorPass D δ₂ Λ₂ c₂ exc ξ) (ζ₁ ζ₂ : ℝ) where
  exc₂ : Finset (Tested exc)
  O : Vtx n → Op (Site L) q
  H : Vtx n → Gate (Site L) q
  O₂ : Tested exc → Op (Site L) q
  H₂ : Tested exc → Gate (Site L) q
  E₁ : Tested exc → Op (Site L) q
  E₂ : Tested exc → Op (Site L) q
  lab : Vtx n → Vtx n
  supp_O : ∀ v, SupportedOn (D.zone v) (O v)
  isUnit_O : ∀ v, IsUnit (O v)
  supp_H : ∀ v, (H v).supp = D.zone v
  size_H : ∀ v, (H v).size ≤ ζ₁
  supp_O₂ : ∀ e, SupportedOn (C.zone e) (O₂ e)
  isUnit_O₂ : ∀ e, IsUnit (O₂ e)
  supp_H₂ : ∀ e, (H₂ e).supp = C.zone e
  size_H₂ : ∀ e, (H₂ e).size ≤ ζ₂
  supp_E₁ : ∀ e, SupportedOn {x ∈ C.zone e \ C.N e | sq x = side1 e.1} (E₁ e)
  supp_E₂ : ∀ e, SupportedOn {x ∈ C.zone e \ C.N e | sq x = side2 e.1} (E₂ e)
  isUnit_E₁ : ∀ e, IsUnit (E₁ e)
  isUnit_E₂ : ∀ e, IsUnit (E₂ e)
  lab_exc : ∀ v ∈ exc, ∀ Q ∈ around v, lab Q = lab v
  lab_exc₂ : ∀ e ∈ exc₂, lab (side1 e.1) = lab (side2 e.1)
  lab_diam : ∀ x y, lab (sq x) = lab (sq y) → Site.dist x y ≤ ρ

namespace Pattern
variable {C : CorridorPass D δ₂ Λ₂ c₂ exc ξ} {ζ₁ ζ₂ : ℝ}

/-- The operations of the first pass on the copy. -/
def firstPass (P : Pattern C ζ₁ ζ₂) : Op (Site L) q :=
  cprod exc (fun v => (D.K v)⁻¹ * P.O v) * cprod excᶜ fun v => (D.K v)⁻¹ * (P.H v).op

/-- The operations of the second pass on the copy. -/
def secondPass (P : Pattern C ζ₁ ζ₂) : Op (Site L) q :=
  cprod P.exc₂ (fun e => (C.K e)⁻¹ * P.O₂ e) *
    cprod P.exc₂ᶜ fun e => (C.K e)⁻¹ * (P.H₂ e).op * (P.E₁ e * P.E₂ e)

/-- **The matrix `Φ` of a branch**: rows are words on the physical sites, columns are words on the registers.
-/
def matrix (P : Pattern C ζ₁ ζ₂) : Matrix (Word (Site L) q) (Word (Reg L) q) ℂ :=
  D.A * (P.firstPass * replacement D exc ξ) * extendOp (second D exc) P.secondPass

/-- The branch as a vector on the physical sites and the registers. -/
def vector (P : Pattern C ζ₁ ζ₂) : Word (Spins L) q → ℂ := fun i => P.matrix (i ∘ Sum.inl) (i ∘ Sum.inr)

end Pattern

end Pattern

end LocalExpectations
