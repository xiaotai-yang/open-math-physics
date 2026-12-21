import JointAreaLaws.Separate
import Gibbs.Quantum.Embedding

/-! Local observable algebras and elementary unitary gates. -/
noncomputable section
namespace JointAreaLaws.Box
open Gibbs CkgGap Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

variable {D d : ℕ} {Λ : Box D d} {A B : Λ.Region}
  {X Y : Op Λ.Config}

abbrev alg (Λ : Box D d) (A : Λ.Region) := onFactor (Λ.split A).symm

theorem supported_iff : Λ.Supported A X ↔ ∃ L, Λ.across A X = L ⊗ₖ (1 : Op (Λ.Basis Aᶜ)) := by
  refine ⟨fun h => Λ.across_left h (Subset.refl _),?_⟩
  rintro ⟨L,hl⟩
  refine ⟨L,?_⟩
  rw [lift,← hl,across]
  ext i j; simp

theorem Supported.mono (h : Λ.Supported A X) (e : A ⊆ B) : Λ.Supported B X :=
  supported_iff.mpr (Λ.across_left h e)

theorem Supported.comm (hx : Λ.Supported A X) (hy : Λ.Supported B Y) (e : Disjoint A B) :
    X*Y = Y*X := by
  obtain ⟨L,hl⟩ := supported_iff.mp hx
  obtain ⟨R,hr⟩ := Λ.across_right hy (show B ⊆ Aᶜ from fun i hi =>
    mem_compl.mpr (disjoint_right.mp e hi))
  have he : Λ.across A (X*Y) = Λ.across A (Y*X) := by
    have hm (U V : Op Λ.Config) : Λ.across A (U*V) = Λ.across A U * Λ.across A V :=
      (submatrix_mul_equiv _ _ _ _ _).symm
    rw [hm,hm,hl,hr,← mul_kronecker_mul,← mul_kronecker_mul,mul_one,mul_one,one_mul,one_mul]
  ext i j
  obtain ⟨i,rfl⟩ := (Λ.split A).surjective i
  obtain ⟨j,rfl⟩ := (Λ.split A).surjective j
  exact congrArg (fun M => M i j) he

theorem Supported.one (A : Λ.Region) : Λ.Supported A 1 :=
  ⟨1,(map_one (Λ.alg A)).symm⟩

theorem Supported.zero (A : Λ.Region) : Λ.Supported A 0 :=
  ⟨0,(map_zero (Λ.alg A)).symm⟩

theorem Supported.star (hx : Λ.Supported A X) : Λ.Supported A Xᴴ := by
  obtain ⟨L,rfl⟩ := hx
  exact ⟨Lᴴ,(embed_star (Λ.alg A) L).symm⟩

theorem Supported.mul (hx : Λ.Supported A X) (hy : Λ.Supported A Y) : Λ.Supported A (X*Y) := by
  obtain ⟨L,rfl⟩ := hx
  obtain ⟨R,rfl⟩ := hy
  exact ⟨L*R,(map_mul (Λ.alg A) L R).symm⟩

theorem Supported.add (hx : Λ.Supported A X) (hy : Λ.Supported A Y) : Λ.Supported A (X+Y) := by
  obtain ⟨L,rfl⟩ := hx
  obtain ⟨R,rfl⟩ := hy
  exact ⟨L+R,(map_add (Λ.alg A) L R).symm⟩

theorem Supported.sub (hx : Λ.Supported A X) (hy : Λ.Supported A Y) : Λ.Supported A (X-Y) := by
  obtain ⟨L,rfl⟩ := hx
  obtain ⟨R,rfl⟩ := hy
  exact ⟨L-R,(map_sub (Λ.alg A) L R).symm⟩

theorem Supported.smul (hx : Λ.Supported A X) (z : ℂ) : Λ.Supported A (z • X) := by
  obtain ⟨L,rfl⟩ := hx
  exact ⟨z • L,(map_smul (Λ.alg A) z L).symm⟩

theorem Supported.sum {α : Type} (s : Finset α) (f : α → Op Λ.Config)
    (h : ∀ i ∈ s, Λ.Supported A (f i)) : Λ.Supported A (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Supported.zero A
  | @insert a s he ih =>
    rw [sum_insert he]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Supported.exp (hx : Λ.Supported A X) : Λ.Supported A (NormedSpace.exp X) := by
  obtain ⟨L,rfl⟩ := hx
  letI := NormedAlgebra.restrictScalars ℚ ℂ (Op (Λ.Basis A))
  letI := NormedAlgebra.restrictScalars ℚ ℂ (Op Λ.Config)
  exact ⟨NormedSpace.exp L,(NormedSpace.map_exp (Λ.alg A)
    (Λ.alg A).toLinearMap.continuous_of_finiteDimensional L).symm⟩

theorem Supported.mono_singleton {i : Λ.Point} (hx : Λ.Supported {i} X) (hi : i ∈ A) :
    Λ.Supported A X := hx.mono (singleton_subset_iff.mpr hi)

theorem Supported.comm_singleton {i : Λ.Point} (hx : Λ.Supported {i} X)
    (hy : Λ.Supported A Y) (hi : i ∉ A) : X*Y = Y*X :=
  hx.comm hy (disjoint_singleton_left.mpr hi)

structure Gate (Λ : Box D d) (i : Λ.Point) (U : Op Λ.Config) : Prop where
  localOp : Λ.Supported {i} U
  unit : U ∈ unitary (Op Λ.Config)

variable {i j : Λ.Point} {U Q : Op Λ.Config}

theorem Gate.left_inv (hu : Λ.Gate i U) : Uᴴ * U = 1 := hu.unit.1
theorem Gate.right_inv (hu : Λ.Gate i U) : U * Uᴴ = 1 := hu.unit.2
theorem Gate.norm (hu : Λ.Gate i U) : ‖U‖ = 1 := opNorm_unitary hu.unit

theorem Gate.adjoint (hu : Λ.Gate i U) : Λ.Gate i Uᴴ :=
  ⟨hu.localOp.star,Unitary.star_mem hu.unit⟩

theorem Gate.rotate (hu : Λ.Gate i U) (hq : Λ.Gate j Q) : Λ.Gate i (Qᴴ * U * Q) := by
  constructor
  · by_cases e : i = j
    · subst j; exact (hq.adjoint.localOp.mul hu.localOp).mul hq.localOp
    rw [Matrix.mul_assoc,hu.localOp.comm_singleton hq.localOp (by simpa using e),
      ← Matrix.mul_assoc,hq.left_inv,one_mul]
    exact hu.localOp
  · exact mul_mem (mul_mem hq.adjoint.unit hu.unit) hq.unit

end JointAreaLaws.Box
