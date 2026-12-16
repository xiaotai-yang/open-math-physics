import Gibbs.Register.Local

/-! # Propagation of observables under a unitary in either direction -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
namespace Register
variable {d : ℕ} {Λ I S Q T X Y : Region d} {n r s : ℕ}

variable {D : Layout d} {U V : Op (D.V Λ)}

def Travels (D : Layout d) {Λ : Region d} (U : Op (D.V Λ)) (r : ℕ) :=
  ∀ ⦃I : Region d⦄ (i : I ⊆ Λ) ⦃A : Op (D.V Λ)⦄, Local D i A →
    Local D (hood_sub : hood Λ I r ⊆ Λ) (back U A)

structure Range (D : Layout d) {Λ : Region d} (U : Op (D.V Λ)) (r : ℕ) : Prop where
  unit : U ∈ unitary _
  pull : Travels D U r
  push : Travels D Uᴴ r

lemma Travels.compose (u : Travels D U r) (v : Travels D V s) :
    Travels D (U*V) (r+s) := by
  intro I i A h
  rw [back_mul]
  exact (v _ (u i h)).up (double_hood le_rfl) _

lemma Range.compose (u : Range D U r) (v : Range D V s) :
    Range D (U*V) (r+s) := by
  refine ⟨(unitary _).mul_mem u.unit v.unit,u.pull.compose v.pull,?_⟩
  rw [conjTranspose_mul,add_comm]
  exact v.push.compose u.push

lemma Range.identity (D : Layout d) (Λ : Region d) :
    Range D (1 : Op (D.V Λ)) 0 := by
  have p : Travels D (1 : Op (D.V Λ)) 0 := by
    intro I i A h
    rw [back_one]
    exact h.up (sub_hood i) _
  exact ⟨one_mem _,p,by rwa [conjTranspose_one]⟩

lemma Travels.by_tests (D : Layout d) (U : Op (D.V Λ)) (r : ℕ)
    (g : ∀ ⦃I : Region d⦄ (i : I ⊆ Λ) (A : Op (D.V I)),
      Local D (hood_sub : hood Λ I r ⊆ Λ) (back U (D.incl i A))) : Travels D U r := by
  rintro I i _ ⟨X,rfl⟩
  exact g i X

end Register
end Gibbs
