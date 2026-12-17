import Magnets.Device.Ground
import Magnets.Decode.Step

/-! # Local vacuum products on arbitrary finite index sets -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

open Purity
variable {ι : Type} {S T₀ : Finset ι} {D₀ : ι → Region d}
  {P A₀ B₀ H₀ : ι → Op (Bits Λ)} {v₀ : ι → Gate (Bits Λ)} {i : ι}


def Apart (S : Finset ι) (f : ι → Region d) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (f x) (f y)

lemma Apart.sub (p : Apart S D₀) (h : T₀ ⊆ S) :
    Apart T₀ D₀ := fun _ i _ j => p _ (h i) _ (h j)

lemma Apart.rest {x₀ : ι} (p : Apart S D₀) (i : T₀ ⊆ S) (m : x₀ ∈ S) (b : x₀ ∉ T₀) :
    Disjoint (D₀ x₀) (T₀.biUnion D₀) := by
  rw [disjoint_biUnion_right]
  exact fun y t => p _ m y (i t) (by rintro rfl;contradiction)

theorem product_gap (q : 0 < a) (p : Apart S D₀)
    (l : ∀ i ∈ S, Supported (D₀ i) (P i))
    (k : ∀ i ∈ S, Gap (H₀ i) (P i) a) :
    ∃ X, Gap (∑ i ∈ S, H₀ i) X a ∧ Supported (S.biUnion D₀) X ∧
      ∀ i ∈ S, P i * X = X := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by rw [sum_empty];exact Gap.vacant q,Supported.one _,by simp⟩
  | @insert i S m ih =>
    have t : S ⊆ insert i S := subset_insert _ _
    have e := mem_insert_self i S
    obtain ⟨X,g,h,r⟩ := ih (p.sub t) (fun _ j => l _ (t j)) (fun _ j => k _ (t j))
    have b := local_commute (l _ e) h (p.rest t e m)
    rw [sum_insert m,biUnion_insert]
    refine ⟨P i * X,(k _ e).pair g b,(l _ e).product h,?_⟩
    intro j u
    rcases mem_insert.mp u with rfl|v
    · rw [←Matrix.mul_assoc,(k _ e).proj.sq]
    rw [b.eq,←Matrix.mul_assoc,r j v]

lemma light_ortho (c : Cells Λ Q) : Apart Q c.part := c.disjoint

lemma patch_gap (p : ∀ x ∈ Q, Gap (h x) (f x) 1)
    (l : ∀ x ∈ Q, Supported (c.part x) (f x)) (i : I ⊆ Q) :
    ∃ P, Gap (onsiteSum h I) P 1 ∧ ∀ x ∈ I, f x * P = P := by
  obtain ⟨P,k,_,m⟩ := product_gap zero_lt_one ((light_ortho c).sub i)
    (fun _ j => l _ (i j)) (fun _ j => p _ (i j))
  exact ⟨P,k,m⟩

end Chiral
end Magnets
