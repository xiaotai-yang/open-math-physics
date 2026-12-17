import Magnets.Stock.Names

/-! # Four distinct physical qubits realize all four ports -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

variable {G G₀ G₁ : Λ → Λ → Prop} {i j k₀ : Λ} {w m δ : ℝ}

open Remote Double Tiny
variable {S T₀ J₀' : Finset Λ} {p₀ : Site d → Two → Λ}
  {F₀ : Site d → Embed Λ Four}


def QuadPort (p : Two → Λ) (F : Embed Λ Four) :=
  ∀ i A, F (tap i A) = atSite (p i) A

lemma double_port (p : Bool → Λ) (k : Function.Injective p) :
    ∃ F : Embed Λ Two, Register { (p false).val,(p true).val } F ∧
      ∀ i A, F (finger i A) = atSite (p i) A := by
  have h := Register.single (p false) (mem_singleton_self _)
  have g := Register.single (p true) (mem_singleton_self _)
  have d : (p false).val ≠ (p true).val := fun e => Bool.false_ne_true (k (Subtype.ext e))
  have u := h.same g (by simpa using d)
  refine ⟨u.joint,by simpa using h.joint g u,?_⟩
  intro i A
  cases i
  · exact u.left _
  exact u.rgt _

lemma four_port (p : Two → Λ) (k : Function.Injective p) :
    ∃ F : Embed Λ Four, Register (names (univ.image p)) F ∧ QuadPort p F := by
  obtain ⟨e,u,h⟩ := double_port (fun b => p (false,b))
    (fun _ _ t => (Prod.mk.inj (k t)).2)
  obtain ⟨g,v,l⟩ := double_port (fun b => p (true,b))
    (fun _ _ t => (Prod.mk.inj (k t)).2)
  have y := u.same v (by simp [k.eq_iff])
  refine ⟨y.joint,(u.joint v y).grow ?_,?_⟩
  · have s (i : Two) : (p i).val ∈ names (univ.image p) := named (mem_image_of_mem p (mem_univ i))
    simp only [union_subset_iff,insert_subset_iff,singleton_subset_iff]
    exact ⟨⟨s _,s _⟩,s _,s _⟩
  rintro ⟨_|_,b⟩ A
  · exact (y.left _).trans (h b A)
  exact (y.rgt _).trans (l b A)

lemma four_inside {p : Two → Λ} (k : Function.Injective p)
    (g : ∀ i, (p i).val ∈ X) : ∃ F : Embed Λ Four, Register X F ∧ QuadPort p F := by
  obtain ⟨F,v,t⟩ := four_port p k
  refine ⟨F,v.grow (names_subset ?_),t⟩
  intro _ i
  obtain ⟨l,_,rfl⟩ := mem_image.mp i
  exact g _

end Chiral
end Magnets
