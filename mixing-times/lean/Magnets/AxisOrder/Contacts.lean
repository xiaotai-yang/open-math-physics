import Magnets.AxisOrder.Walls

/-! # Incidence bounds for two-site terms -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open scoped ComplexOrder
namespace AxisOrder
variable {E' I L : Finset (Edge d)} {K g h u₀ q : ℝ}
  {i j : Λ} {A B U V : Op (Bits Λ)}

variable {κ : Type} [DecidableEq κ] {J' : Finset κ} {Q : Region d}

def degreeBound (d : ℕ) := (3^d)^2
def budget (d : ℕ) := 2 * degreeBound d

def contacts (J : Finset κ) (f : κ → Region d) (Q : Region d) :=
  J.filter fun j => ¬Disjoint Q (f j)

def Light (J : Finset κ) (f : κ → Region d) :=
  (∀ i ∈ J, (f i).card ≤ 2) ∧
    ∀ x, (J.filter fun i => x ∈ f i).card ≤ degreeBound d

lemma Light.near {f : κ → Region d} (h : Light J' f) (p : Q.card ≤ 2) :
    (contacts J' f Q).card ≤ budget d := by
  have v : contacts J' f Q ⊆ Q.biUnion (fun x => J'.filter fun i => x ∈ f i) := by
    intro j m
    obtain ⟨b,r⟩ := mem_filter.mp m
    obtain ⟨x,i,k⟩ := Finset.not_disjoint_iff.mp r
    exact mem_biUnion.mpr ⟨x,i,mem_filter.mpr ⟨b,k⟩⟩
  exact (card_le_card v).trans ((card_biUnion_le_card_mul _ _ _ fun x _ => h.2 x).trans
    (Nat.mul_le_mul_right _ p))

lemma ends_card (e : Edge d) : (ends e).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

lemma edge_light (p : Short 1 E) : Light E ends := by
  refine ⟨fun i _ => ends_card _,fun x => ?_⟩
  let f := fun e : E => x ∈ ends e.val
  have h : E.filter (fun e => x ∈ ends e) ⊆ (univ.filter f).image Subtype.val := by
    intro i m
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact mem_image.mpr ⟨⟨i,a⟩,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩
  exact (card_le_card h).trans (card_image_le.trans (p.degree x))

lemma point_light (Λ : Region d) : Light Λ (fun x => {x}) := by
  refine ⟨fun i _ => by simp,fun x => ?_⟩
  have s : Λ.filter (fun i => x ∈ ({i} : Region d)) ⊆ {x} :=
    fun _ m => mem_singleton.mpr (mem_singleton.mp (mem_filter.mp m).2).symm
  refine (card_le_card s).trans ?_
  rw [card_singleton]
  exact Nat.one_le_iff_ne_zero.mpr (by unfold degreeBound; positivity)

lemma budget_pos (d : ℕ) : 0 < budget d := by unfold budget degreeBound; positivity

end AxisOrder
end Magnets
