import Magnets.Stock.Union

/-! # Stability for independent errors on the retained edges

Assign each retained edge to just one patch containing it. This also
controls perturbations of edges whose combined target coefficient is zero.
-/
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

open AxisOrder
variable [Nonempty Λ] {w₀ w₁ : Edge d → ℝ} {z₀ : ℂ}

def bill (d r M : ℕ) : ℝ := (↑((2*r+1)^d*M*d:ℕ) : ℝ) * 3

lemma bill_nn (d r M : ℕ) : 0 ≤ bill d r M := by unfold bill; positivity

lemma margin (g : ∀ x ∈ Q, (c.part x).card ≤ M) (t : 0 ≤ δ)
    (j : ∀ e ∈ retain c r, |w₀ e| ≤ δ) :
    ∃ R : Site d → Op (Bits Λ), net Λ (retain c r) w₀ = onsiteSum R Q ∧
      (∀ x ∈ Q, Supported (c.blocks (patch Q r x)) (R x)) ∧
      (∀ x ∈ Q, ‖R x‖ ≤ bill d r M * δ) := by
  have p (e) (i : e ∈ retain c r) := mem_biUnion.mp i
  choose! home a b using p
  let Z := fun x => (retain c r).filter fun e => home e = x
  have u (x) : Z x ⊆ retain c r := filter_subset _ _
  have v (x) : Z x ⊆ axial (c.blocks (patch Q r x)) := by
    intro e i
    rw [← (mem_filter.mp i).2]
    exact b _ (u _ i)
  refine ⟨fun x => net Λ (Z x) w₀, (sum_fiberwise_of_maps_to a
    (fun e => (w₀ e:ℂ) • coupling Λ e)).symm,fun x _ =>
      net_local (c.inside patch_sub) (fun _ i => axial_internal _ _ (v x i)),fun x _ => ?_⟩
  have a : (Z x).card ≤ (2*r+1)^d*M*d := (card_le_card (v x)).trans
    ((Contour.axial_count _).trans (Nat.mul_le_mul_right d
      ((c.size g patch_sub).trans (Nat.mul_le_mul_right M (patch_size _ _ _)))))
  refine (net_bound (fun _ i => j _ (u x i))).trans ?_
  rw [bill,mul_right_comm _ 3,mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a) (by positivity)

lemma Step.choose_edges (p : Step c X Y A B s ε) (m : Stock c Adjacent r b B)
    (g : ∀ x ∈ Q, (c.part x).card ≤ M) (k : 0 ≤ b) (t : 0 ≤ δ) :
    ∃ w : Edge d → ℝ, (∀ e ∈ retain c r, |w e| ≤ (((2*r+1)^d:ℕ):ℝ)*b) ∧
      ∀ f : Edge d → ℝ, (∀ e ∈ retain c r, |f e - w e| ≤ δ) →
        Step c X Y A (net Λ (retain c r) f) (s+r) (ε+bill d r M*δ) := by
  obtain ⟨z,w,j,rfl⟩ := m.collect k
  have q := p.output_shift (-z)
  rw [←add_assoc,←add_smul,neg_add_cancel,zero_smul,zero_add] at q
  refine ⟨w,j,fun f h => ?_⟩
  obtain ⟨R,u,v,n⟩ := margin (w₀:=f-w) g t h
  have a := q.trans (Step.small p.inside (mul_nonneg (bill_nn _ _ _) t) v n)
  rwa [←u,←net_plus,add_sub_cancel] at a

end Chiral
end Magnets
