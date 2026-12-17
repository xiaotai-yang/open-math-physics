import Magnets.Stock.Collect

/-! # One set of retained bonds and a uniform bound on all its weights -/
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

def retain (c : Cells Λ Q) (r : ℕ) :=
  Q.biUnion fun x => axial (c.blocks (patch Q r x))

omit [Nonempty Λ] in
lemma retain_sub (c : Cells Λ Q) (r : ℕ) : retain c r ⊆ axial (c.blocks Q) :=
  biUnion_subset.mpr fun _ _ => axial_mono (c.mono patch_sub)

omit [Nonempty Λ] in
lemma Cells.owner_in (p : x ∈ Q) (t : y ∈ c.part x) (k : I ⊆ Q)
    (a : y ∈ c.blocks I) : x ∈ I := by
  by_contra v
  exact (mem_sdiff.mp (c.away k p v t)).2 a

omit [Nonempty Λ] in
lemma patch_size (Q : Region d) (r : ℕ) (x : Site d) : (patch Q r x).card ≤ (2*r+1)^d :=
  (card_le_card (show patch Q r x ⊆ ball x r from
    fun _ h => mem_ball.mpr (mem_patch.mp h).2)).trans_eq (ball_card _ _)

omit [Nonempty Λ] in
lemma aggregate (p : 0 ≤ b)
    {w : Site d → Edge d → ℝ} (a : ∀ x ∈ Q, Coefficients (c.blocks (patch Q r x)) b (w x))
    (i : e ∈ retain c r) : |∑ x ∈ Q, w x e| ≤ (((2*r+1)^d:ℕ):ℝ)*b := by
  obtain ⟨y,j,t⟩ := mem_biUnion.mp (mem_axial.mp (retain_sub c r i)).1.1
  have h : ∑ x ∈ patch Q r y, w x e = ∑ x ∈ Q, w x e := by
    refine sum_subset patch_sub fun x k l => ?_
    by_contra q
    have u := c.owner_in j t patch_sub (mem_axial.mp ((a x k e).2 q)).1.1
    exact l (mem_patch.mpr ⟨k,(mem_patch.mp u).2.symm⟩)
  rw [← h]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ k =>
    (a _ (patch_sub k) e).1).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (patch_size _ _ _)) p

lemma Stock.collect (p : Stock c Adjacent r b A) (k : 0 ≤ b) :
    ∃ z : ℂ, ∃ w : Edge d → ℝ, (∀ e ∈ retain c r, |w e| ≤ (((2*r+1)^d:ℕ):ℝ)*b) ∧
      A = z • 1 + net Λ (retain c r) w := by
  obtain ⟨f,rfl,h⟩ := p
  have j (x) (i : x ∈ Q) := (h _ i).collect (E:=retain c r) (subset_biUnion_of_mem (fun y => axial (c.blocks (patch Q r y))) i)
  unfold Collected at j
  choose! z w q a using j
  refine ⟨∑ x ∈ Q, z x,fun e => ∑ x ∈ Q, w x e,fun _ i => aggregate k q i,?_⟩
  unfold onsiteSum
  rw [sum_congr rfl a,sum_add_distrib,← sum_smul]
  congr 1
  unfold net
  rw [sum_comm]
  simp only [Complex.ofReal_sum,sum_smul]

end Chiral
end Magnets
