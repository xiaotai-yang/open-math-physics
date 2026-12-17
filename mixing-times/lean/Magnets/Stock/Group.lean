import Magnets.Stock.Bonds

/-! # Uniform costs per logical cell -/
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


def Stock (c : Cells Λ Q) (G : Λ → Λ → Prop) (r : ℕ) (b : ℝ)
    (A : Op (Bits Λ)) : Prop :=
  ∃ f : Site d → Op (Bits Λ), A = onsiteSum f Q ∧
    ∀ x ∈ Q, Bonds G (c.blocks (patch Q r x)) b (f x)

namespace Stock

lemma add (p : Stock c G r a A) (q : Stock c G r b B) : Stock c G r (a+b) (A+B) := by
  obtain ⟨f,rfl,y⟩ := p
  obtain ⟨h,rfl,t⟩ := q
  exact ⟨f+h,(onsite_add _ _ _).symm,fun _ i => (y _ i).add (t _ i)⟩

lemma scale (p : Stock c G r b A) (w : ℝ) : Stock c G r (|w| * b) ((w:ℂ) • A) := by
  obtain ⟨f,rfl,y⟩ := p
  exact ⟨fun x => (w:ℂ) • f x,Finset.smul_sum ..,fun _ i => (y _ i).scale _⟩

lemma up (p : Stock c G r b A) (h : r ≤ s) (k : b ≤ m) : Stock c G s m A := by
  obtain ⟨f,rfl,y⟩ := p
  exact ⟨f,rfl,fun _ i => ((y _ i).widen (c.mono (hood_mono h))).loosen k⟩

lemma edges {T : Edge d → Op (Bits Λ)}
    (o : 0 ≤ b) (p : ∀ e ∈ axial Q, Bonds G (c.blocks (ends e)) b (T e)) :
    Stock c G 1 (AxisOrder.degreeBound d * b) (∑ e ∈ axial Q, T e) := by
  refine ⟨ArrayModel.share Q T,(ArrayModel.sum_shares Q T).symm,fun x i => ?_⟩
  have h := Bonds.sum_le (ArrayModel.touch Q x) (fun _ j =>
    (p _ (ArrayModel.touch_iff.mp j).1).widen (c.mono (ArrayModel.inside j)))
  rw [ArrayModel.share,ArrayModel.halfSum,←show (↑(1/2:ℝ):ℂ) = 1/2 by norm_num]
  exact (h.scale _).loosen ((mul_le_of_le_one_left h.nn (by norm_num)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ArrayModel.degree _ _)) o))

end Stock
end Chiral
end Magnets
