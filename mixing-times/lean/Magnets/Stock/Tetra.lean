import Magnets.Stock.Four

/-! # Six bonds implement the cell penalty -/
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


lemma _root_.Magnets.Chiral.Tiny.inside_eq (i k : Two) :
    mat (Tiny.inside i k) = couple (tap i) (tap k) :=
  mat_dot _ _ _ _ (mat_port i) (mat_port k)

namespace QuadPort
variable {p : Two → Λ} {e : Embed Λ Four}
variable (q : QuadPort p e)
include q

lemma pair (i k : Two) : e (mat (Tiny.inside i k)) = Lee.dot (p i) (p k) := by
  rw [Tiny.inside_eq]
  simp only [couple,map_sum,map_mul,q _ _]
  rfl

lemma tetra_price (l : ∀ i, (p i).val ∈ X) (h : ∀ i k, i ≠ k → G (p i) (p k)) :
    Bonds G X 2 (e coreD) := by
  have b (i k : Two) (n : i ≠ k) :
      Bonds G X 1 (e (mat (Tiny.inside i k))) := by
    rw [q.pair]
    exact Bonds.contact _ _ (h _ _ n) (l _) (l _)
  have s := ((b a₀ a₁ (by decide)).add (b a₀ a₂ (by decide))).add
    (((b a₀ a₃ (by decide)).add (b a₁ a₂ (by decide))).add
      ((b a₁ a₃ (by decide)).add (b a₂ a₃ (by decide))))
  have v := ((Bonds.constant 6).add s).scale (1/4)
  simp only [coreD,d4,tetra,mat_plus,mat_times,mat_id,Int.cast_ofNat,map_add,map_one,map_smul]
  simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at v
  exact v.loosen (by norm_num)

end QuadPort

def fee (f : Two → Two → ℤ) : ℝ := ∑ i, ∑ k, |(f i k:ℝ)| * 1
lemma fee_nn (f) : 0 ≤ fee f := by unfold fee;positivity

lemma joint_link {l r : Embed Λ Four} {p q : Two → Λ} (k : Together l r)
    (h : QuadPort p l) (v : QuadPort q r) (i j : Two) :
    k.joint (link i j) = Lee.dot (p i) (q j) := by
  rw [link_tensor,map_sum]
  exact sum_congr rfl fun _ _ => by rw [k.test,h,v];rfl

lemma joint_fee {l r : Embed Λ Four} {p q : Two → Λ} (k : Together l r)
    (h : QuadPort p l) (v : QuadPort q r) (f : Two → Two → ℤ)
    (m : ∀ i, (p i).val ∈ X) (n : ∀ i, (q i).val ∈ X) (g : ∀ i j, G (p i) (q j)) :
    Bonds G X (fee f) (k.joint (transfer f)) := by
  simp only [fee,transfer,map_sum,map_smul,joint_link k h v]
  refine Bonds.sum _ fun i _ => Bonds.sum _ fun j _ => ?_
  simpa only [Complex.ofReal_intCast] using
    (Bonds.contact _ _ (g i j) (m _) (n _)).scale (f i j)

end Chiral
end Magnets
