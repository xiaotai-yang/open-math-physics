import Magnets.Array.Cubic

/-! # The local algebra hypotheses hold without any commutation assumption on bonds -/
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
namespace ArrayModel
variable {e₁ e₂ e₃ : Edge d} {P D₁ : Site d → Op (Bits Λ)}
  {V₁ V₂ C₀ S₁ L₁ : Edge d → Op (Bits Λ)} {δ m : ℝ}

variable {T₁ T₂ T₃ : Edge d → Op (Bits Λ)}


lemma half_herm (h : ∀ e ∈ E, (T₁ e).IsHermitian) : (halfSum E T₁).IsHermitian := by
  apply Matrix.IsHermitian.smul _ (by simp [IsSelfAdjoint])
  rw [IsHermitian,conjTranspose_sum]
  exact sum_congr rfl fun _ t => (h _ t).eq

lemma half_bound (h : ∀ e ∈ E, ‖T₁ e‖ ≤ m) : ‖halfSum E T₁‖ ≤ E.card*m := by
  have k : ‖(1/2:ℂ)‖ ≤ 1 := by norm_num
  rw [halfSum,norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) k).trans ((norm_sum_le _ _).trans ?_)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

lemma share_herm (h : ∀ e ∈ axial Q, (T₁ e).IsHermitian) :
    (share Q T₁ x).IsHermitian :=
  half_herm (fun _ t => h _ (touch_iff.mp t).1)

lemma share_bound (w : 0 ≤ m) (h : ∀ e ∈ axial Q, ‖T₁ e‖ ≤ m) :
    ‖share Q T₁ x‖ ≤ AxisOrder.degreeBound d * m :=
  (half_bound (fun _ t => h _ (touch_iff.mp t).1)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (degree _ _)) w)

lemma share_local (h : ∀ e ∈ axial Q, Supported (c.blocks (ends e)) (T₁ e)) :
    Supported (c.blocks (patch Q 1 x)) (share Q T₁ x) :=
  (local_sum (fun _ t => (h _ (touch_iff.mp t).1).weaken (c.mono (inside t)))).scale _

lemma sum_shares (Q : Region d) (V : Edge d → Op (Bits Λ)) :
    onsiteSum (share Q V) Q = ∑ e ∈ axial Q, V e := by
  have a (x : Site d) (e : Edge d) : x ∈ Q ∧ e ∈ touch Q x ↔ e ∈ axial Q ∧ x ∈ ends e := by
    rw [touch_iff];exact ⟨fun h => h.2,fun ⟨k,i⟩ => ⟨axial_internal Q _ k i,k,i⟩⟩
  simp only [onsiteSum,share,halfSum,←Finset.smul_sum]
  rw [sum_comm' (fun x e => (a x e).trans and_comm),Finset.smul_sum]
  apply sum_congr rfl
  intro e t
  rw [ends,sum_insert (by simpa using axial_ne t),sum_singleton]
  module

namespace System
variable (sys : System c X D₁ P V₁ V₂ C₀ m)
include sys

lemma algebra (q : Window Q x E I P A) (l : Projection A) :
    Dress.Algebra (D₁ x) (share Q V₁ x) (share Q V₂ x) A (halfSum E V₁)
      (share Q price x) (share Q C₀ x) :=
  ⟨(sys.penalty.pos _ q.here).isHermitian,share_herm sys.first.herm,share_herm sys.second.herm,
    half_herm (fun _ t => sys.first.herm _ (q.valid t)),
    share_herm (fun _ _ => isHermitian_one.smul (by simp [IsSelfAdjoint])),
    share_herm sys.self,l,sys.fixed q,sys.cancel q,sys.prices q,sys.splitting q⟩

end System
end ArrayModel
end Chiral
end Magnets
