import Magnets.Decode.Sight

/-! # A real encoding gives exact reversal symmetry in the measured basis -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a p q : ℝ}

open AxisOrder

lemma central_y (x : Λ) (h : CentralAt x A) : Commute A (Y x) := by
  rw [complex_axis]
  exact (h.1.mul_right h.2).smul_right _

lemma sight_support (h : Supported I A) : Supported I (turn (sight Λ) A) := by
  intro x m
  have p := h x m
  have v := p.2.map (turn (sight Λ))
  change Commute _ (turn _ (Z x)) at v
  rw [sight_Z] at v
  have w := (central_y _ p).map (turn (sight Λ))
  rw [sight_Y] at w
  exact ⟨v,w⟩

lemma sight_preserves (I : Region d) : Preserves (sight Λ) I := by
  intro A h x m
  have p := h x m
  have t : ∀ B : Op (Bits Λ), Commute A (turn (sight Λ) B) →
      Commute (turn (sight Λ)⁻¹ A) B := by
    intro B e
    simpa only [undo_turn] using e.map (turn (sight Λ)⁻¹)
  change Commute _ (AxisOrder.X x) ∧ Commute _ (Z x)
  constructor
  · apply t
    rw [sight_X]
    exact central_y _ p
  apply t
  rw [sight_Z];exact p.1

lemma sight_expands (Λ : Region d) : Expands (sight Λ) 1 :=
  fun _ i _ h => ⟨_,i,by rw [one_mul],sight_support h⟩

lemma sight_rev (s t : Bits Λ) :
    (sight Λ).val (invert Λ s) t = conj ((sight Λ).val s t) := by
  simp only [sight,Lee.weave_entry,map_prod]
  apply prod_congr rfl
  intro x _
  change eye (!(s x)) (t x) = conj (eye (s x) (t x))
  cases s x <;> cases t x <;> simp [eye,rows]

lemma sight_even (h : Lee.Plain ρ.mat) :
    EvenLaw (ρ.conjBy (sight Λ).property) := by
  intro s
  have r := (ρ.conjBy (sight Λ).property).psd.isHermitian.apply s s
  refine Eq.trans ?_ r
  simp only [State.mat,State.eval_conjBy,Matrix.mul_apply,conjTranspose_apply,
    Complex.star_def,sight_rev,map_sum,map_mul,starRingEnd_self_apply]
  unfold State.mat at h
  simp only [h _ _]

theorem even_of_real [Nonempty Λ] {u : Gate (Bits Λ)}
    (h : Lee.Plain D.mat) (k : Lee.Plain u.val) :
    EvenLaw (frame (sight Λ * u) D).gibbs := by
  have h' : Lee.Plain (frame u D).mat := by rw [frame_mat];exact h.turn k
  have w : frame (sight Λ * u) D = frame (sight Λ) (frame u D) := by
    simp only [frame,Submonoid.coe_mul,Matrix.mul_assoc]
  rw [w,frame_gibbs]
  exact sight_even h'.gibbs

end Chiral
end Magnets
