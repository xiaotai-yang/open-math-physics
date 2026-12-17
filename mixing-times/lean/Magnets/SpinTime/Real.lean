import Magnets.Ring.Remote
import Magnets.SpinTime.Cycle

/-! # Real-time two-spin estimates with explicit dependence on time -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {D : Energy (Bits Λ)} {R : ℕ} {J : ℝ}
variable {F H : Axis → Op (Bits Λ)}
variable {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
variable {L α : ℝ}
variable {p : Isotropic D R J E j} {W : Finset E}
variable {o : Site 2} {N : ℕ}
open scoped ComplexOrder MatrixOrder
variable {X : Stream (cuff Λ o n)} {i : S ⊆ Λ} {b₀ κ τ η : ℝ} {ρ : State (Bits Λ)}
variable {x₀ : Λ}
open Filter
variable {m l : ℕ} {θ : ℝ}
variable {y₀ : Λ}

lemma correlation_error (p : Influence ρ x₀ a n u u) (h : u ∈ Set.Icc (0:ℝ) 1)
    (c : Central (ball x₀.val n) B) (k : ‖A-B‖ ≤ ε) (t : ‖A‖ ≤ 1) :
    ‖ρ.mean (onsite Λ (x₀,a)*A)‖ ≤ 6*u + 7*ε := by
  let Y := onsite Λ (x₀,a)
  have g : ‖Y‖ = 1 := onsite_norm _ _
  have e := (ρ.mean_bound (Y*(A-B))).trans (norm_mul_le _ _)
  rw [g,one_mul,Matrix.mul_sub,State.mean_diff] at e
  have w := norm_le_norm_sub_add B A
  rw [norm_sub_rev] at w
  have z : ‖B‖ ≤ ε+1 := w.trans (add_le_add k t)
  have j := (p.remote h.1 c).trans
    (mul_le_mul_of_nonneg_left z (by linarith [h.1] : 0 ≤ 6*u))
  apply (norm_le_norm_sub_add _ (ρ.mean (Y*B))).trans
  apply (add_le_add (e.trans k) j).trans
  linarith only [mul_le_mul_of_nonneg_right h.2 ((norm_nonneg _).trans k)]

lemma rotate_site (p : FiniteSpeed D R J) (y : Λ) (b : Axis) (t : ℝ) :
    Localized 1 (singleton_nonempty y.val) (8*exp (4*hamCost 2 R J*|t|))
      (D.rotate t (onsite Λ (y,b))) := by
  let i := singleton_subset_iff.mpr y.property
  let Y := renameOp (readBit y.val) (pauli b)
  have w : ‖Y‖ = 1 := (local_iso i Y).symm.trans (onsite_norm Λ (y,b))
  simpa only [w,mul_one] using p.rotate (singleton_nonempty y.val) i Y t

lemma real_time :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Λ : Region 2} {D : Energy (Bits Λ)} {R n : ℕ} {J u : ℝ} {x y : Λ} {a : Axis},
      FiniteSpeed D R J → Influence D.gibbs x a n u u → u ∈ Set.Icc (0:ℝ) 1 →
      ¬ Near (2*n) x.val y.val → ∀ (b : Axis) (t : ℝ),
      ‖D.gibbs.mean (onsite Λ (x,a)*D.rotate t (onsite Λ (y,b)))‖ ≤
        (6*u+C*exp (-(1/2)*n))*exp (4*hamCost 2 R J*|t|) := by
  obtain ⟨C,hC,q⟩ := localized_tail 2 zero_lt_one
  refine ⟨56*C,by positivity,?_⟩
  intro Λ D R n J u x y a g p h v b t
  obtain ⟨Y,y₁⟩ := q _ (by positivity) (rotate_site g y b t) n
  let i := (hood_sub : hood Λ {y.val} n ⊆ Λ)
  have z : Central (ball x.val n) (localOp i Y) := by
    intro j w
    apply (Supported.of_local i Y).off
    intro k
    obtain ⟨_,l,a,e⟩ := mem_hood.mp k
    rw [mem_singleton.mp a] at e
    exact v (((mem_ball.mp w).trans e.symm).mono (by omega))
  have m := correlation_error p h z y₁ ((D.rotate_norm t _).trans_eq (onsite_norm _ _))
  have f := hamCost_nonneg 2 R g.nonneg
  have s := le_mul_of_one_le_right (by linarith [h.1] : 0 ≤ 6*u)
    (one_le_exp (by positivity : 0 ≤ 4*hamCost 2 R J*|t|))
  rw [card_singleton,Nat.cast_one] at m
  linarith only [m,s]

end Magnets.Ward
