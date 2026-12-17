import Magnets.Ring.Geometric

/-! # Equal-time correlation with an arbitrary remote observable -/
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

lemma Influence.remote (p : Influence ρ x₀ a n u u) (q : 0 ≤ u)
    (c : Central (ball x₀.val n) B) :
    ‖ρ.mean (onsite Λ (x₀,a)*B)‖ ≤ 6*u*‖B‖ := by
  let S := Λ \ ball x₀.val n
  let i : S ⊆ Λ := sdiff_subset
  have v : Central S (onsite Λ (x₀,a)) :=
    Supported.onsite x₀ (mem_ball.mpr (near_self _ _)) _
  let m := insertTest ρ i (onsite Λ (x₀,a))
  have b (Y : Op (Bits S)) (h : Y.PosSemidef) : |(m Y).re| ≤ 2*u*‖Y‖ := by
    have k : Central (ball x₀.val n) (localOp i Y) :=
      fun j w => (Supported.of_local i Y).off _ (fun t => (mem_sdiff.mp t).2 w)
    have g := p _ (onFactor_psd (split i) h) k
    have z := (real_budget _).trans ((ρ.mean_bound (localOp i Y)).trans (localOp_norm i Y))
    change _ ≤ u*(ρ.mean (localOp i Y)).re+u*‖localOp i Y‖ at g
    rw [local_iso] at g
    exact g.trans (by linarith only [mul_le_mul_of_nonneg_left z q])
  have d : Deficient m (2*u) := fun Y h => (abs_le.mp (b Y h)).1
  have h := (abs_le.mp (b 1 PosSemidef.one)).2
  rw [norm_one,mul_one] at h
  have t := d.control (by positivity) (insert_real ρ (onsite_hermitian _ _) v i)
    (by positivity) h
  obtain ⟨Y,e⟩ := Central.support (A:=B) (fun j w =>
    c j (by by_contra f;exact (mem_sdiff.mp w).2 (mem_sdiff.mpr ⟨j.property,f⟩))) i
  rw [← e,local_iso]
  exact (t.1 Y).trans_eq (by ring)

theorem equal_time (R : ℕ) (j₀ : 0 ≤ J) (t : 0 < θ) (v : θ ≤ 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ {Λ : Region 2} {D : Energy (Bits Λ)} {E : Finset (Edge 2)} {j : Edge 2 → ℝ},
      Isotropic D R J E j → ∀ (x : Λ) (a : Axis) (B : Op (Bits Λ)),
      Central (ball x.val (C*36^m)) B →
      ‖D.gibbs.mean (onsite Λ (x,a)*B)‖ ≤ 6*θ^m*‖B‖ := by
  obtain ⟨C,c,u⟩ := geometric R j₀ t v
  refine ⟨C,c,?_⟩
  filter_upwards [u] with m p
  intro Λ D E j h x a Y b
  exact (p h x a).remote (by positivity) b

end Magnets.Ward
