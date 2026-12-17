import Magnets.Ring.Iterate

/-!
# Uniform decay faster than any fixed inverse power

On the geometric sequence of radii C·36^m the ratio θ is arbitrary.
The temperature and range affect C and when this estimate starts to hold.
-/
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

lemma capacity_geometric (K L : ℝ) (N m : ℕ) :
    capacity K L (extent N*(6^m*6^m)) =
      (baseCost K L * (extent N:ℝ)^4) * ((36:ℝ)^4)^m := by
  rw [capacity,← mul_pow,show (6:ℕ)*6 = 36 by decide]
  push_cast
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm m 4,mul_assoc]

theorem geometric (R : ℕ) (j₀ : 0 ≤ J) (t : 0 < θ) (v : θ ≤ 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ {Λ : Region 2} {D : Energy (Bits Λ)} {E : Finset (Edge 2)} {j : Edge 2 → ℝ},
      Isotropic D R J E j → ∀ (x : Λ) (a : Axis),
      Influence D.gibbs x a (C*36^m) (θ^m) (θ^m) := by
  obtain ⟨L,α,K,w,f,b,k⟩ := layers R j₀
  obtain ⟨N,q⟩ := exists_nat_gt (gainFactor K / θ)
  have g := gain_pos (by linarith : 1 ≤ K)
  have i : 0 < N := Nat.cast_pos.mp ((div_pos g t).trans q)
  have p : gainFactor K / N ≤ θ := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact ((div_lt_iff₀ t).mp q).le
  have u : 0 < extent N := by unfold extent;positivity
  have h : 1 ≤ baseCost K L * (extent N:ℝ)^4 :=
    one_le_mul_of_one_le_of_one_le (base_large b w) (one_le_pow₀ (Nat.one_le_cast.mpr u))
  have c := accumulated_tail h (by norm_num : 1 ≤ (36:ℝ)^4) f t v
  have z := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 6)
  refine ⟨extent N,u,?_⟩
  filter_upwards [c,z.eventually_ge_atTop R,z.eventually_ge_atTop N] with m l r n
  intro Λ D E j h' x a
  obtain ⟨G⟩ := k h'
  have y := G.iterate i r n t v p x a m le_rfl
  rw [capacity_geometric,Nat.cast_pow,Nat.cast_ofNat] at y
  apply y.enlarge _ le_rfl l
  rw [← mul_pow];exact le_rfl

end Magnets.Ward
