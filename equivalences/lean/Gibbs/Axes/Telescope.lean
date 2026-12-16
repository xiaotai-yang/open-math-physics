import Gibbs.Axes.Increment

/-! # Finite induction on the radius, with the reciprocal tail kept explicit -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Axes
open Recovery Double Remote Register
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {A B H P Q U V : Op μ} {a b c δ ε K : ℝ}
  {d p q m n r s : ℕ} {Λ I J : Region d} {x y : Site d}
  {f g : Op (Bits Λ) →⋆ₐ[ℂ] Op μ}

open Patch Direct Weight Sandwich
variable {D G : Layout d} {i : I ⊆ Λ} {u : Op (D.V Λ) →⋆ₐ[ℂ] Op μ}
  {X Y : Op (D.V Λ)}

lemma subtract (h : Local D i X) (k : Local D i Y) : Local D i (X-Y) := by
  obtain ⟨P,rfl⟩ := h
  obtain ⟨Q,rfl⟩ := k
  exact ⟨P-Q,map_sub _ P Q⟩

lemma telescope (h : Ball H u y p K) (k : 0 ≤ K) (g : Tiny D y (p+2) a X)
    (n : ℕ) (m : 1 ≤ n) (Y : Op (D.V Λ))
    (l : Local D (hood_sub : each Λ (2*n) y ⊆ Λ) Y) (e : ‖Y-X‖*(n:ℝ)^(p+2) ≤ a) :
    size H (u Y) ≤ 4*K*a + 8*K*a*(1-(n:ℝ)⁻¹) := by
  have a₀ := (norm_nonneg _).trans g.1
  induction n, m using Nat.le_induction generalizing Y with
  | base =>
    have r : ‖Y‖ ≤ a+a := by
      simpa using (norm_sub_le_norm_sub_add_norm_sub Y X 0).trans
        (add_le_add (show ‖Y-X‖ ≤ a by simpa using e) (by simpa using g.1 : ‖X-0‖ ≤ a))
    have z := (h 1 le_rfl).estimate (l.up (hood_mono (by decide)) hood_sub)
    simp only [Nat.cast_one,one_pow,mul_one,inv_one,sub_self,mul_zero,add_zero] at z ⊢
    exact z.trans ((mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ 2*K)).trans_eq (by ring))
  | succ n m ih =>
    obtain ⟨Z,v,w⟩ := g.2 n m
    have k₀ := ih Z v w
    have k₁ : Local D (hood_sub : each Λ (4*n) y ⊆ Λ) (Y-Z) :=
      subtract (l.up (hood_mono (by omega)) _) (v.up (hood_mono (by omega)) _)
    have k₂ : ‖Y-X‖*(n:ℝ)^(p+2) ≤ a := by
      apply le_trans _ e
      gcongr
      omega
    have r := norm_sub_le_norm_sub_add_norm_sub Y X Z
    rw [norm_sub_rev X Z] at r
    have z := ((h n m).estimate k₁).trans (two_steps (Nat.one_le_cast.mpr m) k₂ w r k a₀)
    rw [map_sub] at z
    apply (triangle H (u Y) (u Z)).trans
    rw [Nat.cast_succ]
    exact (add_le_add k₀ z).trans_eq (by ring)

end Gibbs.Axes
