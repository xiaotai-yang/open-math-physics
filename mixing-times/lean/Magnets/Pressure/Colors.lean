import Magnets.Pressure.Pair

/-! # Splitting all patch centers into separated color classes -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open scoped Kronecker
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {Λ S T U V : Region 2} {L : Finset Λ} {i j k x y : Λ}
    {A G H P Q K M : Op (Bits Λ)} {s : Site 2 → ℝ} {ρ σ τ : State (Bits Λ)}
    {B : Λ → Λ → ℝ} {C : ℝ} {n ℓ : ℕ}
open Ward (rad rad_symm rad_diff nearby)
variable {X Y Z : Doubled Λ}
open Gibbs.Response
variable {I : Region 2} {o z₀ : Site 2} {D : Energy (Bits Λ)} {α β J : ℝ} {R : ℕ}

abbrev Color (n : ℕ) := Fin 2 → Fin (n+1)

def remainder (n : ℕ) (x : ℤ) : Fin (n+1) :=
  ⟨(x%((n:ℤ)+1)).toNat,by have := Int.emod_lt_of_pos x (show 0 < (n:ℤ)+1 by omega);omega⟩

def color (n : ℕ) (x : Site 2) : Color n := fun i => remainder n (x i)

lemma color_near (e : color n o = color n z₀) (p : Near n o z₀) : o = z₀ := by
  funext i
  have h := congrArg Fin.val (congrFun e i)
  change (o i % ((n:ℤ)+1)).toNat = (z₀ i % ((n:ℤ)+1)).toNat at h
  have k : (n:ℤ)+1 ≠ 0 := by omega
  have a := Int.emod_nonneg (o i) k
  have b := Int.emod_nonneg (z₀ i) k
  have x : o i % ((n:ℤ)+1) = z₀ i % ((n:ℤ)+1) := by omega
  have y := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp x)
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs y (by have := p i;omega))

lemma color_spread (I : Region 2) (ℓ n : ℕ) (c : Color (2*ℓ+n)) :
    Spread (I.filter fun x => color (2*ℓ+n) x = c) ℓ n := by
  intro x h y k d v
  exact d (color_near ((mem_filter.mp h).2.trans (mem_filter.mp k).2.symm) v)

def colors (ℓ n : ℕ) : ℝ := Fintype.card (Color (2*ℓ+n))

lemma colors_pos (ℓ n : ℕ) : 0 < colors ℓ n := by unfold colors;positivity

theorem assemble (I : Region 2) (f : Site 2 → ℝ)
    (k : ∀ U : Region 2, Spread U ℓ n → ∑ x ∈ U, f x ≤ C) :
    ∑ x ∈ I, f x ≤ colors ℓ n * C := by
  rw [← sum_fiberwise I (color (2*ℓ+n)) f]
  apply (sum_le_sum (fun c _ => k _ (color_spread I ℓ n c))).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul,colors]

end Magnets.Lee.Flow
