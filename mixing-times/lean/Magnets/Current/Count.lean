import Magnets.Current.Region

/-! # Counting all ordered bonds whose neighborhood meets a prescribed set -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {D : Energy (Bits Λ)} {G : Interaction 2} {R : ℕ} {J : ℝ}
variable {F H : Axis → Op (Bits Λ)}
variable {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
variable {L α : ℝ}

lemma near_count (W : Finset E) (S : Region 2) (m : ℕ)
    (q : ∀ e ∈ W, ∃ x ∈ S, Near m x e.val.1 ∧ Near m x e.val.2) :
    (W.card:ℝ) ≤ S.card * vol 4 m := by
  let T := fun x : Site 2 => ball x m ×ˢ ball x m
  have h : W.card ≤ (S.biUnion T).card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro e he
    obtain ⟨x,i,k,l⟩ := q e he
    exact mem_biUnion.mpr ⟨x,i,mem_product.mpr ⟨mem_ball.mpr k,mem_ball.mpr l⟩⟩
  have t (x : Site 2) : (T x).card = (2*m+1)^4 := by
    rw [show T x = _ from rfl,card_product,ball_card,←pow_add]
  rw [← vol_cast]
  norm_cast
  exact (h.trans card_biUnion_le).trans_eq (by simp only [t,sum_const,smul_eq_mul])

lemma near_bonds (q : Short R E) (W : Finset E) (S : Region 2) (k : ℕ) :
    ((W.filter (fun e => ¬ Disjoint (ball e.val.1 (R+k)) S)).card:ℝ) ≤
      S.card * vol 4 (2*(R+k)) := by
  apply near_count
  intro e h
  obtain ⟨x,b,c⟩ := not_disjoint_iff.mp (mem_filter.mp h).2
  have v := (mem_ball.mp b).symm
  exact ⟨x,c,v.mono (by omega),(v.trans (q e e.property)).mono (by omega)⟩

lemma volume_bound (m : ℕ) :
    vol 4 (2*m) * (1 + vol 2 m)^8 ≤ (16*2^8) * vol 20 m := by
  have a : vol 4 (2*m) ≤ 16*vol 4 m := by
    unfold vol
    push_cast
    rw [show (16:ℝ) = 2^4 by norm_num,← mul_pow]
    gcongr
    linarith
  have b : 1 + vol 2 m ≤ 2 * vol 2 m := by
    have c : 1 ≤ vol 2 m := one_le_pow₀ (by simp)
    linarith
  calc
    _ ≤ 16*vol 4 m * (2*vol 2 m)^8 := by
      have := vol_pos 4 m
      have := vol_pos 2 m
      gcongr
    _ = _ := by unfold vol;rw [mul_pow,←pow_mul];ring

lemma weighted_sum (R : ℕ) (v : 0 < L) (h : 0 < α) :
    ∃ K : ℝ, 1000 ≤ K ∧ ∀ n : ℕ, ∑ k ∈ range n,
      vol 4 (2*(R+k)) * (1+vol 2 (R+k))^8 * (2*L * exp (-α*k)) ≤ K := by
  obtain ⟨B,b,w⟩ := vol_series 20 h
  let c := (16*2^8) * (2*L) * exp (α*R)
  have p : 0 < c := by unfold c;positivity
  refine ⟨1000+c*B,le_add_of_nonneg_right (by positivity),fun n => ?_⟩
  have i := w (R+n)
  rw [sum_range_add] at i
  have m := (le_add_of_nonneg_left (sum_nonneg (fun k _ =>
    mul_nonneg (vol_pos 20 k).le (exp_nonneg (-α*k))))).trans i
  apply le_trans _ ((mul_le_mul_of_nonneg_left m p.le).trans (le_add_of_nonneg_left
    (by norm_num : (0:ℝ) ≤ 1000)))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  apply (mul_le_mul_of_nonneg_right (volume_bound (R+k)) (by positivity :
    0 ≤ 2*L * exp (-α*k))).trans
  unfold c
  rw [mul_assoc ((16:ℝ)*2^8*_),mul_left_comm (exp _),← exp_add]
  push_cast
  rw [show α*R + -α*(R+k:ℝ) = -α*k by ring];exact le_of_eq (by ring)

end Magnets.Ward
