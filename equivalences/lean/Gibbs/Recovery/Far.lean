import Gibbs.Recovery.Velocity

/-! # Summing the speed estimate at the far cut -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Recovery
variable {d R : ℕ} {Λ I Q X : Region d} {J : ℝ} {H : Interaction d}
  {S : Finset (Region d)}
namespace Expansion
variable (p : Expansion Λ H S R)

variable {r : ℕ} {x : Site d} {i : Label S}

include p in
lemma far_disjoint (k : hood Λ I (R+r+R) ⊆ Q) (m : i ∈ exitSet Q S) :
    i ∉ source I S := by
  intro u
  obtain ⟨y,hy,h⟩ := not_disjoint_iff.mp (mem_source.mp u)
  apply mem_exit.mp m
  intro x hx
  exact k (mem_hood.mpr ⟨p.contained i hx, y,h,(p.size i _ hy _ hx).mono (by omega)⟩)

lemma far_radius (k : hood Λ I (R+r+R) ⊆ Q) (hx : x ∈ hood Λ I R)
    (m : i ∈ exitSet Q S) : r ≤ radius (singleton_nonempty x) (p.anchor i) := by
  obtain ⟨_,y,hy,h⟩ := mem_hood.mp hx
  by_contra! z
  obtain ⟨l,hl,a⟩ := radius_spec (singleton_nonempty x) (p.anchor i)
  obtain rfl := mem_singleton.mp hl
  apply mem_exit.mp m
  intro t ht
  exact k (mem_hood.mpr ⟨p.contained i ht, y,hy, (h.trans (a.mono z.le)).trans
    (p.size i _ (p.anchor_mem i) _ ht)⟩)

def TailConstant (d : ℕ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ x : Site d, ∀ Y : Region d, ∀ r : ℕ,
    (∀ y ∈ Y, r ≤ radius (singleton_nonempty x) y) →
      ∑ y ∈ Y, fall x y ≤ C * exp (-(1/2)*r)

theorem has_tail (d : ℕ) : ∃ C, TailConstant d C := by
  obtain ⟨C,g,k⟩ := decay_tail d (by norm_num : (0:ℝ)<1)
  exact ⟨C,g,fun x Y r b => by simpa [fall] using k (singleton_nonempty x) Y r b⟩

variable {C : ℝ} (c : TailConstant d C) (j : 0 ≤ J) (b : Incident Λ H J)
  (k : hood Λ I (R+r+R) ⊆ Q)
include c j b k

lemma far_sum (hx : x ∈ hood Λ I R) :
    ∑ i ∈ exitSet Q S, toll H i * fall x (p.anchor i) ≤
      piecesPerTerm d R * J * C * exp (-(1/2)*r) := by
  let Y := Λ.filter fun y => r ≤ radius (singleton_nonempty x) y
  have q (i) (m : i ∈ exitSet Q S) : p.anchor i ∈ Y :=
    mem_filter.mpr ⟨p.contained i (p.anchor_mem i),p.far_radius k hx m⟩
  have g (y) (hy : y ∈ Y) :
      (∑ i ∈ (exitSet Q S).filter (fun i => p.anchor i = y), toll H i) ≤
        piecesPerTerm d R * J := by
    have z := p.budget b (singleton_subset_iff.mpr (mem_filter.mp hy).1)
      ((exitSet Q S).filter fun i => p.anchor i = y) (by
        intro i hi
        exact not_disjoint_iff.mpr
          ⟨_,p.anchor_mem i,mem_singleton.mpr (mem_filter.mp hi).2⟩)
    simpa only [card_singleton,Nat.cast_one,mul_one] using z
  rw [← sum_fiberwise_of_maps_to q, mul_assoc (piecesPerTerm d R * J)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (c.2 x Y r (fun _ h => (mem_filter.mp h).2)) (mul_nonneg (pieces_pos _ _).le j))
  rw [Finset.mul_sum]
  refine sum_le_sum fun y hy => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (g y hy) (fall_pos _ _).le)
  rw [Finset.sum_mul]
  exact sum_le_sum fun i hi => by rw [(mem_filter.mp hi).2]

lemma at_exit (h : I.Nonempty) (a : I ⊆ Λ) :
    ∑ i ∈ exitSet Q S, toll H i * p.weight h i ≤
      (piecesPerTerm d R * J * C) * (1 + sourceMass H I S) * exp (-(1/2)*r) := by
  let K := piecesPerTerm d R * J * C
  let e := exp (-(1/2)*(r:ℝ))
  have g (i) (hi : i ∈ exitSet Q S) :
      toll H i * p.weight h i =
        toll H i * fall h.choose (p.anchor i) +
        ∑ l ∈ source I S, toll H l * (toll H i * fall (p.anchor l) (p.anchor i)) := by
    rw [weight,if_neg (p.far_disjoint k hi),zero_add,profile,mul_add,Finset.mul_sum]
    exact congrArg (_+·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  rw [sum_congr rfl g,Finset.sum_add_distrib,Finset.sum_comm]
  apply (add_le_add (p.far_sum c j b k (sub_hood a h.choose_spec))
    (show (∑ l ∈ source I S, ∑ i ∈ exitSet Q S,
        toll H l * (toll H i * fall (p.anchor l) (p.anchor i))) ≤ sourceMass H I S * (K*e)
      from ?_)).trans
  · exact le_of_eq (by unfold K e;ring)
  · rw [sourceMass,Finset.sum_mul]
    refine sum_le_sum fun l hl => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (p.far_sum c j b k (p.near_source hl)) (norm_nonneg _)

end Expansion
end Gibbs.Recovery
