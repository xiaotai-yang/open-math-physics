import Gibbs.Recovery.Network

/-! # Comparison on a selected set of interaction labels -/
noncomputable section
open Real Set
namespace Gibbs.Recovery

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Network

variable {n : Network X ι} {A B : Set X} {V : Set (Probe X)}
  {w : ι → ℝ} {v u R : ℝ} {x : X} {φ : Probe X}

omit [DecidableEq ι] in
lemma testing (x : X) (φ : Probe X) (a b : ι → ℝ) (F : Finset ι) (q : ι → ℝ)
    (off : ∀ j ∉ F, a j = b j ∨ φ (n.G j x) = 0)
    (hit : ∀ j ∈ F, |a j - b j| * ‖φ (n.G j x)‖ ≤ q j) :
    ‖φ (n.mix a x - n.mix b x)‖ ≤ ∑ j ∈ F, q j := by
  classical
  rw [mix_apply, mix_apply, ← Finset.sum_sub_distrib, map_sum,
    ← Finset.sum_subset (Finset.subset_univ F) (fun j _ hj => ?_)]
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj => ?_))
    rw [← sub_smul, map_smul, norm_smul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact hit j hj
  · rcases off j hj with h|h
    · rw [h,sub_self,map_zero]
    · rw [← sub_smul,map_smul,h,smul_zero]

variable (d : n.Data A B V)
include d

omit [DecidableEq ι] in
lemma Data.weight (h : Back n.full V u φ) (g : Seen n.full V n.P w x u R) (i) :
    ‖φ (n.G i x)‖ ≤ R*w i := by
  obtain ⟨ψ,b,k⟩ := d.test h i x
  exact k.trans (g b i)

lemma Data.changed (r : n.Rules) (s : n.SpeedAt w v) (h : Back n.full V u φ)
    (hr : 0 ≤ R) (g : Seen n.full V n.P w x u R) {i} (hi : i ∉ n.near)
    {a} (ha : n.allowed a) :
    ‖φ (n.mix (n.change i a) x - n.mix a x)‖ ≤ (v/2) * R * w i := by
  apply (testing _ _ _ _ (n.flips i) (fun j => 2 * R * (n.cost j * w j))
    (by intro j hj; exact Or.inl (if_neg hj)) (fun j hj => ?_)).trans
  · rw [← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left (s.2.2.2 i hi) hr]
  · have e : |n.change i a j - a j| ≤ 2 * n.cost j := by
      rw [change,if_pos hj,two_mul]
      exact (abs_sub _ _).trans (add_le_add (by rw [abs_neg]; exact ha j) (ha j))
    exact (mul_le_mul e (d.weight h g j) (norm_nonneg _) (mul_nonneg (by norm_num)
      (r.pos j))).trans (le_of_eq (by ring))

lemma Data.removed (r : n.Rules) (h : Back n.full V u φ)
    (g : Seen n.full V n.P w x u R) {a} (ha : n.allowed a) :
    ‖φ (n.mix (n.trimmed a) x - n.mix a x)‖ ≤ n.endCost w * R := by
  rw [endCost,Finset.sum_mul]
  apply testing
  · intro j hj
    exact Or.inl (if_neg hj)
  · intro j hj
    rw [trimmed, if_pos hj, zero_sub, abs_neg]
    exact (mul_le_mul (ha j) (d.weight h g j) (norm_nonneg _) (r.pos j)).trans
      (le_of_eq (by ring))

lemma Data.source_bound (r : n.Rules) (h : Back n.full V u φ)
    (hx : x ∈ A) {H : ℝ} (k : ∀ ⦃ψ⦄, Back n.full V u ψ → ∀ y ∈ A, ‖ψ y‖ ≤ H)
    {a} (ha : n.allowed a) : ‖φ (n.mix a x)‖ ≤ n.startCost * H := by
  have zero : n.mix (fun _ => 0) = 0 := by simp [mix]
  have off (j) (hj : j ∉ n.near) : φ (n.G j x) = 0 := by
    obtain ⟨ψ,_,q⟩ := d.test h j x
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply, d.quiet j hj x hx,
      sub_self,map_zero,norm_zero] at q
    exact norm_le_zero_iff.mp q
  have fix (j) : n.P j x ∈ A := d.seeds ((Path.start hx).pulse
    (show n.P j ∈ n.source.pulse from ⟨j,rfl⟩))
  have m := testing (n := n) x φ a (fun _ => 0) n.near (fun j => 2 * n.cost j * H)
    (fun j hj => Or.inr (off j hj))
  rw [zero, ContinuousLinearMap.zero_apply, sub_zero, ← Finset.sum_mul, ← Finset.mul_sum] at m
  apply m
  intro j hj
  obtain ⟨ψ,b,q⟩ := d.test h j x
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub] at q
  have e := q.trans ((norm_sub_le _ _).trans (add_le_add (k b _ (fix j)) (k b x hx)))
  rw [sub_zero]
  exact (mul_le_mul (ha j) e (norm_nonneg _) (r.pos j)).trans (le_of_eq (by ring))

end Network
end Gibbs.Recovery
