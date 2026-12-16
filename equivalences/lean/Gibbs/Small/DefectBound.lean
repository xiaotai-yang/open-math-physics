import Gibbs.Small.Without

/-!
# The cost of replacing a single site

One factor counts the shells around each seed. A second summable kernel
counts all the possible locations of the seed relative to the tested site.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
variable {d R : ℕ} {J a W B : ℝ}

lemma split_sum_bound {E : Type*} [NormedAddCommGroup E] {Λ : Region d}
    (i : Λ) (F : Λ → Axis → E) (G : Axis → E)
    (b : Site d → ℝ) (f : ∀ x j, ‖F x j‖ ≤ b x.val) (g : ∀ j, ‖G j‖ ≤ b i.val) :
    ‖(∑ x ∈ (univ : Finset Λ).erase i, ∑ j, F x j) + ∑ j, G j‖ ≤
    3 * ∑ x ∈ Λ, b x := by
  have p (H : Axis → E) (c : ℝ) (k : ∀ j, ‖H j‖ ≤ c) : ‖∑ j, H j‖ ≤ 3*c :=
    (norm_sum_le _ _).trans ((sum_le_sum fun j _ => k j).trans (by simp [Axis]))
  rw [← sum_coe_sort Λ b, mul_sum, ← sum_erase_add _ _ (mem_univ i)]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
    (sum_le_sum fun x _ => p _ _ (f x))) (p _ _ g))

def SmallDefect (S : Sample d) (a : ℝ) :=
  ∀ {I : Region d} (h : I.Nonempty) (A : Op S.Space) (B : ℝ), 0 ≤ B →
    Localized a h B A → ∀ i ∈ S.sites,
    ‖defect (shift S.sampler CKG.rate) (S.rest i) (osc S.sites i) A‖ ≤
      CKG.rate/8 * B * decay a h i

lemma deviation_cost {S : Sample d} {I : Region d} (h : I.Nonempty)
    (A : Op S.Space) (hb : 0 ≤ B) (hw : 0 ≤ W)
    (p : ∀ (x : S.sites) (j : Axis),
      ‖S.deviation x j A‖ ≤ W * B * decay a h x.val ∧
      ∀ i ∈ S.sites, ‖defect (S.deviation x j) (S.deviation x j) (osc S.sites i) A‖ ≤
        4*W*B * decay a h i * decay a (singleton_nonempty i) x.val)
    (q : 12*W*J ≤ CKG.rate/8)
    (i : S.sites) (s : ∑ x ∈ S.sites, decay a (singleton_nonempty i.val) x ≤ J) :
    ‖defect (shift S.sampler CKG.rate) (S.rest i.val) (osc S.sites i.val) A‖ ≤
      CKG.rate/8 * B * decay a h i.val := by
  have hd := decay_pos a h i.val
  rw [S.defect_decomposition, map_sum]
  let f := fun x => 4 * W * B * decay a h i.val * decay a (singleton_nonempty i.val) x
  apply (split_sum_bound i _ _ f (fun x j => (p x j).2 _ i.property) ?_).trans
  · unfold f
    rw [← mul_sum]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s
      (show 0 ≤ 4 * W * B * decay a h i.val by positivity)) (by norm_num : (0:ℝ) ≤ 3)).trans
    exact (le_of_eq (by ring : 3 * (4 * W * B * decay a h i.val * J) =
      12 * W * J * B * decay a h i.val)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q hb) hd.le)
  · intro j
    apply (osc_norm _ i.property _).trans
    apply (mul_le_mul_of_nonneg_left (p i j).1 (by norm_num : (0:ℝ) ≤ 2)).trans
    unfold f
    rw [decay_self _ (singleton_nonempty i.val) (mem_singleton_self i.val), mul_one]
    linarith [show 0 ≤ W * B * decay a h i.val by positivity]


theorem small_defect (d R : ℕ) :
    ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧ ∀ S : Sample d, RangeOn S.sites S.D R →
      Incident S.sites S.D δ → SmallDefect S a := by
  obtain ⟨k⟩ := kinetics_exist d R zero_le_one
  let a := k.a/2
  have ha : 0 < a := half_pos k.a_pos
  have hz := k.devShell_pos
  obtain ⟨K,hK,b⟩ := linear_sum_shells d ha (show 4*a = 2*k.a by unfold a; ring)
  obtain ⟨J,hJ,j⟩ := decay_sum d ha
  let L := 12*K*k.devShell*J
  have hL : 0 < L := by unfold L; positivity
  let ε := min 1 (CKG.rate/8 / L)
  have hp : 0 < ε := lt_min zero_lt_one (by have := CKG.rate_pos; positivity)
  let W := K * (k.devShell * ε)
  have hw : 0 < W := by unfold W; positivity
  have q : 12*W*J ≤ CKG.rate/8 := by
    rw [show 12*W*J = ε * L by unfold W L; ring]
    exact (le_div_iff₀ hL).mp (min_le_right _ _)
  refine ⟨a,ε^2,ha,by positivity,?_⟩
  intro S hr hj I h A B hb p i hi
  have s : ∑ x ∈ S.sites, decay a (singleton_nonempty i) x ≤ J := by
    simpa only [card_singleton, Nat.cast_one, mul_one] using j (singleton_nonempty i) S.sites
  exact deviation_cost h A hb hw.le (fun x e =>
    b (mul_pos hz hp) (k.diff_shells S hr hj hp (min_le_left _ _) x e) hb p)
      q ⟨i,hi⟩ s

end Gibbs
