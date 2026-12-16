import Gibbs.Static.Away

/-!
# The finite-radius stability estimate

Once a single radius works, perturbations need to be small only over its
buffer. The cost never involves the total volume of the system.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs

variable {d : ℕ} {F : Family d} {S : Sample d} {I : Region d} {i : I ⊆ S.sites}
  {r a R : ℕ} {δ ε J : ℝ}

lemma InsensitiveAt.compare (b : InsensitiveAt S I i r ε)
    (K H : Energy S.Space) (k : Away (hood S.sites I r) (K.mat - S.energy.mat))
    (u : ‖H.mat - K.mat‖ ≤ δ) (E : Exterior S.sites (hood S.sites I r)) (A : Op (Bits I)) :
    ‖E.value H (localOp i A) - S.target.mean (localOp i A)‖ ≤ (δ+ε)*‖A‖ := by
  rw [add_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (E.value K (localOp i A)) _).trans
  apply add_le_add _ (b.shift E K k A)
  rw [norm_sub_rev]
  exact (E.value_change K H _).trans
    (mul_le_mul u (localOp_norm i A) (norm_nonneg (localOp i A)) (le_trans (norm_nonneg _) u))

theorem InsensitiveAt.perturb (b : InsensitiveAt S I i r ε)
    {V : Interaction d} (hv : HermitianOn S.sites V) (hw : Incident S.sites V δ) :
    InsensitiveAt (S.change V hv) I i r (2 * (δ * (hood S.sites I r).card + ε)) := by
  obtain ⟨U,hu,off,k⟩ := split_perturbation hv hw (hood_sub (Λ := S.sites) (X := I) (r := r))
  let K := Energy.ofHermitian _ (S.energy.hermitian.add hu)
  have e : K.mat = S.energy.mat + U := Energy.ofHermitian_mat _ _
  have a : Away (hood S.sites I r) (K.mat - S.energy.mat) := by
    rw [e, add_sub_cancel_left]; exact off
  let H : Energy S.Space := (S.change V hv).energy
  have eH : H.mat = S.energy.mat + total S.sites V := S.change_energy V hv
  have x : ‖H.mat - K.mat‖ ≤ δ * (hood S.sites I r).card := by
    rw [eH, e, add_sub_add_left_eq_sub]
    exact k
  intro E A
  have y := b.compare K _ a x E A
  have z := b.compare K _ a x (Exterior.none _ _ 0) A
  rw [Exterior.none_value, norm_sub_rev] at z
  rw [mul_assoc, two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (S.target.mean (localOp i A)) _).trans
    (add_le_add y z)

def patchSize (d a r : ℕ) : ℕ := (2 * (r + a*r + r) + 1)^d

lemma patchSize_pos : 0 < patchSize d a r := by unfold patchSize; positivity

lemma patch_bound (hi : I ⊆ S.sites) (hn : I.Nonempty) (hs : Small I (a*r)) :
    (hood S.sites I r).card ≤ patchSize d a r :=
  small_card (small_hood hs _ _) (hn.mono (sub_hood hi))

theorem BoundaryAt.perturb (b : BoundaryAt F a r ε) (hd : 0 ≤ δ) :
    BoundaryAt (Gibbs.perturb F R δ) a r (2 * (δ * patchSize d a r + ε)) := by
  rintro T ⟨S,hS,V,hv,_,hw,rfl⟩ I i hn hs
  apply ((b S hS I i hn hs).perturb hv hw).relax le_rfl
  have u : ((hood S.sites I r).card : ℝ) ≤ patchSize d a r :=
    Nat.cast_le.mpr (patch_bound (S := S) i hn hs)
  linarith [mul_le_mul_of_nonneg_left u hd]

lemma Bounds.increase (h : Bounds F R J) {K : ℝ} (hu : J ≤ K) : Bounds F R K :=
  ⟨h.nonneg.trans hu,h.range,fun S hs x hx => (h.incident S hs x hx).trans hu⟩

/-- Conditional only on the radius theorem for enlarged local data. -/
theorem stable_complete_at_range {R' : ℕ} (h : Bounds F R J)
    (one : OneRadius d (max R R') (J+1)) (q : Qualitative F) :
    ∃ δ : ℝ, 0 < δ ∧ CompleteMLSI (perturb F R' δ) := by
  obtain ⟨a,r₀,ε,he,k⟩ := one
  obtain ⟨r,hr,b⟩ := q.witness a r₀ (show 0 < ε/4 by positivity)
  obtain ⟨α,ha,u⟩ := k r hr
  let N : ℝ := patchSize d a r
  have hp : 0 < N := Nat.cast_pos.mpr patchSize_pos
  let η := min 1 (ε/(4*N))
  have p : 0 < η := by unfold η; positivity
  have t : η*(4*N) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have c : BoundaryAt (perturb F R' η) a r ε := by
    apply (b.perturb p.le).relax
    change 2 * (η * N + ε/4) ≤ ε
    linarith
  have d' : Bounds (perturb F R' η) (max R R') (J+1) :=
    (h.perturb p.le).increase (add_le_add_right (min_le_left _ _) _)
  exact ⟨η,p,α,ha,fun S hs => u S (d'.range S hs) (d'.incident S hs)
    (c.weaken (Set.singleton_subset_iff.mpr hs))⟩

theorem stable_from_qualitative (h : Regular F)
    (one : ∀ R J, 0 ≤ J → OneRadius d R J) (q : Qualitative F) : Stable F := by
  obtain ⟨R,J,b⟩ := h
  intro R'
  obtain ⟨δ,hδ,m⟩ := stable_complete_at_range (R' := R') b
    (one _ _ (by linarith [b.nonneg])) q
  exact ⟨δ,hδ,m.ordinary⟩

end Gibbs
