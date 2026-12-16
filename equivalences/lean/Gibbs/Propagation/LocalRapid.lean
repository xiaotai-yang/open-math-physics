import Gibbs.Propagation.Theorem
import Gibbs.Propagation.WindowTime

/-!
# Local rapid mixing implies exponential boundary insensitivity

Both comparison states are run on the same small open cube. The original
cube can be much larger than the distance under consideration.
-/
noncomputable section
open Matrix Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs

variable {d : ℕ} {F : Family d} {S T : Sample d} {I : Region d} {r : ℕ}
  {A B t ε δ : ℝ}

lemma Window.tracks_to_mixed (w : Window S T I r) (p : w.Tracks t δ)
    (m : RapidAt T.sampler T.target T.size A B)
    (he : 0 < ε) (hu : ε < 1/2) (k : mixTime A B T.size ε ≤ t)
    (E : Exterior S.sites (hood S.sites I r)) (O : Op (Bits I)) :
    ‖E.value S.energy (localOp w.include_test O) - T.target.mean (localOp w.test_sub O)‖ ≤
      (δ+ε) * ‖O‖ := by
  obtain ⟨ρ,q⟩ := w.exists_input E
  have first := p E ρ q O
  rw [norm_sub_rev] at first
  have second := (m ε he hu t k ρ (localOp w.test_sub O)).trans
    (mul_le_mul_of_nonneg_left (localOp_norm w.test_sub O) he.le)
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (ρ.mean (w.orbit t O)) _).trans
    (add_le_add first second)

theorem Window.boundary (w : Window S T I r) (p : w.Tracks t δ)
    (m : RapidAt T.sampler T.target T.size A B)
    (he : 0 < ε) (hu : ε < 1/2) (k : mixTime A B T.size ε ≤ t) :
    InsensitiveAt S I w.include_test r (2*(δ+ε)) := by
  intro E O
  have h := w.tracks_to_mixed p m he hu k E O
  have u := w.tracks_to_mixed p m he hu k (Exterior.none _ _ 0) O
  rw [Exterior.none_value, norm_sub_rev] at u
  rw [mul_assoc, two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (T.target.mean (localOp w.test_sub O)) _).trans
    (add_le_add h u)

lemma boundary_of_large_radii {a N : ℕ} {K c : ℝ}
    (hk : 0 < K) (hc : 0 < c)
    (h : ∀ r ≥ N, BoundaryAt F a r (K*exp (-c*r))) :
    ∃ M b : ℝ, 0 < M ∧ 0 < b ∧ ∀ r : ℕ, BoundaryAt F a r (M*exp (-b*r)) := by
  let M := max K (2*exp (c*N))
  refine ⟨M,c,lt_of_lt_of_le hk (le_max_left _ _),hc,?_⟩
  intro r
  by_cases e : N ≤ r
  · exact (h r e).relax (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  intro S _ I i _ _
  apply (insensitive_two S I i r).relax le_rfl
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
  have k : (r:ℝ) < N := by exact_mod_cast (lt_of_not_ge e)
  rw [mul_assoc, ← exp_add]
  have v := one_le_exp_iff.mpr (show 0 ≤ c*N + -c*r by nlinarith)
  linarith

theorem boundary_of_rapid_restrictions (reg : Regular F) (m : Rapid (localize F)) :
    Boundary F := by
  obtain ⟨A,B,ha,hb,rapid⟩ := m
  obtain ⟨κ,C,c,hκ,hC,hc,prop⟩ := reg.propagates
  intro a
  obtain ⟨b,N,hb',time⟩ := window_time a d ha hb hκ
  obtain ⟨M,γ,hM,hγ,decay⟩ := window_error hc hb' hC a d
  refine boundary_of_large_radii (N := N) hM hγ ?_
  intro r hr S hs I i hn hd
  obtain ⟨Q,hq,u,f,z⟩ := S.cube.cover hn hd r
  let T := S.cut Q hq u
  have w : Window S T I r := ⟨u,rfl,i,f⟩
  obtain ⟨le,k⟩ := time r hr T.size z
  have step := w.boundary (prop S hs T I r w hn) (rapid T (cut_mem hs hq u))
    (exp_pos _) le k
  exact step.relax le_rfl (decay r I.card (small_card hd hn))

theorem local_rapid_boundary (reg : Regular F) (m : Rapid (localize F)) :
    Boundary (localize F) :=
  boundary_of_rapid_restrictions reg.localize (by rwa [localize_idem])

end Gibbs
