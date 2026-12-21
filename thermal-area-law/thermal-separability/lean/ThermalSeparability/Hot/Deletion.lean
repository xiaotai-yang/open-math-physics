import ThermalSeparability.Hot.Witness
import ThermalSeparability.Hot.Series

/-!
# One-site deletion

The induction keeps positivity and a bound for local insertions together.
The estimate for the identity is sharper because the zeroth order term
does not pay the polarization cost.
-/
noncomputable section
namespace ThermalSeparability.Hot
open Matrix Finset Gibbs JointAreaLaws
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {D d r k : ℕ} {Λ : Box D d} {b w : ℝ} (H : Λ.Local r b)
  {S U : Λ.Region} {x : Λ.Point} {F : Test Λ}

structure Invariant (S : Λ.Region) (w : ℝ) (F : Test Λ) : Prop where
  pos : 0 ≤ F (E H S)
  pairing : ∀ U : Λ.Region, U ⊆ S → ∀ X : Op Λ.Config, Λ.Supported U X →
    |F (X * E H S)| ≤ F (E H S) * w^U.card * ‖X‖

theorem scalar_supported {A : Op Λ.Config} (ha : Λ.Supported ∅ A) :
    ∃ z : ℂ, A = z • (1 : Op Λ.Config) := by
  obtain ⟨Y,rfl⟩ := ha
  let i : Λ.Basis ∅ := fun _ => 0
  have e : Y = Y i i • (1 : Op (Λ.Basis ∅)) := by
    ext j l : 1
    rw [Subsingleton.elim j i,Subsingleton.elim l i]
    simp
  refine ⟨Y i i, ?_⟩
  change Λ.alg ∅ Y = _
  calc
    _ = Λ.alg ∅ (Y i i • (1 : Op (Λ.Basis ∅))) := congrArg (Λ.alg ∅) e
    _ = _ := by rw [map_smul, map_one]

theorem at_empty (hF : Valid S F) (hp : 0 ≤ F (E H S)) (A : Op Λ.Config)
    (ha : Λ.Supported ∅ A) :
    |F (A * E H S)| ≤ F (E H S) * w^(∅ : Λ.Region).card * ‖A‖ := by
  obtain ⟨z,rfl⟩ := scalar_supported ha
  rw [smul_mul_assoc, one_mul, hF.scalar (E_local H S) (E_hermitian H S), abs_mul,
    abs_of_nonneg hp, norm_smul, norm_one, mul_one,card_empty,pow_zero,mul_one,mul_comm]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) hp

theorem start (w : ℝ) (hF : Valid ∅ F) : Invariant H ∅ w F := by
  have hp : 0 ≤ F (E H ∅) := by
    obtain ⟨z,hz⟩ := scalar_supported (E_local H ∅)
    have hps : (E H ∅).PosSemidef := by
      let A := Energy.ofHermitian (-(K H ∅)) (K_hermitian H ∅).neg
      have hh := A.boltzmann
      have he : -A.mat = K H ∅ := congrArg Neg.neg (Energy.ofHermitian_mat _ _ : A.mat = -K H ∅) |>.trans (neg_neg (K H ∅))
      rw [he] at hh
      unfold E
      rw [← hh]
      exact A.gibbs.psd.smul (Complex.nonneg_iff.mpr ⟨A.Z_pos.le,rfl⟩)
    have h1 : 0 ≤ F 1 := by
      let c : Colors Λ := fun _ => (fun _ => 0,fun _ => 0,0)
      simpa only [partialWord_empty] using hF.pos c
    have hreal : 0 ≤ z.re := by
      let i : Λ.Config := fun _ => 0
      have h : 0 ≤ E H ∅ i i := hps.diag_nonneg
      rw [hz,Matrix.smul_apply,Matrix.one_apply,if_pos rfl,smul_eq_mul,mul_one] at h
      exact (Complex.nonneg_iff.mp h).1
    rw [hz,hF.scalar (Box.Supported.one ∅) isHermitian_one]
    exact mul_nonneg hreal h1
  refine ⟨hp, ?_⟩
  intro U hu X hX
  obtain rfl := subset_empty.mp hu
  exact at_empty H hF hp X hX

set_option maxHeartbeats 280000 in
/-- Local insertion estimate before restoring the interactions at x. -/
theorem slice_bound
    (hd : 4 * (d:ℝ) ≤ w) (hx : x ∈ S)
    (ih : ∀ G : Test Λ, Valid (S.erase x) G → Invariant H (S.erase x) w G)
    (hF : Valid S F) (hu : U ⊆ S) (hxu : x ∈ U) (X : Op Λ.Config) (hX : Λ.Supported U X) :
    |F (X * E H (S.erase x))| ≤ F (E H (S.erase x)) / 2 * w^U.card * ‖X‖ := by
  let Y := E H (S.erase x)
  have hw : 0 ≤ w := le_trans (by positivity : (0:ℝ) ≤ 4*d) hd
  have hpos : 0 ≤ F Y := (ih _ (hF.drop hx)).pos
  have hd' : (Fintype.card (Digit x) : ℝ) ≤ d := by
    exact_mod_cast (show Fintype.card (Digit x) ≤ d by
      simpa using Λ.basis_card {x})
  have hux : {x} ∪ U.erase x = U := by simp [hxu]
  obtain ⟨B, hB, hn, he⟩ := pair_blocks hX hux (disjoint_singleton_left.mpr (notMem_erase _ _))
  let f (a : Color x) := phase a.2.2 • (B a.1 a.2.1)
  have hsplit : X = ∑ a : Color x, tile x a * f a := by
    rw [he, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [← tiles_eq x i j, Finset.sum_mul]
    exact sum_congr rfl fun z _ => by dsimp [f]; rw [smul_mul_assoc, mul_smul_comm]
  conv_lhs => rw [hsplit, Finset.sum_mul,map_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ a : Color x, insertTile F x a Y * w^(U.erase x).card * ‖X‖ := by
      apply sum_le_sum
      intro a _
      have hi := ih _ (hF.tile hx a)
      rw [Matrix.mul_assoc]
      have hb : Λ.Supported (U.erase x) (f a) := (hB a.1 a.2.1).smul _
      change |insertTile F x a (f a * Y)| ≤ _
      refine (hi.pairing _ (erase_subset_erase x hu) (f a) hb).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hi.pos (pow_nonneg hw _))
      unfold f
      rw [norm_smul, norm_phase,one_mul]
      exact hn _ _
    _ = 2 * Fintype.card (Digit x) * F Y * w^(U.erase x).card * ‖X‖ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, sum_insertTile]
    _ ≤ _ := by
      conv_rhs => rw [← card_erase_add_one hxu,pow_succ]
      have hh : 2 * (Fintype.card (Digit x):ℝ) ≤ w/2 := by linarith
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg X)
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh hpos) (pow_nonneg hw (U.erase x).card)).trans ?_
      change _ ≤ F Y / 2 * _
      exact le_of_eq (by ring)

end ThermalSeparability.Hot
