import ThermalSeparability.Hot.Deletion

/-! Keeping the support of the test separate from the support of the
newly inserted interactions preserves the factor 1/2 at the identity. -/
noncomputable section
namespace ThermalSeparability.Hot
open Matrix Finset Gibbs JointAreaLaws
open scoped Matrix.Norms.L2Operator

variable {D d r k : ℕ} {Λ : Box D d} {b w : ℝ} (H : Λ.Local r b)
  {S U : Λ.Region} {x : Λ.Point} {F : Test Λ}

theorem error (hsize : Few H k) (hk : 1 ≤ k) (hd : 4*(d:ℝ) ≤ w) (hb : 0 ≤ b)
    (hsmall : 4*k*w^k*b ≤ 1)
    (hx : x ∈ S)
    (ih : ∀ G : Test Λ, Valid (S.erase x) G → Invariant H (S.erase x) w G)
    (hF : Valid S F) (hu : U ⊆ S) (A : Op Λ.Config) (hA : Λ.Supported U A) :
    |F (A * E H S) - F (A * E H (S.erase x))| ≤
      (F (E H (S.erase x)) / 2 * w^U.card * ‖A‖) / 2 := by
  have hw : 1 ≤ w := by
    have : (1:ℝ) ≤ d := by exact_mod_cast Λ.size_pos
    linarith
  have hw' := zero_le_one.trans hw
  have hp := (ih _ (hF.drop hx)).pos
  let M := F (E H (S.erase x)) / 2 * w^U.card * ‖A‖
  have hm : 0 ≤ M := by unfold M; positivity
  let G := F.comp (LinearMap.mulLeft ℝ A)
  refine restore_bound H (G := G) (S := S) (x := x) hsize hk hw hb hsmall hm ?_
  intro m V hV hxV _ X hX
  change |F (A * (X * E H (S.erase x)))| ≤ _
  rw [← Matrix.mul_assoc]
  refine (slice_bound H hd hx ih hF (union_subset hu hV) (mem_union_right _ hxV)
    (A*X) ((hA.mono subset_union_left).mul (hX.mono subset_union_right))).trans ?_
  calc
    _ ≤ F (E H (S.erase x)) / 2 * w^(U.card+V.card) * (‖A‖*‖X‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (card_union_le _ _))
        (by positivity)) (norm_mul_le _ _) (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem ratio (hsize : Few H k) (hk : 1 ≤ k) (hd : 4*(d:ℝ) ≤ w) (hb : 0 ≤ b)
    (hsmall : 4*k*w^k*b ≤ 1)
    (hx : x ∈ S)
    (ih : ∀ G : Test Λ, Valid (S.erase x) G → Invariant H (S.erase x) w G)
    (hF : Valid S F) :
    3/4 * F (E H (S.erase x)) ≤ F (E H S) := by
  have h := error H hsize hk hd hb hsmall hx ih hF (empty_subset S) 1 (Box.Supported.one ∅)
  rw [one_mul, one_mul, card_empty,pow_zero,norm_one] at h
  linarith [(abs_le.mp h).1]

theorem induction_bound (hsize : Few H k) (hk : 1 ≤ k) (hd : 4*(d:ℝ) ≤ w) (hb : 0 ≤ b)
    (hsmall : 4*k*w^k*b ≤ 1) (S : Λ.Region) :
    ∀ F : Test Λ, Valid S F → Invariant H S w F := by
  have hw := le_trans (by positivity : (0:ℝ) ≤ 4*d) hd
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro F hF
    rcases S.eq_empty_or_nonempty with rfl|⟨t,ht⟩
    · exact start H w hF
    have hrec (x : Λ.Point) (hx : x ∈ S) :=
      ih (S.erase x) (erase_ssubset hx)
    have hratio (x : Λ.Point) (hx : x ∈ S) :=
      ratio H hsize hk hd hb hsmall hx (hrec x hx) hF
    have hp : 0 ≤ F (E H S) :=
      (mul_nonneg (by norm_num) (hrec t ht _ (hF.drop ht)).pos).trans (hratio t ht)
    refine ⟨hp, ?_⟩
    intro U hu A hA
    rcases U.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact at_empty H hF hp _ hA
    have he := error H hsize hk hd hb hsmall (hu hx) (hrec _ (hu hx)) hF hu A hA
    have hs := slice_bound H hd (hu hx) (hrec _ (hu hx)) hF hu hx A hA
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hratio x (hu hx)) (pow_nonneg hw U.card)) (norm_nonneg A)
    have h := abs_sub_abs_le_abs_sub (F (A * E H S)) (F (A * E H (S.erase x)))
    linarith

end ThermalSeparability.Hot
