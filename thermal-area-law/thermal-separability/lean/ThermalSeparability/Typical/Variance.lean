import ThermalSeparability.Typical.Window
import JointAreaLaws.Decode.Marginals

/-! Entropy typicality from a finite second-moment calculation. The
zero-probability letters never contribute. All estimates are for the
given state and require no bound on its smallest positive eigenvalue. -/
noncomputable section
namespace ThermalSeparability.Typical
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] {X Y : Op A} {ρ : State A}

abbrev many (m : ℕ) (ρ : State A) := Decode.ensemble (fun _ : Fin m => ρ)
def centered (ρ : State A) (i : A) := log (ρ.p i) + S ρ
def variance (ρ : State A) := ∑ i, ρ.p i * centered ρ i ^ 2

theorem center_sum (ρ : State A) : ∑ i, ρ.p i * centered ρ i = 0 := by
  simp only [centered,mul_add,sum_add_distrib,← Finset.sum_mul,ρ.sum,one_mul,S,State.negEntropy,
    add_neg_cancel]

theorem factor_sum {m : ℕ} (ρ : State A) (f : Fin m → A → ℝ) :
    (∑ x, (many m ρ).p x * ∏ k, f k (x k)) = ∏ k, ∑ a, ρ.p a * f k a := by
  simp only [many,Decode.ensemble,←prod_mul_distrib,Fintype.prod_sum]

theorem pair_sum {m : ℕ} (ρ : State A) (i j : Fin m) :
    (∑ x, (many m ρ).p x * (centered ρ (x i)*centered ρ (x j))) =
      if i=j then variance ρ else 0 := by
  let f := fun (k : Fin m) (x : A) =>
    (if k=i then centered ρ x else 1) * (if k=j then centered ρ x else 1)
  have he (x : Fin m → A) : ∏ k, f k (x k) = centered ρ (x i) * centered ρ (x j) := by
    unfold f;rw [prod_mul_distrib];simp
  have g := factor_sum ρ f
  simp only [he] at g
  rw [g]
  split
  · rename_i e
    subst j
    rw [←mul_prod_erase _ _ (mem_univ i),prod_eq_one (s:=univ.erase i) (fun k hk => ?_),mul_one]
    · simp [f,variance,sq]
    · simp [f,(mem_erase.mp hk).1,ρ.sum]
  · rename_i e
    apply prod_eq_zero (mem_univ i)
    simpa [f,e] using center_sum ρ

theorem variance_many (ρ : State A) (m : ℕ) :
    (∑ x, (many m ρ).p x * (∑ i, centered ρ (x i))^2) = m * variance ρ := by
  simp only [sq,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  have e (i : Fin m) :
      ∑ x, ∑ j, (many m ρ).p x * (centered ρ (x j) * centered ρ (x i)) = variance ρ := by
    rw [sum_comm]
    simp [pair_sum]
  simp only [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem sample_log {m : ℕ} {x : Fin m → A} (g : (many m ρ).p x ≠ 0) :
    log ((many m ρ).p x) + m*S ρ = ∑ i, centered ρ (x i) := by
  have h : ∀ i ∈ (univ : Finset (Fin m)), ρ.p (x i) ≠ 0 :=
    fun i hi k => g (prod_eq_zero hi k)
  simp only [many,Decode.ensemble,log_prod h,centered,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]

theorem band_loss {u s r : ℝ} (hu : 0 < u) (hr : 0 ≤ r) :
    (1-band (s-r) (s+r) u)*r^2 ≤ (log u + s)^2 := by
  unfold band
  split
  · simpa using sq_nonneg (log u + s)
  rename_i h
  rw [sub_zero,one_mul]
  apply sq_le_sq.mpr
  rw [abs_of_nonneg hr]
  by_contra! e
  rw [abs_lt] at e
  exact h ⟨(le_log_iff_exp_le hu).mp (by linarith),(log_le_iff_le_exp hu).mp (by linarith)⟩

def typicalMiss (m : ℕ) (δ : ℝ) (ρ : State A) :=
  miss (many m ρ) (m*(S ρ-δ)) (m*(S ρ+δ))

theorem chebyshev (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (ρ : State A) :
    typicalMiss m δ ρ * (m*δ)^2 ≤ m * variance ρ := by
  rw [←variance_many,typicalMiss,miss,Finset.sum_mul]
  refine sum_le_sum fun x _ => ?_
  by_cases h : (many m ρ).p x = 0
  · simp [h]
  rw [mul_assoc,←sample_log h,mul_sub,mul_add]
  have hp := lt_of_le_of_ne ((many m ρ).pos x) (Ne.symm h)
  exact mul_le_mul_of_nonneg_left (band_loss hp (by positivity)) hp.le

theorem many_miss (ρ : State A) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, typicalMiss m δ ρ ≤ ε := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (variance ρ / (δ^2*ε)))] with m hm he
  have hv : variance ρ ≤ m * (δ^2 * ε) := (div_le_iff₀ (by positivity)).mp he
  apply (mul_le_mul_iff_left₀ (show 0 < ((m:ℝ)*δ)^2 by positivity)).mp
  exact (chebyshev m hδ ρ).trans
    ((mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg m)).trans_eq (by ring))

theorem typical_window (ρ : State A) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ P, Window (many m ρ) (m*(S ρ-δ)) (m*(S ρ+δ)) ε P := by
  filter_upwards [many_miss ρ hδ hε] with m hm
  exact ⟨_,(window _ _ _).mono hm⟩

end ThermalSeparability.Typical
