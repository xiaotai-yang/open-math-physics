import Gibbs.Open3.Packing
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # A measure estimate for the exceptional side fields -/
noncomputable section
open MeasureTheory
open Real Metric Filter Finset
open scoped Topology Classical ENNReal
namespace Gibbs.Open3.Interpolation
variable {f : ℂ → ℂ} {K Y B M D A L Γ δ x y : ℝ} {z : ℂ} {I : Finset ℝ} {n : ℕ}
variable {E : Set ℝ}

def Covers (δ : ℝ) (I : Finset ℝ) (E : Set ℝ) :=
  ∀ x ∈ E, ∃ y ∈ I, |x-y| ≤ δ

lemma cover_or_pack (E : Set ℝ) (p : 0 < δ) (n : ℕ) :
    ∃ I : Finset ℝ, (I: Set ℝ) ⊆ E ∧ Spaced δ I ∧ I.card ≤ n ∧
      (I.card = n ∨ Covers δ I E) := by
  induction n with
  | zero =>
    exact ⟨∅,by simp,fun _ h => (notMem_empty _ h).elim,le_rfl,Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨I,h,k,l,t⟩ := ih
    by_cases a : Covers δ I E
    · exact ⟨I,h,k,by omega,Or.inr a⟩
    have q := t.resolve_right a
    unfold Covers at a
    push Not at a
    obtain ⟨x,i,v⟩ := a
    have j : x ∉ I := fun m => by have := v x m; rw [sub_self,abs_zero] at this; linarith
    have u : (insert x I).card = n+1 := by rw [card_insert_of_notMem j,q]
    refine ⟨insert x I,?_,?_,u.le,Or.inl u⟩
    · intro y z
      rcases mem_insert.mp z with rfl|s
      · exact i
      exact h s
    intro r b s c d
    rcases mem_insert.mp b with rfl|bi <;> rcases mem_insert.mp c with rfl|ci
    · exact (d rfl).elim
    · exact (v _ ci).le
    · rw [abs_sub_comm];exact (v _ bi).le
    exact k _ bi _ ci d

lemma Covers.bound (h : Covers δ I E) (k : I.card ≤ n) :
    volume E ≤ ENNReal.ofReal (n*(2*δ)) := by
  let F := fun x : ℝ => Set.Icc (x-δ) (x+δ)
  have j : E ⊆ ⋃ x ∈ I, F x := by
    intro x t
    obtain ⟨y,i,u⟩ := h x t
    refine Set.mem_iUnion₂.mpr ⟨y,i,?_⟩
    have w := abs_le.mp u
    exact ⟨by linarith,by linarith⟩
  refine (measure_mono j).trans ((measure_biUnion_finset_le I F).trans ?_)
  have v (x : ℝ) : volume (F x) = ENNReal.ofReal (2*δ) := by
    rw [Real.volume_Icc,show x+δ-(x-δ) = 2*δ by ring]
  simp only [v,sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  exact mul_le_mul_left (by exact_mod_cast k : (I.card:ℝ≥0∞) ≤ n) _

lemma exceptional (k : 0 < K) (p : 0 < δ) (q : 4*K ≤ δ*D) (d : 1 ≤ D)
    (l : 1 ≤ L) (c : exp A * D^(count L) ≤ exp (Γ-L)/8)
    (h : ∀ z : ℂ, ‖z‖ ≤ 3*K → DifferentiableAt ℂ f z)
    (a : ∀ z : ℂ, ‖z‖ ≤ 3*K → ‖f z‖ ≤ exp (Γ+L)) (w : exp (Γ-L) ≤ ‖f K‖)
    (r : ∀ x ∈ E, |x| ≤ K/4) (b : ∀ x ∈ E, ‖f x‖ ≤ exp A) :
    volume E ≤ ENNReal.ofReal (count L*(2*δ)) := by
  obtain ⟨I,i,t,u,v⟩ := cover_or_pack E p (count L)
  have e := sparse k p q d l c h a w (fun x j => r x (i j)) (fun x j => b x (i j)) t
  exact (v.resolve_left e).bound u

theorem summable_exceptions {F : ℕ → Set ℝ} (p : 0 < M)
    (h : ∀ᶠ n in atTop, volume (F n) ≤ ENNReal.ofReal (M*exp (-n))) :
    ∀ᵐ x : ℝ, ∀ᶠ n in atTop, x ∉ F n := by
  obtain ⟨N,h⟩ := eventually_atTop.mp h
  let U (n : ℕ) := if N ≤ n then F n else ∅
  have e (n : ℕ) : volume (U n) ≤ ENNReal.ofReal (M*exp (-n)) := by
    by_cases t : N ≤ n
    · simpa only [U,if_pos t] using h n t
    simp [U,t]
  have a : Summable (fun n : ℕ => M*exp (-n)) := by
    have k := summable_geometric_of_lt_one (exp_pos (-1)).le (exp_lt_one_iff.mpr (by norm_num))
    simpa only [← exp_nat_mul,mul_neg,mul_one] using k.mul_left M
  have b : (∑' n, volume (U n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum e)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) a]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem b] with x j
  filter_upwards [j,eventually_ge_atTop N] with n k l
  simpa only [U,if_pos l] using k

end Gibbs.Open3.Interpolation
