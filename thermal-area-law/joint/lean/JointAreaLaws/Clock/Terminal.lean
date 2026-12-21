import JointAreaLaws.Clock.Walk

/-! Read the final comparison or cross from carry to rest. We compare
only on the forward transfer domain; each reverse contribution is
accounted for by an injective change of variables. -/
noncomputable section
namespace JointAreaLaws.Clock
open Matrix Gibbs Finset Equiv Real Lower Tree
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {R : Type} [Fintype R] [DecidableEq R] {m n : ℕ} {q : ℝ}
  (hq : |q| ≤ 1) (e : Joint R m n) (v : Raw R m n → ℂ)

def flip (e : Joint R m n) : Perm (Raw R m n) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (swapAt e) (Equiv.refl _))

omit [Fintype R] in
theorem flip_val (z : Raw R m n) : flip e z = (z.1,swapAt e z.2.1,z.2.2) := rfl
theorem flip_bases {z} (h : z ∈ bases e) : flip e z ∈ bases e := by rw [mem_bases] at h ⊢;exact h

def scan (e : Joint R m n) := (bases e).filter fun z => openEdge (alphabet m) e z.2.1

def gateCost (e : Joint R m n) (v : Raw R m n → ℂ) (z) :=
  ‖v z - (drag e.2:ℂ) * v (flip e z)‖^2

theorem final_edge :
    ∑ z ∈ scan e, ‖sample e v (endStage m .carry) z -
      (drag e.2:ℂ)*sample e v (endStage m .rest) (flip e z)‖^2 ≤ paid hq e v := by
  have h := slice_step hq e v .finish (scan e) (filter_subset _ _)
    (fun z hz _ => guard_needed (mem_filter.mp hz).2)
  have he : (↑(Cmd.leftCoeff q (.finish : Cmd m)):ℂ) = 1 := by simp [Cmd.leftCoeff,Cmd.arm]
  simp only [he,one_mul] at h
  exact h

theorem scaled_triangle (x y a b d : ℂ) (hd : ‖d‖ ≤ 1) :
    ‖x - d*y‖^2 ≤ 3*(‖x-a‖^2 + ‖a-d*b‖^2 + ‖y-b‖^2) := by
  have ht : ‖d*b-d*y‖ ≤ ‖y-b‖ := by
    rw [← mul_sub,norm_mul,norm_sub_rev b]
    exact mul_le_of_le_one_left (norm_nonneg _) hd
  have hh : ‖x-d*y‖ ≤ ‖x-a‖ + ‖a-d*b‖ + ‖y-b‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub x a (d*y),norm_sub_le_norm_sub_add_norm_sub a (d*b) (d*y)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hh 2, sq_nonneg (‖x-a‖-‖a-d*b‖),
    sq_nonneg (‖x-a‖-‖y-b‖),sq_nonneg (‖a-d*b‖-‖y-b‖)]

theorem scan_pay :
    q^2 * ∑ z ∈ scan e,gateCost e v z ≤ 9*length m^2*paid hq e v := by
  let A := sample e v (endStage m .carry)
  let B := sample e v (endStage m .rest)
  let w := (q:ℂ) • v
  have hd : ‖(drag e.2:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,drag,Real.norm_of_nonneg (sqrt_nonneg _)]
    exact sqrt_le_one.mpr (ratio_le _)
  have ht (z) : q^2*gateCost e v z ≤ 3*(‖w z-A z‖^2 + ‖A z-(drag e.2:ℂ)*B (flip e z)‖^2 +
      ‖w (flip e z)-B (flip e z)‖^2) := by
    apply le_trans _ (scaled_triangle _ _ _ _ _ hd)
    have he : w z - (drag e.2:ℂ)*w (flip e z) =
        (q:ℂ)*(v z-(drag e.2:ℂ)*v (flip e z)) := by
      simp only [w,Pi.smul_apply,smul_eq_mul];ring
    rw [he,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs];exact le_rfl
  have h₁ : ∑ z ∈ scan e,‖w z-A z‖^2 ≤ length m^2*paid hq e v :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
      (walk_cost hq e v _)
  have h₂ : ∑ z ∈ scan e,‖w (flip e z)-B (flip e z)‖^2 ≤ length m^2*paid hq e v := by
    refine le_trans ?_ (walk_cost hq e v (endStage m .rest))
    exact Lower.Tape.sum_embed (flip e) (fun _ => sq_nonneg _)
      (fun _ h => flip_bases _ (mem_filter.mp h).1) (flip e).injective.injOn (fun _ _ => le_rfl)
  have hg : paid hq e v ≤ length m^2*paid hq e v :=
    le_mul_of_one_le_left (paid_nn _ _ _) (one_le_pow₀ (length_one _))
  rw [mul_sum]
  apply (sum_le_sum fun i _ => ht i).trans
  rw [← mul_sum,sum_add_distrib,sum_add_distrib]
  have h₃ : ∑ z ∈ scan e, ‖A z-(drag e.2:ℂ)*B (flip e z)‖^2 ≤ paid hq e v := final_edge hq e v
  linarith

theorem reject_pay :
    q^2 * (∑ z ∈ bases e with equalAt e z.2.1,‖v z‖^2) ≤ 5*length m^2*paid hq e v := by
  let S := (bases e).filter fun z => equalAt e z.2.1
  let C := S.filter fun z => z.2.2 e = clean m
  let B := S.filter fun z => z.2.2 e ≠ clean m
  let s := endStage m .compare
  have hc : C ⊆ bases e := (filter_subset _ _).trans (filter_subset _ _)
  have hb : B ⊆ bases e := (filter_subset _ _).trans (filter_subset _ _)
  have he : ∑ z ∈ C, ‖sample e v s z‖^2 ≤ paid hq e v := by
    apply slice_penalty hq e v C (showStage s) hc
    intro z hz
    have ht := (mem_bases.mp (hc hz)).2
    obtain ⟨hm,hw⟩ := mem_filter.mp hz
    have hh := (mem_filter.mp hm).2
    have hv := congrArg (fun p : Pair m => (p.2.2 (Fin.last m)).2) (fetch_time ht s z.2)
    refine ⟨.reject,?_,?_⟩
    · change (localTime z.1 e s e).1 _ = _
      rw [time_here];exact at_head _ _ _
    exact hv.trans ((program_test e z.2 hw).mpr hh)
  have hd : ∑ z ∈ B, ‖v z‖^2 ≤ paid hq e v := by
    have hh (z) (hz : z ∈ B) : bad e (encode R m n (splice e (idle m) z)) := by
      have ht := (mem_bases.mp (hb hz)).2
      refine idle_bad e (by exact splice_here e _ _) ?_
      have hu : (gauge (clear z.1 e) z.2).2 e = z.2.2 e :=
        congrArg (fun p : Pair m => p.2.2) (fetch_clear ht z.2)
      exact fun h => (mem_filter.mp hz).2 (hu.symm.trans h)
    refine le_trans (le_of_eq ?_) (slice_penalty hq e v B (idle m) hb hh)
    exact sum_congr rfl fun z hz => by rw [splice_back (hb hz)]
  have hu : ∑ z ∈ C, ‖(q:ℂ)*v z-sample e v s z‖^2 ≤ length m^2 * paid hq e v :=
    (sum_le_sum_of_subset_of_nonneg hc (fun _ _ _ => sq_nonneg _)).trans (walk_cost hq e v s)
  have ht : q^2 * ∑ z ∈ C, ‖v z‖^2 ≤ 2*(length m^2 * paid hq e v + paid hq e v) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hu he) (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun z _ => ?_
    have hx := Core.weighted_square ((q:ℂ)*v z) (sample e v s z) zero_le_one
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at hx
    linarith
  have hg : paid hq e v ≤ length m^2*paid hq e v :=
    le_mul_of_one_le_left (paid_nn _ _ _) (one_le_pow₀ (length_one _))
  have hy : q^2 ≤ 1 := by nlinarith [sq_abs q,abs_nonneg q]
  have hz : q^2*(∑ z ∈ B,‖v z‖^2) ≤ paid hq e v := by
    exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) hy).trans hd
  have hx : (∑ z ∈ C, ‖v z‖^2) + ∑ z ∈ B,‖v z‖^2 = ∑ z ∈ S,‖v z‖^2 :=
    sum_filter_add_sum_filter_not _ _ _
  change q^2 * ∑ z ∈ S,‖v z‖^2 ≤ _
  linarith [congrArg (fun t => q^2*t) hx]

end JointAreaLaws.Clock
