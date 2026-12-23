import GibbsDepth.MeshGeometry
import GibbsDepth.Trials

/-!
# The choice of all lengths of the mesh

The lengths of the disks and of the mesh are explicit functions of `y = 1 + b` and of the cell size `s`. They
are chosen in the order of Eq. (338), for one ring.

* `width`: the radius `w = ⌈Cw y (log s)²⌉` of an opening.
* `trialPrice`: the cost `v = Cv y w` of one trial, and `cand` the number `N` of candidates at a mark.
* `hmax = Ch s` for the largest half width of the bands along the ring.
* `spacing = 10^5 Ch s` between the candidates, and `markGap = u` between the marks.
* `endWidth = D₁ = u s^6` for the end regions of the designated lines, `margin = D = 10^6 D₁` between the ring
  and the boundary of the disk, and `ringRadius = r = 10^6 s D`.

`exists_lengths` collects the inequalities between them, for `log s ≥ C y`. `exists_log_ringRadius_le` is
the bound `log r = O(y² (log s)²)`, which is `O(y⁴)` if `log s = O(y)`. `exists_meshData` gives the mesh on
every torus whose side is at least a multiple of `r`. Its pitch lies between `1000 r` and `10^8 r`.
-/

noncomputable section
open Finset

namespace GibbsDepth

/-- The constants in the choice of the lengths: the exponent `a` for the number of marks and the accuracy of
the trials, the width `Ch s` of the bands, and the constants of the width of an opening and of the cost of a
trial. -/
structure LengthConsts where
  a : ℕ
  Ch : ℕ
  Cw : ℝ
  Cv : ℝ
  one_le_Ch : 1 ≤ Ch
  one_le_Cw : 1 ≤ Cw
  one_le_Cv : 1 ≤ Cv

namespace LengthConsts
variable (K : LengthConsts) (y : ℝ) (s : ℕ)

/-- The radius `w` of an opening. -/
def width : ℕ := ⌈K.Cw * y * Real.log s ^ 2⌉₊

/-- The cost `v` of one trial. -/
def trialPrice : ℝ := K.Cv * y * K.width y s

/-- The number `N` of candidates at a mark, Eq. (346). -/
def cand : ℕ := ⌈(4 * K.a + 4) * Real.log s * Real.exp ((trialCost K.a + 1) * K.trialPrice y s)⌉₊

/-- The distance `g` between two candidates. -/
def spacing : ℕ := 10 ^ 5 * (K.Ch * s)

/-- The minimal distance `u` between two marks. -/
def markGap : ℕ := 10 ^ 5 * (K.cand y s * K.spacing s)

/-- The half width `D₁` of the end regions of the designated lines. -/
def endWidth : ℕ := K.markGap y s * s ^ 6

/-- The distance `D` between the ring and the boundary of the disk. -/
def margin : ℕ := 10 ^ 6 * K.endWidth y s

/-- The radius `r` of the ring. -/
def ringRadius : ℕ := 10 ^ 6 * s * K.margin y s

/-- The inequalities between the lengths. -/
structure Good (r₀ : ℕ) : Prop where
  one_le_y : 1 ≤ y
  one_le_log : 1 ≤ Real.log s
  /-- The width of an opening without rounding. -/
  le_width : K.Cw * y * Real.log s ^ 2 ≤ K.width y s
  width_le : (K.width y s : ℝ) ≤ 2 * (K.Cw * y * Real.log s ^ 2)
  range_le : r₀ ≤ K.width y s
  width_le_s : K.width y s ≤ s
  one_le_width : 1 ≤ K.width y s
  log_le_price : Real.log s ≤ K.trialPrice y s
  le_cand : (4 * K.a + 4) * Real.log s * Real.exp ((trialCost K.a + 1) * K.trialPrice y s) ≤ K.cand y s
  cand_le : (K.cand y s : ℝ) ≤ Real.exp ((trialCost K.a + 2) * K.trialPrice y s)
  one_le_cand : 1 ≤ K.cand y s

variable {K y s}

theorem Good.one_lt_s {r₀ : ℕ} (h : K.Good y s r₀) : 1 < s := by
  by_contra hs
  have h1 : (s : ℝ) ≤ 1 := by exact_mod_cast not_lt.mp hs
  have := Real.log_nonpos (Nat.cast_nonneg s) h1
  linarith [h.one_le_log]

/-- **The candidates are separated.** The spacing `g` of the candidates is large compared with the openings,
the bands and the cells. -/
theorem Good.separated {r₀ : ℕ} (h : K.Good y s r₀) :
    10000 * (K.width y s + K.Ch * s + r₀ + s) ≤ K.spacing s := by
  have h1 := h.range_le
  have h2 := h.width_le_s
  have h3 : s ≤ K.Ch * s := Nat.le_mul_of_pos_left _ K.one_le_Ch
  unfold spacing
  omega

/-- **The inequalities hold for large cells**, `log s ≥ C y`, with a constant that depends only on the range and
on the constants `K`. -/
theorem exists_good (K : LengthConsts) (r₀ : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {y : ℝ} {s : ℕ}, 1 ≤ y → C * y ≤ Real.log s → K.Good y s r₀ := by
  have hw := K.one_le_Cw
  have hv := K.one_le_Cv
  have hC : 0 ≤ (r₀ : ℝ) + |trialThreshold r₀ K.a| := by positivity
  refine ⟨6 * K.Cw + r₀ + |trialThreshold r₀ K.a|, by linarith, fun {y s} hy hs => ?_⟩
  set x := Real.log s with hx
  have hr : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  have ht := abs_nonneg (trialThreshold r₀ K.a)
  have h1 : 6 * K.Cw * y ≤ x := le_trans (by nlinarith) hs
  have h2 : 6 * K.Cw + r₀ + |trialThreshold r₀ K.a| ≤ x := le_trans (le_mul_of_one_le_right (by positivity) hy) hs
  have hx1 : 1 ≤ x := by linarith
  have hs0 : (0 : ℝ) < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [hx, h, Nat.cast_zero, Real.log_zero] at hx1; linarith
    · exact_mod_cast h
  have hexp : Real.exp x = s := Real.exp_log hs0
  -- the width
  set z := K.Cw * y * x ^ 2 with hz
  have hz1 : x ≤ z := by
    have h3 : 1 ≤ K.Cw * y := one_le_mul_of_one_le_of_one_le hw hy
    nlinarith
  have hzc : z ≤ K.width y s := Nat.le_ceil _
  have hzc' : (K.width y s : ℝ) < z + 1 := Nat.ceil_lt_add_one (by positivity)
  have hzs : z + 1 ≤ s := by
    have h3 := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ x) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one, zero_add,
      Nat.cast_one, div_one, Nat.succ_eq_add_one, Nat.reduceAdd, mul_one] at h3
    norm_num at h3
    have h4 : z ≤ x ^ 3 / 6 := by
      rw [hz]
      nlinarith [sq_nonneg x]
    rw [← hexp]
    nlinarith
  have hprice : x ≤ K.trialPrice y s := by
    have h3 : 1 ≤ K.Cv * y := one_le_mul_of_one_le_of_one_le hv hy
    have h4 : (0 : ℝ) ≤ K.width y s := Nat.cast_nonneg _
    rw [trialPrice]
    nlinarith
  obtain ⟨N, hN, hN'⟩ := exists_trial_count (r₀ := r₀) (a := K.a) (s := s) (v := K.trialPrice y s)
    ((le_abs_self _).trans (by linarith)) hprice
  refine ⟨hy, hx1, hzc, by linarith, ?_, ?_, ?_, hprice, Nat.le_ceil _, ?_, ?_⟩
  · have h3 : (r₀ : ℝ) ≤ K.width y s := by linarith
    exact_mod_cast h3
  · have h3 : (K.width y s : ℝ) ≤ s := by linarith
    exact_mod_cast h3
  · have h3 : (1 : ℝ) ≤ K.width y s := by linarith
    exact_mod_cast h3
  · refine le_trans ?_ hN'
    exact Nat.cast_le.mpr (show K.cand y s ≤ N from Nat.ceil_le.mpr hN)
  · refine Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ?_).ne'
    positivity

/-- **The size of the ring**: `log r` is at most a multiple of `y² (log s)²`. -/
theorem exists_log_ringRadius_le (K : LengthConsts) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {y : ℝ} {s r₀ : ℕ},
    K.Good y s r₀ → 0 < K.ringRadius y s ∧
      Real.log (K.ringRadius y s) ≤ C * (y ^ 2 * Real.log s ^ 2) := by
  have hw := K.one_le_Cw
  have hv := K.one_le_Cv
  have ht := trialCost_nonneg K.a
  have hc : (1 : ℝ) ≤ K.Ch := by exact_mod_cast K.one_le_Ch
  have hc0 : 0 ≤ Real.log K.Ch := Real.log_nonneg hc
  refine ⟨22 * Real.log 10 + Real.log K.Ch + 8 + 2 * (trialCost K.a + 2) * K.Cv * K.Cw, by positivity,
    fun {y s r₀} h => ?_⟩
  have hs : 0 < s := zero_lt_one.trans h.one_lt_s
  have hN : 0 < K.cand y s := h.one_le_cand
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hN' : (0 : ℝ) < K.cand y s := by exact_mod_cast hN
  have hC : 0 < K.Ch := K.one_le_Ch
  have e : (K.ringRadius y s : ℝ) = 10 ^ 22 * K.Ch * (s : ℝ) ^ 8 * K.cand y s := by
    simp only [ringRadius, margin, endWidth, markGap, spacing]; push_cast; ring
  refine ⟨by unfold ringRadius margin endWidth markGap spacing; positivity, ?_⟩
  set x := Real.log s with hx
  have h1 : Real.log (K.cand y s) ≤ (trialCost K.a + 2) * K.trialPrice y s :=
    (Real.log_le_iff_le_exp hN').mpr h.cand_le
  have h2 : K.trialPrice y s ≤ K.Cv * y * (2 * (K.Cw * y * x ^ 2)) := by
    have := h.one_le_y
    rw [trialPrice]
    exact mul_le_mul_of_nonneg_left h.width_le (by positivity)
  have h3 : 1 ≤ y ^ 2 * x ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.one_le_y) (one_le_pow₀ h.one_le_log)
  have h4 : x ≤ y ^ 2 * x ^ 2 := by
    have h5 : 1 ≤ y ^ 2 := one_le_pow₀ h.one_le_y
    nlinarith [h.one_le_log, sq_nonneg x]
  have h10 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have hc1 : (0 : ℝ) < K.Ch := by linarith
  rw [e, Real.log_mul (by positivity) hN'.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hc1.ne', Real.log_pow, Real.log_pow]
  have h5 : (trialCost K.a + 2) * K.trialPrice y s ≤
      (trialCost K.a + 2) * (K.Cv * y * (2 * (K.Cw * y * x ^ 2))) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h6 : (trialCost K.a + 2) * (K.Cv * y * (2 * (K.Cw * y * x ^ 2))) =
      2 * (trialCost K.a + 2) * K.Cv * K.Cw * (y ^ 2 * x ^ 2) := by ring
  have h7 : 22 * Real.log 10 ≤ 22 * Real.log 10 * (y ^ 2 * x ^ 2) := le_mul_of_one_le_right (by positivity) h3
  have h8 : Real.log K.Ch ≤ Real.log K.Ch * (y ^ 2 * x ^ 2) := le_mul_of_one_le_right hc0 h3
  push_cast
  nlinarith

/-! ### The disks and the mesh -/

section Mesh
variable {L r₀ : ℕ} {G : Scales L r₀}

/-- **The lengths of the disks** for the cell size `s = G.s`. The torus is large, and the ratio of successive
lengths of the hierarchy is `10^4`. -/
def diskLengths (K : LengthConsts) (y : ℝ) (G : Scales L r₀) (h : K.Good y G.s r₀) (hM : G.M = 10000)
    (hL : 100 * K.ringRadius y G.s ≤ L) : DiskLengths G where
  r := K.ringRadius y G.s
  N := K.cand y G.s
  g := K.spacing G.s
  w := K.width y G.s
  hmax := K.Ch * G.s
  u := K.markGap y G.s
  s := G.s
  D₁ := K.endWidth y G.s
  D := K.margin y G.s
  one_le_N := h.one_le_cand
  one_le_w := h.one_le_width
  w_le := h.width_le_s.trans (Nat.le_mul_of_pos_left _ K.one_le_Ch)
  range_le := h.range_le
  scale_g := h.separated.trans (Nat.le_mul_of_pos_left _ h.one_le_cand)
  scale_u := by unfold markGap; exact Nat.mul_le_mul_right _ (by norm_num)
  scale_cell := by
    have h1 := G.side_lt (Nat.zero_le G.p)
    rw [G.len_zero, hM] at h1
    have h2 : 1 * K.spacing G.s ≤ K.cand y G.s * K.spacing G.s := Nat.mul_le_mul_right _ h.one_le_cand
    have h3 : G.s ≤ K.Ch * G.s := Nat.le_mul_of_pos_left _ K.one_le_Ch
    unfold markGap
    unfold spacing at h2 ⊢
    omega
  scale_D₁ := by
    have h1 : 10000 ≤ G.s ^ 6 := by
      have h2 := G.hs
      calc 10000 ≤ 1000 ^ 6 := by norm_num
        _ ≤ G.s ^ 6 := Nat.pow_le_pow_left (by omega) 6
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ h1
  scale_D := Nat.mul_le_mul_right _ (by norm_num)
  scale_r := by
    have h1 := G.s_pos
    have h2 : 10000 ≤ 10 ^ 6 * G.s := by omega
    exact Nat.mul_le_mul_right _ h2
  scale_L := hL

/-- **The candidates of the disks with these lengths are separated**, the condition `RingData.Separated`. -/
theorem disk_separated [NeZero L] (K : LengthConsts) {y : ℝ} {G : Scales L r₀} (h : K.Good y G.s r₀)
    (hM : G.M = 10000) (hL : 100 * K.ringRadius y G.s ≤ L) (c : Site L) (h₁ : G.IsEdge c.1)
    (h₂ : G.IsEdge c.2) : ((K.diskLengths y G h hM hL).disk c h₁ h₂).toRingData.Separated := h.separated

/-- One step of the hierarchy: the side of a tile grows at most by the factor `M`, up to rounding. -/
theorem side_succ_le_mul (G : Scales L r₀) {j : ℕ} (hj : j + 1 ≤ G.p) :
    G.side (j + 1) ≤ G.M * (G.side j + 1) := by
  have e : G.side j = G.side (j + 1) / G.M := by
    rw [Scales.side, Scales.side, G.num_succ hj, Nat.div_div_eq_div_mul]
  have h := Nat.lt_div_mul_add (a := G.side (j + 1)) G.M_pos
  rw [← e] at h
  calc G.side (j + 1) ≤ G.side j * G.M + G.M := h.le
    _ = _ := by ring

/-- **The level of the mesh.** There is a level whose tiles have a side between `1000 r` and `10^8 r`. -/
theorem exists_level (G : Scales L r₀) (hM : G.M = 10000) {r : ℕ} (hr : G.s ≤ r) (hL : 10 ^ 8 * r ≤ L) :
    ∃ j, j + 1 ≤ G.p ∧ 1000 * r ≤ G.side j ∧ G.side j ≤ 10 ^ 8 * r := by
  classical
  have hs := G.s_pos
  have hp : 1 ≤ G.p := by
    by_contra h
    have h1 := G.lt_L
    rw [show G.p = 0 by omega, zero_add, pow_one, hM] at h1
    omega
  -- the level below the top is large enough
  have htop : 1000 * r ≤ G.side (G.p - 1) := by
    have h1 := side_succ_le_mul G (j := G.p - 1) (by omega)
    rw [Nat.sub_add_cancel hp, G.side_top, hM] at h1
    omega
  have hex : ∃ j, 1000 * r ≤ G.side j := ⟨_, htop⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · have := Nat.find_min' hex htop
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · have h1 := G.side_lt (Nat.zero_le G.p)
      rw [G.len_zero, hM] at h1
      rw [h]
      omega
    · have h1 := Nat.find_min hex (Nat.sub_lt h one_pos)
      have h2 := Nat.find_min' hex htop
      have h3 := side_succ_le_mul G (j := Nat.find hex - 1) (by omega)
      rw [Nat.sub_add_cancel h, hM] at h3
      omega

/-- **The mesh for the cell size `s = G.s`.** Its disks have the lengths `diskLengths`, and its pitch lies
between `1000 r` and `10^8 r`. -/
theorem exists_meshData (K : LengthConsts) {y : ℝ} (G : Scales L r₀) (h : K.Good y G.s r₀) (hM : G.M = 10000)
    (hL : 10 ^ 8 * K.ringRadius y G.s ≤ L) : ∃ A : MeshData G,
      A.toDiskLengths = K.diskLengths y G h hM (le_trans (Nat.mul_le_mul_right _ (by norm_num)) hL) ∧
      1000 * K.ringRadius y G.s ≤ A.m ∧ A.m ≤ 10 ^ 8 * K.ringRadius y G.s := by
  have hr : G.s ≤ K.ringRadius y G.s := by
    have h1 := (K.diskLengths y G h hM (le_trans (Nat.mul_le_mul_right _ (by norm_num)) hL)).scales
    have h2 : 10000 * (K.width y G.s + K.Ch * G.s + r₀ + G.s) ≤ K.cand y G.s * K.spacing G.s := h1.2.2.1
    have h4 : 10000 * (K.cand y G.s * K.spacing G.s) ≤ K.markGap y G.s := h1.2.2.2.2.1
    have h5 : 10000 * K.markGap y G.s ≤ K.endWidth y G.s := h1.2.2.2.2.2.2.1
    have h6 : 10000 * K.endWidth y G.s ≤ K.margin y G.s := h1.2.2.2.2.2.2.2.1
    have h7 : 10000 * K.margin y G.s ≤ K.ringRadius y G.s := h1.2.2.2.2.2.2.2.2.1
    omega
  obtain ⟨j, h1, h2, h3⟩ := exists_level G hM hr hL
  exact ⟨{ toDiskLengths := K.diskLengths y G h hM (le_trans (Nat.mul_le_mul_right _ (by norm_num)) hL)
           im := j, im_lt := h1, scale_m := h2 }, rfl, h2, h3⟩

end Mesh

end LengthConsts

end GibbsDepth
