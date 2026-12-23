import LocalExpectations.Rules
import LocalExpectations.ProgramTools
import LocalExpectations.SitePositions

/-!
# Circuits for a query

* `Admissible lay` are the data of a run: a Hamiltonian, sites and a matrix, and a memory that holds them.
  The circuits are functions of these data.
* `Rules.exists_row`: for every set of sites of diameter at most `D` there are circuits for the means of all
  matrix units on these sites, in the branch with the label in the memory. The positions of the sites are
  fixed here. The interpreter chooses the row.
* `Rules.total` is the formula for the result of a query: the sum over the entries of the matrix of the
  observable, times the product of the means over the clusters of sites. By `Rules.norm_mean_sub_total_le`
  it is near the mean of the observable.
* `Rules.exists_final`: if the means for all clusters are stored in the memory (`Rules.Evaluated`), then
  there is a circuit for the result in the format of the machine. All numbers are fixed-point numbers with
  `Rules.outDigits` digits after the point.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations

open Source FixedPoint

/-- **The data of a run**: a Hamiltonian, sites and a matrix as in `Implementation.Correct`, and a memory
that holds them. -/
structure Admissible {L R k : ℕ} [NeZero L] {b : ℝ} {p : ℕ} (lay : Layout L R k (width b p)) where
  m : Mem
  H : Interaction L 2 R b
  x : Fin k → Site L
  A : Op (Fin k) 2
  empty : H.term ∅ = 0
  inj : Function.Injective x
  norm_le : ‖A‖ ≤ 2
  holds : Holds lay p 0 H x A m

/-! ### Real and imaginary parts of local computations -/

section Parts
variable {L : ℕ} {𝒳 : Bits L} {ρ : ℕ} {A P : ℝ} {m N : ℕ} {f : 𝒳.Cfg → ℂ}

theorem LocalSum.const_mul (hf : LocalSum 𝒳 ρ A P m N f) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    LocalSum 𝒳 ρ A P m N fun x => z * f x := by
  obtain ⟨c, F, h1, h2⟩ := hf
  refine ⟨fun i => z * c i, F, fun i => ?_, fun x => ?_⟩
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (h1 i)
  · change z * f x = ∑ i, z * c i * ∏ j, (F i j).fn x
    rw [h2, mul_sum]
    exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

/-- The real part and the imaginary part are real parts of local computations. -/
theorem LocalSum.exists_part (hf : LocalSum 𝒳 ρ A P m N f) (c : Bool) :
    ∃ g, LocalSum 𝒳 ρ A P m N g ∧ ∀ x, (g x).re = cpart c (f x) := by
  cases c
  · exact ⟨_, hf.const_mul (z := -Complex.I) (by simp), fun x => by simp [cpart]⟩
  · exact ⟨f, hf, fun x => rfl⟩

theorem cpart_div_ofReal (c : Bool) (z : ℂ) (r : ℝ) : cpart c (z / (r : ℂ)) = cpart c z / r := by
  cases c
  exacts [Complex.div_ofReal_im z r, Complex.div_ofReal_re z r]

end Parts

/-! ### Selection of integers -/

section Select
variable {X J : Type*} {S : Source X} {r s t w n : ℕ}

/-- **Selection** between two families of integers with absolute values below `2^w`. -/
theorem IntsSize.ite [Fintype J] {a a' : X → J → ℤ} {c : X → Bool} (hc : BitSize S r c) (ha : IntsSize S s a)
    (ha' : IntsSize S t a') (haw : ∀ x j, |a x j| < 2 ^ w) (haw' : ∀ x j, |a' x j| < 2 ^ w) :
    IntsSize S (r + s + t + Fintype.card J * (6 * w)) fun x j => if c x then a x j else a' x j := by
  classical
  have h1 : IntsSize S (r + (s + (t + Fintype.card J * (6 * w)))) fun x j =>
      if c x then a x j else a' x j := by
    refine hc.share fun S₁ h₁ hc' => HasSize.share (HasSize.mono_source ha h₁) fun S₂ h₂ hA =>
      HasSize.share (HasSize.mono_source ha' (le_trans' h₁ h₂)) fun S₃ h₃ hA' => ?_
    have h2 := HasSize.of_finset (S := S₃)
      (F := fun x (k : J × Bool × ℕ) => (ipart k.2.1 (if c x then a x k.1 else a' x k.1)).testBit k.2.2)
      (s := fun _ => 3) (univ ×ˢ (univ ×ˢ range w)) (fun k _ => ?_) fun k hk => ?_
    · refine HasSize.mono h2 (le_of_eq ?_)
      rw [sum_const, card_product, card_product, card_univ, card_univ, Fintype.card_bool, card_range,
          smul_eq_mul]
      ring
    · refine ((BitSize.of_mem (wire_subset (le_trans' h₂ h₃) hc')).ite ((HasSize.mono_source hA h₃).bit k)
        (hA'.bit k)).congr fun x => ?_
      beta_reduce
      by_cases h : c x = true
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
    · have h3 : w ≤ k.2.2 := by
        by_contra h
        exact hk (mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, mem_range.mpr (not_le.mp h)⟩⟩)
      have h4 : (fun x => (ipart k.2.1 (if c x then a x k.1 else a' x k.1)).testBit k.2.2) = fun _ => false :=
        funext fun x => by
          refine testBit_eq_false_of_lt (ipart_lt (w := w) ?_ _) h3
          split_ifs
          exacts [haw x k.1, haw' x k.1]
      rw [h4]
      exact S₃.const_mem_wire false
  exact HasSize.mono h1 (by omega)

/-- A stored number with `e` digits after the point, as an integer with `n ≥ e` digits after the point. -/
theorem IntSize.of_stored {N : X → ℕ} (hN : NatSize S s N) {e l : ℕ} (hl : ∀ x, N x < 2 ^ (l + 1)) :
    IntSize S (s + 14 * (l + 1)) fun x => 2 ^ (n - e) * ((N x : ℤ) - 2 ^ l) := by
  have h1 := IntSize.of_sub hN (NatSize.const S (2 ^ l)) (w := l + 1) hl
    fun _ => Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self l)
  refine (IntSize.mono h1 (by omega)).shiftLeft (n - e) |>.congr fun x => ?_
  push_cast
  rfl

theorem abs_stored_lt {N e l : ℕ} (hN : N < 2 ^ (l + 1)) (he : e ≤ n) :
    |(2 : ℤ) ^ (n - e) * ((N : ℤ) - 2 ^ l)| < 2 ^ (n + l + 1) := by
  have h1 : |(N : ℤ) - 2 ^ l| ≤ 2 ^ l := by
    have h2 : (N : ℤ) < 2 ^ (l + 1) := by exact_mod_cast hN
    rw [pow_succ] at h2
    rw [abs_le]
    constructor <;> omega
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ (n - e))]
  calc (2 : ℤ) ^ (n - e) * |(N : ℤ) - 2 ^ l| ≤ 2 ^ (n - e) * 2 ^ l :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 ^ (n - e + l) := (pow_add _ _ _).symm
    _ < 2 ^ (n + l + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)

theorem stored_div (N : ℕ) {e l : ℕ} (he : e ≤ n) :
    (((2 : ℤ) ^ (n - e) * ((N : ℤ) - 2 ^ l) : ℤ) : ℝ) / 2 ^ n = ((N : ℝ) - 2 ^ l) / 2 ^ e := by
  have h1 : (2 : ℝ) ^ n = 2 ^ (n - e) * 2 ^ e := by rw [← pow_add, Nat.sub_add_cancel he]
  push_cast
  rw [h1, mul_div_mul_left _ _ (by positivity)]

end Select

/-- A computation for the data `V`, for other data `V'` that contain them. -/
theorem HasSize.comap_memOf {V V' κ : Type*} {M : V → Mem} {N s : ℕ} {F : V → κ → Bool}
    (hF : HasSize (Source.memOf M N) s F) (π : V' → V) :
    HasSize (Source.memOf (fun e => M (π e)) N) s fun e => F (π e) :=
  hF.comap π (fun u hu => by
    rcases hu with ⟨a, ha, rfl⟩ | ⟨c, rfl⟩
    exacts [Or.inl ⟨a, ha, rfl⟩, Or.inr ⟨c, rfl⟩]) fun p hp => by
    obtain ⟨base, h1, h2⟩ := hp
    exact ⟨base, h1, by rw [h2]⟩

namespace Rules
variable {L R k : ℕ} [NeZero L] {b : ℝ} {p : ℕ} {Λ η : ℝ} {𝓡 : Rules L R k b p Λ η}
  {lay : Layout L R k (width b p)} {label : Fin 𝓡.d → ℕ} {N₀ N : ℕ}

/-- The input of the local computations for the data of a run. -/
def inputOf (𝓡 : Rules L R k b p Λ η) (label : Fin 𝓡.d → ℕ) (v : Admissible lay) : 𝓡.bits.Cfg :=
    𝓡.read lay label v.m

theorem inputOf_valid (v : Admissible lay) : 𝓡.inputOf label v ∈ 𝓡.valid :=
    InputShape.read_mem_valid v.empty v.holds

/-- The mean of an observable for the data of a run. -/
def meanOf (𝓡 : Rules L R k b p Λ η) (label : Fin 𝓡.d → ℕ) (v : Admissible lay) (O : Op (Site L) 2) : ℂ :=
  𝓡.branchMean 𝓡.measurement (𝓡.inputOf label v) O

/-- All input digits and all digits of the label are stored below `N₀`. -/
structure Below (𝓡 : Rules L R k b p Λ η) (lay : Layout L R k (width b p)) (label : Fin 𝓡.d → ℕ) (N₀ : ℕ) :
    Prop where
  entry : ∀ e i, lay.entry e i < N₀
  coord : ∀ c i, lay.coord c i < N₀
  label : ∀ f, label f < N₀

theorem Below.wire_fst (h : 𝓡.Below lay label N₀) (i : 𝓡.bits.I) :
    (fun v : Admissible lay => (𝓡.inputOf label v).1 i) ∈
        (Source.memOf (fun v : Admissible lay => v.m) N₀).wire := by
  rcases i with f | q
  · exact Or.inl ⟨label f, h.label f, rfl⟩
  · exact Or.inl ⟨_, h.entry (.inl q.1.1.1, q.1.1.2) q.1.2, rfl⟩

theorem Below.wire_snd (h : 𝓡.Below lay label N₀) (j : 𝓡.bits.J) :
    (fun v : Admissible lay => (𝓡.inputOf label v).2 j) ∈
        (Source.memOf (fun v : Admissible lay => v.m) N₀).wire :=
  Or.inl ⟨_, h.entry (.inl j.1.1.1, j.1.1.2) j.1.2, rfl⟩

/-- The coordinates of the sites are stored in the memory. -/
theorem Below.size_coord (h : 𝓡.Below lay label N₀) (j : Fin k) (c : Bool) :
    NatSize (Source.memOf (fun v : Admissible lay => v.m) N₀) 0 fun v => (coordOf c (v.x j)).val := by
  refine (NatSize.mem (fun v : Admissible lay => v.m) (l := List.ofFn (lay.coord (j, c))) fun a ha =>
      ?_).congr fun v => ?_
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ha
    exact h.coord _ i
  · cases c
    exacts [(v.holds.fst j).symm, (v.holds.snd j).symm]

/-- The names of the numbers for one set of sites: two words, and the real part (`true`) or the imaginary
part. -/
abbrev Part (k : ℕ) := (Fin k → Fin 2) × (Fin k → Fin 2) × Bool

/-- The matrix unit on the sites `x i`, `i ∈ g`. -/
def unitOn (g : Finset (Fin k)) (x : Fin k → Site L) (α β : Fin k → Fin 2) : Op (Site L) 2 :=
  matrixUnit (g.image x) (place g x α) (place g x β)

theorem norm_unitOn_le (g : Finset (Fin k)) (x : Fin k → Site L) (α β : Fin k → Fin 2) :
    ‖unitOn g x α β‖ ≤ 1 :=
  norm_matrixUnit_le _ _ _

theorem unitOn_congr {g : Finset (Fin k)} {x y : Fin k → Site L} (h : ∀ i ∈ g, y i = x i)
    (hx : Function.Injective x) (α β : Fin k → Fin 2) :
    unitOn g y α β = matrixUnit (g.image x) (place univ x α) (place univ x β) := by
  have h1 : g.image y = g.image x := image_congr fun i hi => h i hi
  have hy : Set.InjOn y g := fun i hi j hj hij => hx (by rw [← h i hi, ← h j hj, hij])
  rw [unitOn, h1]
  have key (α : Fin k → Fin 2) : ∀ z ∈ g.image x, place g y α z = place univ x α z := fun z hz => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    rw [place_apply hx.injOn α (mem_univ i), ← h i hi, place_apply hy α hi]
  exact matrixUnit_congr (key α) (key β)

/-- **One row of the table for the queries.** For a set of sites that is described by the bits `φ`, there
are circuits for the real and imaginary parts of the means of all matrix units, with an error of at most `η
+ 2^{-q}`. -/
theorem exists_row (h : 𝓡.Below lay label N₀) (hη : η ≤ 1) {o : ℕ} (φ : RowBit L k o → Bool) :
    ∃ n : Part k → Mem → ℕ, (∀ c, NatSize (Source.mem N₀) 𝓡.cost (n c)) ∧ (∀ c m, n c m < 2 ^ (𝓡.prec + 4)) ∧
      (DiamLE ((rowSet φ).image (rowSite 𝓡.D φ)) 𝓡.D → ∀ (v : Admissible lay) (c : Part k),
        |((n c v.m : ℝ) - 2 ^ (𝓡.prec + 3)) / 2 ^ 𝓡.prec -
          cpart c.2.2 (𝓡.meanOf label v (unitOn (rowSet φ) (rowSite 𝓡.D φ) c.1 c.2.1))| ≤
            η + 1 / 2 ^ 𝓡.q) := by
  by_cases hD : DiamLE ((rowSet φ).image (rowSite 𝓡.D φ)) 𝓡.D
  swap
  · exact ⟨fun _ _ => 0, fun _ => (NatSize.const _ 0).mono (Nat.zero_le _), fun _ _ => Nat.two_pow_pos _,
      fun h => absurd h hD⟩
  have hcard : #((rowSet φ).image (rowSite 𝓡.D φ)) ≤ k :=
    card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin k))
  have key (c : Part k) : ∃ n : Mem → ℕ, NatSize (Source.mem N₀) 𝓡.cost n ∧ (∀ m, n m < 2 ^ (𝓡.prec + 4)) ∧
      ∀ v : Admissible lay, |((n v.m : ℝ) - 2 ^ (𝓡.prec + 3)) / 2 ^ 𝓡.prec -
        cpart c.2.2 (𝓡.meanOf label v (unitOn (rowSet φ) (rowSite 𝓡.D φ) c.1 c.2.1))| ≤ η + 1 / 2 ^ 𝓡.q := by
    obtain ⟨num, den, hnum, hden, h1⟩ := 𝓡.rules.query _ hcard hD (place (rowSet φ) (rowSite 𝓡.D φ) c.1)
      (place (rowSet φ) (rowSite 𝓡.D φ) c.2.1)
    obtain ⟨g, hg, hg'⟩ := hnum.exists_part c.2.2
    -- the quotient is near the mean
    have h2 (v : Admissible lay) : |cpart c.2.2
        (𝓡.meanOf label v (unitOn (rowSet φ) (rowSite 𝓡.D φ) c.1 c.2.1)) -
        (g (𝓡.inputOf label v)).re / (den (𝓡.inputOf label v)).re| ≤ η := by
      have h3 := (h1 _ (inputOf_valid (label := label) v)).2
      rw [hg', ← cpart_div_ofReal, ← cpart_sub]
      exact (abs_cpart_le _ _).trans h3
    have h3 (v : Admissible lay) := (h1 _ (inputOf_valid (label := label) v)).1
    have h4 (v : Admissible lay) : |(g (𝓡.inputOf label v)).re| ≤ 2 ^ 2 * (den (𝓡.inputOf label v)).re := by
      have h5 := (abs_cpart_le c.2.2 _).trans ((norm_mean_le (inputOf_valid (label := label) v)
        (unitOn (rowSet φ) (rowSite 𝓡.D φ) c.1 c.2.1)).trans (norm_unitOn_le _ _ _ _))
      have h6 : 0 < (den (𝓡.inputOf label v)).re := by linarith [h3 v]
      have h7 := h2 v
      have h8 : |(g (𝓡.inputOf label v)).re / (den (𝓡.inputOf label v)).re| ≤ 2 ^ 2 := by
        have h9 := abs_sub_abs_le_abs_sub ((g (𝓡.inputOf label v)).re / (den (𝓡.inputOf label v)).re)
          (cpart c.2.2 (𝓡.meanOf label v (unitOn (rowSet φ) (rowSite 𝓡.D φ) c.1 c.2.1)))
        rw [abs_sub_comm] at h9
        have h10 : |cpart c.2.2 (𝓡.meanOf label v (unitOn (rowSet φ) (rowSite 𝓡.D φ) c.1 c.2.1))| ≤ 1 := h5
        linarith
      rwa [abs_div, abs_of_pos h6, div_le_iff₀ h6] at h8
    obtain ⟨n, h5, h6, h7⟩ := hg.exists_mean (k := 2) (p := 𝓡.q) hden 𝓡.sizes (ι :=
        𝓡.inputOf label) h.wire_fst h.wire_snd
      (fun v => by linarith [h3 v]) h4
    obtain ⟨n', h8, h9, h10⟩ := h5.extend_mem h6
    refine ⟨n', h8, h9, fun v => ?_⟩
    rw [h10]
    have h11 := h7 v
    have h12 := h2 v
    rw [abs_sub_comm] at h12
    calc _ ≤ _ := abs_sub_le _ ((g (𝓡.inputOf label v)).re / (den (𝓡.inputOf label v)).re) _
      _ ≤ 1 / 2 ^ 𝓡.q + η := add_le_add h11 h12
      _ = _ := add_comm _ _
  choose n h1 h2 h3 using key
  exact ⟨n, h1, h2, fun _ v c => h3 c v⟩

/-- The accuracy of the results of the local computations. -/
def eps (𝓡 : Rules L R k b p Λ η) : ℝ := η + 1 / 2 ^ 𝓡.q

theorem eps_pos (𝓡 : Rules L R k b p Λ η) : 0 < 𝓡.eps := by
  have := 𝓡.eta_pos
  rw [eps]
  positivity

/-- The mean of a matrix unit on a subset of the sites, for the data of a run. -/
def meanOn (𝓡 : Rules L R k b p Λ η) (label : Fin 𝓡.d → ℕ) (v : Admissible lay) (g : Finset (Fin k))
    (α β : Fin k → Fin 2) : ℂ :=
  𝓡.meanOf label v (matrixUnit (g.image v.x) (place univ v.x α) (place univ v.x β))

theorem norm_meanOn_le (v : Admissible lay) (g : Finset (Fin k)) (α β : Fin k → Fin 2) :
    ‖𝓡.meanOn label v g α β‖ ≤ 1 :=
  (norm_mean_le (inputOf_valid v) _).trans (norm_matrixUnit_le _ _ _)

/-- The data of a run, if the means for all clusters have been computed and stored. -/
structure Evaluated (𝓡 : Rules L R k b p Λ η) (lay : Layout L R k (width b p)) (label : Fin 𝓡.d → ℕ)
    (res : Finset (Fin k) → Part k → Fin (𝓡.prec + 4) → ℕ) where
  v : Admissible lay
  near : ∀ g, Cluster.Is (Cluster.near 𝓡.D v.x) g → ∀ c : Part k,
    |v.m.fixed 𝓡.prec (List.ofFn (res g c)) - cpart c.2.2 (𝓡.meanOn label v g c.1 c.2.1)| ≤ 𝓡.eps

open scoped Classical in
/-- A factor of the result: the mean for a cluster, and one for all other sets. -/
def factor (𝓡 : Rules L R k b p Λ η) (label : Fin 𝓡.d → ℕ) (v : Admissible lay) (g : Finset (Fin k))
    (α β : Fin k → Fin 2) : ℂ :=
  if Cluster.Is (Cluster.near 𝓡.D v.x) g then 𝓡.meanOn label v g α β else 1

theorem norm_factor_le (v : Admissible lay) (g : Finset (Fin k)) (α β : Fin k → Fin 2) :
    ‖𝓡.factor label v g α β‖ ≤ 1 := by
  rw [factor]
  split_ifs
  exacts [norm_meanOn_le v g α β, norm_one.le]

/-- **The formula for the result of a query.** -/
def total (𝓡 : Rules L R k b p Λ η) (label : Fin 𝓡.d → ℕ) (v : Admissible lay) : ℂ :=
  ∑ c : (Fin k → Fin 2) × (Fin k → Fin 2), v.A c.1 c.2 * ∏ g, 𝓡.factor label v g c.1 c.2

/-- The formula gives the mean of the observable up to a small error. -/
theorem norm_mean_sub_total_le (v : Admissible lay) :
    ‖𝓡.meanOf label v (observable v.x v.A) - 𝓡.total label v‖ ≤ 2 * 8 ^ k * η := by
  classical
  have hval := inputOf_valid (𝓡 := 𝓡) (label := label) v
  have hη := 𝓡.eta_pos
  have h1 : 𝓡.meanOf label v (observable v.x v.A) =
      ∑ c : (Fin k → Fin 2) × (Fin k → Fin 2), v.A c.1 c.2 * 𝓡.meanOn label v univ c.1 c.2 := by
    rw [observable_eq_sum v.inj, ← sum_product' (f := fun α β => v.A α β •
      matrixUnit (univ.image v.x) (place univ v.x α) (place univ v.x β)), univ_product_univ]
    exact mean_sum _ _ _
  have h2 (c : (Fin k → Fin 2) × (Fin k → Fin 2)) :
      ‖𝓡.meanOn label v univ c.1 c.2 - ∏ g, 𝓡.factor label v g c.1 c.2‖ ≤ 2 ^ k * η := by
    have h3 := Cluster.norm_mean_sub_prod_le (mean :=
        𝓡.meanOf label v) (mean_one hval) (norm_mean_le hval) hη.le
      (fun S T hST hd a b => 𝓡.rules.split S T hST hd a b _ hval) v.x (place univ v.x c.1)
          (place univ v.x c.2)
    rw [prod_filter] at h3
    exact h3
  rw [h1, total, ← sum_sub_distrib]
  have h4 (c : (Fin k → Fin 2) × (Fin k → Fin 2)) : ‖v.A c.1 c.2‖ ≤ 2 :=
      (Gibbs.entry_le_norm _ _ _).trans v.norm_le
  calc _ ≤ ∑ _c : (Fin k → Fin 2) × (Fin k → Fin 2), 2 * (2 ^ k * η) := by
        refine norm_sum_le_of_le _ fun c _ => ?_
        rw [← mul_sub, norm_mul]
        exact mul_le_mul (h4 c) (h2 c) (norm_nonneg _) (by norm_num)
    _ = 2 * 8 ^ k * η := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul]
        push_cast
        rw [show (8 : ℝ) = 2 * 2 * 2 by norm_num, mul_pow, mul_pow]
        ring

/-- The number of digits after the point in the result of a query. -/
def outDigits (𝓡 : Rules L R k b p Λ η) : ℕ := 𝓡.prec + width b p

theorem eps_ge (𝓡 : Rules L R k b p Λ η) : 1 / 2 ^ 𝓡.outDigits ≤ 𝓡.eps := by
  have h1 := 𝓡.eta_pos
  have h2 : (1 : ℝ) / 2 ^ 𝓡.outDigits ≤ 1 / 2 ^ 𝓡.q :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two
    (𝓡.q_le_prec.trans (Nat.le_add_right _ _)))
  rw [eps]
  linarith

/-- One factor of the result, as a fixed-point number. The bits `cl` tell which pairs of sites are close to
each other. -/
theorem size_factor {res : Finset (Fin k) → Part k → Fin (𝓡.prec + 4) → ℕ} (hres : ∀ g c i, res g c i < N)
    {S : Source (Evaluated 𝓡 lay label res)}
    (hS : Source.memOf (fun e : Evaluated 𝓡 lay label res => e.v.m) N ≤ S)
    (hcl : HasSize S 0 fun e : Evaluated 𝓡 lay label res => Cluster.near 𝓡.D e.v.x) (g : Finset (Fin k))
    (α β : Fin k → Fin 2) :
    FixSize S (3 * 2 ^ k ^ 2 + 52 * (𝓡.outDigits + 4)) 𝓡.outDigits (2 * 𝓡.eps)
      fun e => 𝓡.factor label e.v g α β := by
  classical
  have hn : 𝓡.prec ≤ 𝓡.outDigits := Nat.le_add_right _ _
  have hε := 𝓡.eps_pos
  -- the test for a cluster
  have h1 : BitSize S (3 * 2 ^ k ^ 2) fun e => decide (Cluster.Is (Cluster.near 𝓡.D e.v.x) g) := by
    have h2 := BitSize.table_finset (S := S) (univ : Finset (Fin k × Fin k))
      (u := fun e : Evaluated 𝓡 lay label res => Cluster.near 𝓡.D e.v.x) (fun q _ => hcl.mem_wire q)
      (fun c => decide (Cluster.Is c g)) fun c c' h => by rw [funext fun q => h q (mem_univ q)]
    rwa [card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at h2
  -- the stored numbers
  let val : Evaluated 𝓡 lay label res → Bool → ℕ := fun e c => e.v.m.nat (List.ofFn (res g (α, β, c)))
  have hlt (e) (c) : val e c < 2 ^ (𝓡.prec + 3 + 1) := nat_ofFn_lt _ _
  have h2 : IntsSize S (∑ _ : Bool, (0 + 14 * (𝓡.prec + 3 + 1))) fun e c =>
      2 ^ (𝓡.outDigits - 𝓡.prec) * ((val e c : ℤ) - 2 ^ (𝓡.prec + 3)) :=
    IntsSize.of_forall fun c => IntSize.of_stored (((NatSize.mem (fun e : Evaluated 𝓡 lay label res => e.v.m)
      fun a ha => by
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ha
        exact hres _ _ _).mono_source hS)) fun e => hlt e c
  have h3 : IntsSize S 0 fun (_ : Evaluated 𝓡 lay label res) (c : Bool) =>
      if c then (2 : ℤ) ^ 𝓡.outDigits else 0 :=
    HasSize.const S fun k : Bool × Bool × ℕ =>
        (ipart k.2.1 (if k.1 then (2 : ℤ) ^ 𝓡.outDigits else 0)).testBit k.2.2
  have h4 := IntsSize.ite (w := 𝓡.outDigits + (𝓡.prec + 3) + 1) h1 h2 h3
      (fun e c => abs_stored_lt (hlt e c) hn)
    fun e c => by
      split_ifs
      · rw [abs_of_nonneg (by positivity)]
        exact pow_lt_pow_right₀ (by norm_num) (by omega)
      · rw [abs_zero]; positivity
  refine ⟨_, IntsSize.mono h4 ?_, fun e => norm_le_of_cpart fun c => ?_⟩
  · rw [sum_const, card_univ, Fintype.card_bool, smul_eq_mul]
    omega
  · beta_reduce
    rw [cpart_sub, cpart_fixC, factor]
    by_cases hc : Cluster.Is (Cluster.near 𝓡.D e.v.x) g
    · rw [if_pos hc]
      simp only [hc, decide_true, if_true]
      rw [stored_div _ hn, abs_sub_comm]
      have h5 := e.near g hc (α, β, c)
      rw [Mem.fixed, List.length_ofFn] at h5
      exact h5
    · rw [if_neg hc]
      simp only [hc, decide_false, Bool.false_eq_true, if_false]
      have h5 : cpart c (1 : ℂ) - ((if c = true then (2 : ℤ) ^ 𝓡.outDigits else 0 : ℤ) : ℝ) / 2 ^
          𝓡.outDigits = 0 := by
        cases c
        · simp [cpart]
        · simp [cpart]
      rw [h5, abs_zero]
      exact hε.le

/-- Half of an entry of the matrix of the observable, exactly. -/
theorem size_entry {V : Type*} (π : V → Admissible lay) (hlay : ∀ e i, lay.entry e i < N) {S : Source V}
    (hS : Source.memOf (fun e => (π e).m) N ≤ S) (α β : Fin k → Fin 2) :
    FixSize S (28 * (𝓡.outDigits + 4)) 𝓡.outDigits 0 fun e => (π e).A α β / 2 := by
  have hw : width b p = p + ⌈b⌉₊ + 2 := rfl
  have hn : p + 1 ≤ 𝓡.outDigits := by rw [outDigits]; omega
  have hw' : width b p - 1 + 1 = width b p := by omega
  let ent : Bool → Entry L R k := fun c => (.inr (α, β), !c)
  let val : V → Bool → ℕ := fun e c => (π e).m.nat (List.ofFn (lay.entry (ent c)))
  have hlt (e) (c) : val e c < 2 ^ (width b p - 1 + 1) := by rw [hw']; exact nat_ofFn_lt _ _
  have h2 : IntsSize S (∑ _ : Bool, (0 + 14 * (width b p - 1 + 1))) fun e c =>
      2 ^ (𝓡.outDigits - (p + 1)) * ((val e c : ℤ) - 2 ^ (width b p - 1)) :=
    IntsSize.of_forall fun c => IntSize.of_stored (((NatSize.mem (fun e => (π e).m) fun a ha => by
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ha
        exact hlay _ _).mono_source hS)) fun e => hlt e c
  refine ⟨_, IntsSize.mono h2 ?_, fun e => (norm_le_of_cpart (r := 0) fun c => ?_).trans (by norm_num)⟩
  · rw [sum_const, card_univ, Fintype.card_bool, smul_eq_mul, outDigits]
    omega
  · have h3 := abs_nonpos_iff.mp ((π e).holds.entry (ent c))
    rw [Mem.fixed, List.length_ofFn] at h3
    have h4 : Entry.value (π e).H (π e).A (ent c) = cpart c ((π e).A α β) := by cases c <;> rfl
    rw [cpart_sub, cpart_fixC, stored_div _ hn]
    have h5 : cpart c ((π e).A α β / 2) = cpart c ((π e).A α β) / 2 := by
      have := cpart_div_ofReal c ((π e).A α β) 2
      push_cast at this
      exact this
    have h6 : ((val e c : ℝ) - 2 ^ (width b p - 1)) / 2 ^ (p + 1) = cpart c ((π e).A α β) / 2 := by
      rw [← h4, ← sub_eq_zero.mp h3, pow_succ, div_div]
    rw [h5, h6, sub_self, abs_zero]

/-- The number of gates for the last step of a query, with `X` the largest number of digits. -/
def finalCost (k X : ℕ) : ℕ :=
  (240 * k ^ 2 + 4 ^ k * (2 ^ k * (3 * 2 ^ k ^ 2 + 2752) + 2748) + 40) * X ^ 2

/-- **The last step of a query.** If the means for all clusters are stored in the memory, then there is a
circuit for the mean of the observable, in the format of the machine. -/
theorem exists_final (h : 𝓡.Below lay label N₀) (hN₀ : N₀ ≤ N)
    {res : Finset (Fin k) → Part k → Fin (𝓡.prec + 4) → ℕ} (hres : ∀ g c i, res g c i < N) {W : ℕ}
    (hW : 2 * L + 𝓡.D < 2 ^ W) (hW' : k * L < 2 ^ W) (hk : k < 2 ^ W) (hε : 64 * 8 ^ k * 𝓡.eps ≤ 1) :
    ∃ F : Evaluated 𝓡 lay label res → ℕ,
      NatSize (Source.memOf (fun e : Evaluated 𝓡 lay label res => e.v.m) N)
        (finalCost k (𝓡.outDigits + W + 2 * k + 4)) F ∧
      (∀ e, F e < 2 ^ (𝓡.outDigits + 2 * k + 3)) ∧
      ∀ e, |((F e : ℝ) - 2 ^ (𝓡.outDigits + 2 * k + 2)) / 2 ^ 𝓡.outDigits -
        (𝓡.meanOf label e.v (observable e.v.x e.v.A)).re| ≤ 64 * 8 ^ k * 𝓡.eps := by
  classical
  set n := 𝓡.outDigits with hn
  set X := n + W + 2 * k + 4 with hX
  set S := Source.memOf (fun e : Evaluated 𝓡 lay label res => e.v.m) N with hS
  have hε0 := 𝓡.eps_pos
  have h8 : (1 : ℝ) ≤ 8 ^ k := one_le_pow₀ (by norm_num)
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have h28 : (2 : ℝ) ^ k ≤ 8 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h2n : (1 : ℝ) / 2 ^ n ≤ 𝓡.eps := 𝓡.eps_ge
  -- the pairs of close sites
  have hx (j : Fin k) (c : Bool) : NatSize S 0 fun e : Evaluated 𝓡 lay label res =>
      (coordOf c (e.v.x j)).val :=
    HasSize.mono_source ((h.size_coord j c).comap_memOf fun e : Evaluated 𝓡 lay label res => e.v)
      (Source.memOf_mono _ hN₀)
  have hnear := size_near hx hW hW' hk
  -- one term of the sum
  set δ : ℝ := ((2 ^ k + 1 : ℕ) : ℝ) * (2 * (2 * 𝓡.eps) + 2 * (1 / 2 ^ n)) with hδ
  have hδ1 : δ ≤ 12 * 2 ^ k * 𝓡.eps := by
    rw [hδ]
    push_cast
    nlinarith
  have hδ2 : δ ≤ 1 := by
    refine hδ1.trans (le_trans ?_ hε)
    nlinarith
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  let Q : (Fin k → Fin 2) × (Fin k → Fin 2) → Evaluated 𝓡 lay label res → ℂ := fun c e =>
    (∏ g, 𝓡.factor label e.v g c.1 c.2) * (e.v.A c.1 c.2 / 2)
  have hQ1 (c) (e) : ‖Q c e‖ ≤ 1 := by
    have h3 : ‖∏ g, 𝓡.factor label e.v g c.1 c.2‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one (fun _ _ => norm_nonneg _) fun g _ => norm_factor_le e.v g c.1 c.2
    have h4 : ‖e.v.A c.1 c.2 / 2‖ ≤ 1 := by
      rw [norm_div, Complex.norm_ofNat, div_le_one (by norm_num)]
      exact (Gibbs.entry_le_norm _ _ _).trans e.v.norm_le
    rw [norm_mul]
    exact mul_le_one₀ h3 (norm_nonneg _) h4
  have hterm (S' : Source (Evaluated 𝓡 lay label res)) (hS' : S ≤ S')
      (hcl : HasSize S' 0 fun e : Evaluated 𝓡 lay label res => Cluster.near 𝓡.D e.v.x)
      (c : (Fin k → Fin 2) × (Fin k → Fin 2)) :
      FixSize S' (2 ^ k * (3 * 2 ^ k ^ 2 + 52 * (n + 4) + 2700 * (n + 3) ^ 2) +
          (28 * (n + 4) + 2700 * (n + 3) ^ 2)) n δ
        (Q c) := by
    let e' : Finset (Fin k) ≃ Fin (2 ^ k) :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_finset, Fintype.card_fin])
    let f : ℕ → Evaluated 𝓡 lay label res → ℂ := fun j e =>
      if hj : j < 2 ^ k then 𝓡.factor label e.v (e'.symm ⟨j, hj⟩) c.1 c.2 else e.v.A c.1 c.2 / 2
    let s : ℕ → ℕ := fun j => if j < 2 ^ k then 3 * 2 ^ k ^ 2 + 52 * (n + 4) else 28 * (n + 4)
    have h3 := FixSize.prod (S := S') (n := n) (δ := 2 * 𝓡.eps) (f := f) (s := s) (2 ^ k + 1) (fun j hj => by
      by_cases hj' : j < 2 ^ k
      · have h4 : f j = fun e => 𝓡.factor label e.v (e'.symm ⟨j, hj'⟩) c.1 c.2 := funext fun e => dif_pos hj'
        have h5 : s j = 3 * 2 ^ k ^ 2 + 52 * (n + 4) := if_pos hj'
        rw [h4, h5]
        exact size_factor hres hS' hcl _ _ _
      · have h4 : f j = fun e => e.v.A c.1 c.2 / 2 := funext fun e => dif_neg hj'
        have h5 : s j = 28 * (n + 4) := if_neg hj'
        rw [h4, h5]
        exact (size_entry (fun e : Evaluated 𝓡 lay label res => e.v) (fun e i => (h.entry e i).trans_le hN₀)
            hS'
          _ _).mono le_rfl (by positivity)) (by positivity) hδ2 (fun j _ e => by
      by_cases hj' : j < 2 ^ k
      · rw [show f j e = _ from dif_pos hj']
        exact norm_factor_le _ _ _ _
      · rw [show f j e = _ from dif_neg hj', norm_div, Complex.norm_ofNat, div_le_one (by norm_num)]
        exact (Gibbs.entry_le_norm _ _ _).trans e.v.norm_le)
    refine (h3.congr fun e => ?_).mono (le_of_eq ?_) le_rfl
    · have h6 : ∏ g, 𝓡.factor label e.v g c.1 c.2 = ∏ j : Fin (2 ^ k), f j e :=
        Fintype.prod_equiv e' _ _ fun g => by
          have h7 : f (e' g) e = 𝓡.factor label e.v (e'.symm ⟨e' g, (e' g).isLt⟩) c.1 c.2 :=
              dif_pos (e' g).isLt
          rw [h7, Fin.eta, Equiv.symm_apply_apply]
      have h8 : f (2 ^ k) e = e.v.A c.1 c.2 / 2 := dif_neg (lt_irrefl _)
      rw [Finset.prod_range_succ, h8, Finset.prod_range, ← h6]
    · have h6 : ∀ j ∈ range (2 ^ k), s j + 2700 * (n + 3) ^ 2 = 3 * 2 ^ k ^ 2 + 52 * (n + 4) +
        2700 * (n + 3) ^ 2 :=
        fun j hj => by rw [show s j = 3 * 2 ^ k ^ 2 + 52 * (n + 4) from if_pos (mem_range.mp hj)]
      have h7 : s (2 ^ k) = 28 * (n + 4) := if_neg (lt_irrefl _)
      rw [Finset.sum_range_succ, Finset.sum_congr rfl h6, sum_const, card_range, smul_eq_mul, h7]
  -- the sum
  have hcard : #(univ : Finset ((Fin k → Fin 2) × (Fin k → Fin 2))) = 4 ^ k := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← mul_pow]
    norm_num
  have hsum : FixSize S (k ^ 2 * (240 * W ^ 2) +
      (4 ^ k * (2 ^ k * (3 * 2 ^ k ^ 2 + 52 * (n + 4) + 2700 * (n + 3) ^ 2) +
      (28 * (n + 4) + 2700 * (n + 3) ^ 2)) + 2 * (4 ^ k * (10 * (n + 2 + (2 * k + 1))) +
          14 * (n + 2 + (2 * k + 1))))) n
      (2 ^ 1 * (4 ^ k * δ)) fun e => 𝓡.total label e.v := by
    have h3 : FixSize S (k ^ 2 * (240 * W ^ 2) +
        (4 ^ k * (2 ^ k * (3 * 2 ^ k ^ 2 + 52 * (n + 4) + 2700 * (n + 3) ^ 2) +
        (28 * (n + 4) + 2700 * (n + 3) ^ 2)) +
            2 * (4 ^ k * (10 * (n + 2 + (2 * k + 1))) + 14 * (n + 2 + (2 * k + 1))))) n
        (4 ^ k * δ) fun e => ∑ c, Q c e := by
      -- share the bits for the pairs of close sites
      have h4 : ∃ a : Evaluated 𝓡 lay label res → Bool → ℤ, IntsSize S (k ^ 2 * (240 * W ^ 2) +
          (4 ^ k * (2 ^ k * (3 * 2 ^ k ^ 2 + 52 * (n + 4) + 2700 * (n + 3) ^ 2) +
          (28 * (n + 4) + 2700 * (n + 3) ^ 2)) +
            2 * (4 ^ k * (10 * (n + 2 + (2 * k + 1))) + 14 * (n + 2 + (2 * k + 1))))) a ∧
          ∀ e, ‖∑ c, Q c e - fixC n (a e)‖ ≤ 4 ^ k * δ := by
        let T : Set (Evaluated 𝓡 lay label res → Bool) := Set.range fun q e => Cluster.near 𝓡.D e.v.x q
        have h5 := FixSize.sum (S := S.adjoin T)
          (v := 2 * k + 1) univ (fun c _ => hterm _ (le_adjoin _ _)
            (HasSize.of_mem fun q => subset_wire_adjoin S T ⟨q, rfl⟩) c) hδ2 (fun c _ e => hQ1 c e) (by
              rw [hcard, show 4 ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num]
              exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
        rw [sum_const, hcard, smul_eq_mul] at h5
        obtain ⟨a, ha, ha'⟩ := h5
        refine ⟨a, Computes.trans hnear ha, fun e => ?_⟩
        have := ha' e
        push_cast at this
        exact this
      exact h4
    refine (h3.two_pow_mul 1).congr fun e => ?_
    rw [total, pow_one, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    change _ = 2 * ((∏ g, 𝓡.factor label e.v g c.1 c.2) * (e.v.A c.1 c.2 / 2))
    ring
  have hδ3 : (2 : ℝ) ^ 1 * (4 ^ k * δ) ≤ 24 * 8 ^ k * 𝓡.eps := by
    have h3 : (8 : ℝ) ^ k = 4 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    have h4 : (0 : ℝ) ≤ 4 ^ k := by positivity
    rw [h3]
    nlinarith
  have htot (e : Evaluated 𝓡 lay label res) : ‖𝓡.total label e.v‖ ≤ 2 ^ (2 * k + 1) := by
    have h3 : 𝓡.total label e.v = 2 * ∑ c, Q c e := by
      rw [total, mul_sum]
      refine sum_congr rfl fun c _ => ?_
      change _ = 2 * ((∏ g, 𝓡.factor label e.v g c.1 c.2) * (e.v.A c.1 c.2 / 2))
      ring
    have h4 : ‖∑ c, Q c e‖ ≤ 4 ^ k := by
      refine (norm_sum_le_of_le _ fun c _ => hQ1 c e).trans (le_of_eq ?_)
      rw [sum_const, hcard, nsmul_eq_mul, mul_one]
      push_cast
      rfl
    rw [h3, norm_mul, Complex.norm_ofNat, pow_succ, pow_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h4.trans (le_of_eq (by norm_num))) (by norm_num)
  obtain ⟨F, hF1, hF2, hF3⟩ := hsum.re.exists_offset (e := 2 * k + 1) fun e => by
    have h3 := (Complex.abs_re_le_norm _).trans (htot e)
    have h4 : (2 : ℝ) ^ 1 * (4 ^ k * δ) ≤ 1 := hδ3.trans (le_trans (by nlinarith) hε)
    have h5 : (1 : ℝ) < 2 ^ (2 * k + 1) := one_lt_pow₀ (by norm_num) (by omega)
    rw [pow_succ 2 (2 * k + 1)]
    linarith
  refine ⟨F, hF1.mono ?_, fun e => ?_, fun e => ?_⟩
  · -- the number of gates
    have h3 : n + 4 ≤ X := by omega
    have h4 : W ≤ X := by omega
    have h5 : n + 2 + (2 * k + 1) ≤ X := by omega
    have h6 : 1 ≤ X := by omega
    have h7 : (n + 3) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h9 : W ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left h4 2
    have h10 : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) X
    have h11 : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ h6
    have h12 : 3 * 2 ^ k ^ 2 + 52 * (n + 4) + 2700 * (n + 3) ^ 2 ≤ (3 * 2 ^ k ^ 2 + 2752) * X ^ 2 := by
      have : 3 * 2 ^ k ^ 2 ≤ 3 * 2 ^ k ^ 2 * X ^ 2 := Nat.le_mul_of_pos_right _ h11
      linarith
    have h13 : 28 * (n + 4) + 2700 * (n + 3) ^ 2 ≤ 2728 * X ^ 2 := by linarith
    have h14 := Nat.mul_le_mul_left (4 ^ k) (Nat.add_le_add (Nat.mul_le_mul_left (2 ^ k) h12) h13)
    have h15 : 4 ^ k * (10 * (n + 2 + (2 * k + 1))) ≤ 4 ^ k * (10 * X ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h5.trans h10))
    have h16 := Nat.mul_le_mul_left (k ^ 2) (Nat.mul_le_mul_left 240 h9)
    rw [finalCost]
    calc _ ≤ k ^ 2 * (240 * X ^ 2) + (4 ^ k * (2 ^ k * ((3 * 2 ^ k ^ 2 + 2752) * X ^ 2) + 2728 * X ^ 2) +
          2 * (4 ^ k * (10 * X ^ 2) + 14 * X ^ 2)) + 12 * X ^ 2 := by
          have h17 : 12 * (n + (2 * k + 1) + 2) ≤ 12 * X ^ 2 := by omega
          have h18 : 14 * (n + 2 + (2 * k + 1)) ≤ 14 * X ^ 2 := by omega
          omega
      _ = _ := by ring
  · have := hF2 e
    rwa [show n + (2 * k + 1) + 2 = n + 2 * k + 3 by omega] at this
  · have h3 := hF3 e
    rw [show n + (2 * k + 1) + 1 = n + 2 * k + 2 by omega, abs_sub_comm] at h3
    have h4 := (Complex.abs_re_le_norm _).trans (norm_mean_sub_total_le (𝓡 := 𝓡) (label := label) e.v)
    rw [Complex.sub_re, abs_sub_comm] at h4
    have h5 : η ≤ 𝓡.eps := by
      rw [eps]
      exact le_add_of_nonneg_right (by positivity)
    calc _ ≤ _ := abs_sub_le _ (𝓡.total label e.v).re _
      _ ≤ 24 * 8 ^ k * 𝓡.eps + 2 * 8 ^ k * η := add_le_add (h3.trans hδ3) h4
      _ ≤ 64 * 8 ^ k * 𝓡.eps := by nlinarith

end Rules

end LocalExpectations
