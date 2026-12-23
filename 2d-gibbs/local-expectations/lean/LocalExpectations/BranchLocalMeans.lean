import LocalExpectations.AssemblyNumbers
import LocalExpectations.LocalNumbers
import LocalExpectations.LocalRulesProof

/-!
# All local means in the branches of the measurement are local computations

This file puts the parts of Section 7 together for the actual measurement. The result is
`exists_branch_localMeans`: in every branch of the measurement, and for every set `X` of few spins, the means
of the operators on `X` are local computations (`LocalMeans`). It holds for all numbers that satisfy the
inequalities `LocalNumbers.Fits`. The long gates enter as the hypothesis `LongGateWords`.

**The proof.**
1. The vector of a branch is prepared by the list `branchOps`, up to a number
  (`PassFamily.exists_asVector_pattern`).
2. The gates of the list are families of gates: the thermal gates by `exists_longFams` and
  `exists_correctionFams`, and the gates of the pattern by `PassFamily.exists_branchTables`.
3. These families satisfy the hypotheses of the theorem on branch means, and the last stages can be omitted
   (`exists_branchGates_ops`).
4. So `exists_branchMean` applies. `BranchLocalMeans.localMeans_branchVec` checks its numerical conditions.

**Counting.** The error of the distant gates contains the number of all gates, and the normal form needs the
number of the gates near `X`.
* `BranchLocalMeans.length_lengthLayers_le`, `BranchLocalMeans.length_cellLayers_le`,
  `BranchLocalMeans.length_slotLayers_le`: every layer has at most `3 (p + 1) L²` gates.
* `BranchLocalMeans.length_near_le`: near `X` there are few gates, because in one layer every site lies in few
  of the sets of sites.
* `BranchLocalMeans.sizes_of_lists`: the numbers of layers and the sum of the diameters.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations
open BranchVector InputShape

/-! ### Letters with weaker bounds -/

section Letters
variable {L : ℕ} {W : Type*} [Fintype W] [DecidableEq W] {𝒳 : Bits L} {pos : W → Site L} {q ρ ρ' : ℕ}
  {A A' Λ μ P M δ : ℝ}

/-- A letter with weaker bounds. -/
def Letter.weaken (a : Letter 𝒳 pos q ρ A) (hρ : ρ ≤ ρ') (hA : A ≤ A') : Letter 𝒳 pos q ρ' A' where
  op := a.op
  patch := a.patch
  diam := a.diam.mono hρ
  supp := a.supp
  loc := a.loc
  norm_le := a.norm_le
  digits u := (a.digits u).trans hA

/-- Word sums with weaker bounds for the letters. -/
theorem NearWords.weaken {f : 𝒳.Cfg → Op W q} (h : NearWords 𝒳 pos ρ A Λ μ P M δ f) (hρ : ρ ≤ ρ')
    (hA : A ≤ A') : NearWords 𝒳 pos ρ' A' Λ μ P M δ f := by
  obtain ⟨g, ⟨m, c, w, h1, h2, h3⟩, h4⟩ := h
  refine ⟨g, ⟨m, c, fun i => (w i).map fun a => a.weaken hρ hA, ?_, ?_, fun x => ?_⟩, h4⟩
  · simpa only [List.length_map] using h1
  · simpa only [List.length_map] using h2
  · rw [h3 x]
    refine sum_congr rfl fun i _ => ?_
    rw [Letter.prod, Letter.prod, List.map_map]
    rfl

end Letters

/-! ### The number of gates in one layer -/

namespace BranchLocalMeans

section Counts
variable {E : Type*} {s : ℕ}

theorem length_flatten_le {Ls : List (List E)} (h : ∀ l ∈ Ls, l.length ≤ s) :
    Ls.flatten.length ≤ Ls.length * s := by
  rw [List.length_flatten]
  have h1 := List.sum_le_card_nsmul (Ls.map List.length) s fun a ha => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha; exact h l hl
  rwa [List.length_map, smul_eq_mul] at h1

theorem length_stagePart_le {len : ℕ → ℕ} {T : ℕ → List (List E)} {a n N : ℕ}
    (h : ∀ j, a ≤ j → j < n → (T j).length ≤ N) : (stagePart len T a n).length ≤ N * (n - a) := by
  induction n with
  | zero => simp [stagePart]
  | succ n ih =>
    rw [stagePart]
    split_ifs with h1
    · have h2 := ih fun j h3 h4 => h j h3 (h4.trans (Nat.lt_succ_self n))
      have h3 := h n h1 (Nat.lt_succ_self n)
      rw [List.length_append, List.length_map, show n + 1 - a = (n - a) + 1 by omega, Nat.mul_succ]
      omega
    · simp

variable {L : ℕ} [NeZero L] {q r₀ : ℕ} {b b' : ℝ} (G : Scales L r₀)

/-- The blocks of one height: their number is at most the number of levels times the number of tiles. -/
theorem length_blocksAt_le (l : List (Finset (Site L))) (i : ℕ) (f : ℕ × (ℕ × ℕ) → ℕ) (a : ℕ) :
    (Restoration.blocksAt l (G.block i) f a).length ≤ (G.p + 1) * L ^ 2 := by
  have h1 : (Restoration.blocksAt l (G.block i) f a).length ≤ (l.map (G.block i)).dedup.length :=
    (List.filter_sublist).length_le
  refine h1.trans ?_
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  have h2 : (l.map (G.block i)).dedup.toFinset ⊆ range (G.p + 1) ×ˢ tileIndices (G.num i) := fun k hk => by
    obtain ⟨Z, -, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp (List.mem_toFinset.mp hk))
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (G.lev_le_top Z)), tileIdx_mem (G.num_pos i) _⟩
  refine (card_le_card h2).trans ?_
  rw [card_product, card_range, card_tileIndices]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (G.num_le i) 2)

theorem length_adjLayers {l : List (Gate (Site L) q)} {ls : List (List (Gate (Site L) q))}
    (h : ∀ l ∈ ls, l.length ≤ s) (hl : l ∈ Restoration.adjLayers ls) : l.length ≤ s := by
  rw [Restoration.adjLayers, List.mem_reverse] at hl
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  rw [List.length_reverse, List.length_map]; exact h l' hl'

/-- The gates of `lengthLayers`. -/
theorem length_lengthLayers_le (H : Interaction L q r₀ b) (j : ℕ) :
    (G.lengthLayers H j).length ≤ 256 ∧ ∀ l ∈ G.lengthLayers H j, l.length ≤ (G.p + 1) * L ^ 2 := by
  refine ⟨(G.layered_lengthLayers H j).1, fun l hl => ?_⟩
  rw [Scales.lengthLayers] at hl
  split_ifs at hl with hj
  · refine length_adjLayers (fun l' hl' => ?_) hl
    rw [Scales.corrLayers, Restoration.blockLayers] at hl'
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hl'
    rw [List.length_map]; exact length_blocksAt_le G _ _ _ _
  · simp at hl

/-- The gates of `physLayers`. -/
theorem length_physLayers_le (H : Interaction L q r₀ b) :
    (G.physLayers H 0).length ≤ 256 ∧ ∀ l ∈ G.physLayers H 0, l.length ≤ (G.p + 1) * L ^ 2 := by
  refine ⟨(G.layered_physLayers H 0).1, fun l hl => ?_⟩
  rw [Scales.physLayers] at hl
  refine length_adjLayers (fun l' hl' => ?_) hl
  rw [Scales.zoneLayers, Restoration.blockLayers] at hl'
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hl'
  rw [List.length_map]; exact length_blocksAt_le G _ _ _ _

theorem length_changeLayers_le [NeZero q] {n : ℕ} (P : List (Gate (Site L) q))
    (ls ls' : List (List (Gate (Site L) q))) : ∀ l ∈ changeLayers n P ls ls', l.length ≤ n ^ 2 := by
  induction ls generalizing P ls' with
  | nil => intro l hl; cases ls' <;> simp [changeLayers] at hl
  | cons m ls ih =>
    intro l hl
    cases ls' with
    | nil => simp [changeLayers] at hl
    | cons m' ls' =>
      rw [changeLayers] at hl
      rcases List.mem_append.mp hl with hl | hl
      · rw [tileLayers, colorLayers] at hl
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hl
        rw [List.length_map, length_toList, ← card_tileIndices n]
        exact card_le_card (filter_subset _ _)
      · exact ih _ _ l hl

/-- The gates of the rounding layers and of the physical layers. -/
theorem length_cellLayers_le [NeZero q] (H : Interaction L q r₀ b) (H' : Interaction L q r₀ b') :
    (roundingLayers G H H' ++ G.physLayers H' 0).length ≤ 6416 ∧
      ∀ l ∈ roundingLayers G H H' ++ G.physLayers H' 0, l.length ≤ (G.p + 1) * L ^ 2 := by
  refine ⟨?_, fun l hl => ?_⟩
  · have h1 := (length_physLayers_le G H').1
    rw [List.length_append, length_roundingLayers]; omega
  · rcases List.mem_append.mp hl with hl | hl
    · refine (length_changeLayers_le _ _ _ l hl).trans ((Nat.pow_le_pow_left (G.num_le 1) 2).trans ?_)
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    · exact (length_physLayers_le G H').2 l hl

end Counts

/-! ### The number of gates near a set -/

section Near
variable {L : ℕ} [NeZero L] {W : Type*} [Fintype W] [DecidableEq W] {pos : W → Site L} {N₀ : ℕ}

theorem card_distNbhd_posDist_le (hpos : ∀ x, #{v | pos v = x} ≤ N₀) (X : Finset W) (r : ℕ) :
    #(distNbhd (posDist pos) X r) ≤ #X * (4 * N₀ * (1 + r) ^ 2) := by
  have h1 : distNbhd (posDist pos) X r ⊆ X.biUnion fun x => distBall (posDist pos) x r := fun y hy => by
    obtain ⟨x, hx, h⟩ := mem_distNbhd.mp hy
    exact mem_biUnion.mpr ⟨x, hx, mem_distBall.mpr h⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  exact sum_le_card_nsmul _ _ _ fun x _ => card_distBall_posDist_le hpos x r

/-- **The number of gates near a set.** In every layer a register lies in at most `m₀` of the regions. -/
theorem length_near_le {ι : Type*} {reg : ι → Finset W} (hpos : ∀ x, #{v | pos v = x} ≤ N₀)
    {Ls : List (ℕ × List ι)} {m₀ : ℕ} (hm : ∀ p ∈ Ls, ∀ y : W, (p.2.filter fun i => y ∈ reg i).length ≤ m₀)
    (X : Finset W) (R : ℕ) : (allOf (nearLayers (posDist pos) reg X R Ls)).length ≤
      Ls.length * (m₀ * (#X * (4 * N₀ * (1 + (R + (Ls.map Prod.fst).sum)) ^ 2))) :=
  (length_nearLayers_le hm X R).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (card_distNbhd_posDist_le hpos X _)))

end Near

end BranchLocalMeans

/-! ### Close vectors -/

/-- If the means in two families of vectors are close, and the means in one family are local computations,
then so are the means in the other one. -/
theorem LocalMeans.of_close {L : ℕ} {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} {𝒳 : Bits L}
    {pos : W → Site L} {ψ ψ' : 𝒳.Cfg → Word W q → ℂ} {X : Finset W} {ρ₀ ρ m N : ℕ} {A₀ Λ μ A ε ε' ε'' τ : ℝ}
    (h : LocalMeans 𝒳 pos ψ' X ρ₀ A₀ Λ μ ρ A m N ε ε')
    (hτ : ∀ x (O : Op W q), ‖O‖ ≤ 1 → ‖vecMean (ψ x) O - vecMean (ψ' x) O‖ ≤ τ) (hε : ε' + 4 * τ ≤ ε'') :
    LocalMeans 𝒳 pos ψ X ρ₀ A₀ Λ μ ρ A m N ε ε'' := by
  obtain ⟨D, hD, h⟩ := h
  refine ⟨D, hD, fun {K₁ K₂} hK₁ hK₂ {O} hO hO1 hOX => ?_⟩
  obtain ⟨k, g, hk, hg, hg1⟩ := h hK₁ hK₂ hO hO1 hOX
  refine ⟨k, g, hk, hg, fun x => ?_⟩
  have h1 := hτ x (O x) (hO1 x)
  have hD0 : 0 ≤ D x := by linarith [(hD x).1]
  have e : vecMean (ψ x) (O x) * (D x : ℂ) - g x = (vecMean (ψ' x) (O x) * (D x : ℂ) - g x) +
      (vecMean (ψ x) (O x) - vecMean (ψ' x) (O x)) * (D x : ℂ) := by ring
  have h2 : ‖(vecMean (ψ x) (O x) - vecMean (ψ' x) (O x)) * (D x : ℂ)‖ ≤ 4 * τ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hD0, mul_comm]
    exact mul_le_mul (hD x).2 h1 (norm_nonneg _) (by norm_num)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith [hg1 x]

namespace BranchLocalMeans

/-! ### Sizes of the lists -/

section Lists
variable {E : Type*} {len : ℕ → ℕ} {T : ℕ → List (List E)} {a n N : ℕ}

/-- The lengths of the stages add up to a constant times the next length. -/
theorem sum_stagePart_le (hlen : ∀ j, 2 * len j ≤ len (j + 1)) (h : ∀ j, a ≤ j → j < n → (T j).length ≤ N) :
    ((stagePart len T a n).map Prod.fst).sum ≤ N * len n := by
  induction n with
  | zero => simp [stagePart]
  | succ n ih =>
    have h2 := Nat.mul_le_mul_left N (hlen n)
    rw [stagePart]
    split_ifs with h1
    · have h3 := ih fun j h3 h4 => h j h3 (h4.trans (Nat.lt_succ_self n))
      have h4 : (((T n).map fun l => (len n, l)).map Prod.fst).sum ≤ N * len n := by
        have e : ((T n).map fun l => (len n, l)).map Prod.fst = (T n).map fun _ => len n := by
          rw [List.map_map]; rfl
        rw [e, List.map_const', List.sum_replicate, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (h n h1 (Nat.lt_succ_self n))
      rw [List.map_append, List.sum_append]
      calc _ ≤ N * len n + N * len n := Nat.add_le_add h4 h3
        _ = N * (2 * len n) := by ring
        _ ≤ _ := h2
    · simp

variable {L : ℕ} {W : Type*} [Fintype W] [DecidableEq W] {𝒳 : Bits L} {pos : W → Site L} {q d s : ℕ} {A ε : ℝ}

/-- The families of a layer are as many as its gates. -/
theorem length_of_layersAt {Fs : List (List (GateFam 𝒳 pos q d A ε))} {x : 𝒳.Cfg} {T : List (List (Gate W q))}
    (h : layersAt Fs x = T) (hT : ∀ l ∈ T, l.length ≤ s) : Fs.length = T.length ∧ ∀ l ∈ Fs, l.length ≤ s := by
  subst h
  refine ⟨by rw [layersAt, List.length_map], fun l hl => ?_⟩
  have h1 := hT (gatesAt l x) (List.mem_map_of_mem hl)
  rwa [gatesAt, List.length_map] at h1

theorem length_liftLayers {q : ℕ} [NeZero L] {Ls : List (List (Gate (Site L) q))}
    (h : ∀ l ∈ Ls, l.length ≤ s) :
    (liftLayers Ls).length = Ls.length ∧ ∀ l ∈ liftLayers Ls, l.length ≤ s := by
  refine ⟨by rw [liftLayers, List.length_map], fun l hl => ?_⟩
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  rw [List.length_map]; exact h l' hl'

end Lists

/-! ### The means in the vector of the families -/

section Means
variable {L R : ℕ} [NeZero L] {𝒳 : Bits L} {𝔫 : LocalNumbers} {𝒩 : MeasurementNumbers} {G : Scales L R}
  {b c κw Cw ξ : ℝ} {Q K p p₂ dL : ℕ} {AL εL : ℝ}
  {Lg : List (ℕ × List (GateFam 𝒳 Spins.pos 2 dL AL εL))}
  {Sh : List (ℕ × List (GateFam 𝒳 Spins.pos 2 𝔫.d 𝔫.A ((1 / 2) ^ (p₂ - 𝔫.p₃) * 𝔫.A)))}

/-- **The numbers fit to `exists_branchMean`.** The lists have the right numbers of layers and of gates, and
in one layer the sets of sites overlap little. -/
theorem localMeans_branchVec (h : 𝔫.Fits 𝒩 G b Q K c p p₂ κw Cw ξ) (hξ : 0 < ξ)
    (hg : BranchGates Lg Sh 𝔫.ℓ 𝔫.r (crowdBound (tableOverlap 𝒩.ρ) 𝔫.ℓ 𝔫.d) ξ (1 / (100 * ξ)))
    (hSh : Sh.length ≤ layerCount 𝒩.c₁ 𝒩.c₂ 𝔫.j₁)
    (hlen : (branchLayersOf Lg Sh).length ≤ layerCount 𝒩.c₁ 𝒩.c₂ 𝔫.j₂)
    (hsize : ∀ q ∈ branchLayersOf Lg Sh, q.2.length ≤ layerSize G.p L)
    (hov : ∀ q ∈ branchLayersOf Lg Sh, ∀ y : Spins L,
      (q.2.filter fun i => y ∈ gateReg i).length ≤ tableOverlap 𝒩.ρ)
    (hdiam : ((branchLayersOf Lg Sh).map Prod.fst).sum ≤
      K * G.len 𝔫.j₂ + (𝒩.c₁ + 𝒩.c₂ + 6) * (22 * 𝒩.ρ))
    (hlong : ∀ g ∈ allOf Lg, NearWords 𝒳 Spins.pos 𝔫.ρ₀ 𝔫.A₀ 𝔫.Λ 𝔫.μ 𝔫.P 𝔫.M 𝔫.δ fun x => (g.gate x).op - 1)
    {X : Finset (Spins L)} (hX : #X ≤ 𝔫.x₀) :
    LocalMeans 𝒳 Spins.pos (branchVec Lg Sh) X 𝔫.ρ₀ 𝔫.A₀ 𝔫.Λ 𝔫.μ (4 * 𝔫.w) (𝔫.A' ^ 𝔫.Nw) 𝔫.m 𝔫.Nw 𝔫.ε
      (𝔫.ε' / 2) := by
  have hN₀ : ∀ y : Site L, #{w : Spins L | Spins.pos w = y} ≤ 4 := fun y => (Spins.card_pos y).le
  have hA0 : 0 ≤ 𝔫.A := by linarith [h.two_le_A]
  have hn : (allOf (nearLayers (posDist Spins.pos) gateReg X 𝔫.Rn (branchLayersOf Lg Sh))).length ≤ 𝔫.n := by
    refine (length_near_le hN₀ hov X 𝔫.Rn).trans (le_trans ?_ h.n_ge)
    have h16 : 4 * 4 = 16 := rfl
    rw [h16]
    gcongr
  have hmean := exists_branchMean hg hN₀ h.two_le_A (mul_nonneg (by positivity) hA0) h.one_le_ℓ h.ℓ_ge hξ
    (by rw [mul_assoc, mul_comm (1 / (100 * ξ)), ← mul_assoc, mul_one_div, div_self (by positivity)])
    ((Nat.mul_le_mul_right _ hSh).trans h.kc_ge) h.low h.A₀_nonneg h.ρ'_ge h.ρ'_ge' h.A'_ge h.A'_ge'
    h.one_le_A' h.one_lt_Λ h.μ_pos h.μ_le_one h.δ_nonneg h.P_ge h.M_ge hlong X 𝔫.Rn hn h.n_P h.n_M h.one_le_w
    h.ρ'_le_w (Nw := 𝔫.Nw)
  refine (LocalMeans.of_count h.m_ge hmean).mono le_rfl h.ε_ge ?_
  -- the distant gates
  have hall : ((allOf (branchLayersOf Lg Sh)).length : ℝ) ≤
      (layerCount 𝒩.c₁ 𝒩.c₂ 𝔫.j₂ * layerSize G.p L : ℕ) := by
    have h1 := length_flatten_le (Ls := (branchLayersOf Lg Sh).map Prod.snd)
      (s := layerSize G.p L) fun l hl => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl; exact hsize q hq
    rw [List.length_map] at h1
    exact_mod_cast h1.trans (Nat.mul_le_mul_right _ hlen)
  have hX' : (#X : ℝ) ≤ 𝔫.x₀ := by exact_mod_cast hX
  calc 4 * (((allOf (branchLayersOf Lg Sh)).length : ℝ) * (6 * (2 + 3 * #X) * Real.exp (-(𝔫.Rn / ξ))))
      ≤ 4 * ((layerCount 𝒩.c₁ 𝒩.c₂ 𝔫.j₂ * layerSize G.p L : ℕ) *
          (6 * (2 + 3 * 𝔫.x₀) * Real.exp (-(𝔫.Rn / ξ)))) := by gcongr
    _ = (48 * (layerCount 𝒩.c₁ 𝒩.c₂ 𝔫.j₂ * layerSize G.p L : ℕ) * (2 + 3 * 𝔫.x₀) *
          Real.exp (-(𝔫.Rn / ξ))) / 2 := by ring
    _ ≤ _ := by linarith [h.ε'_ge]

end Means

/-! ### The lists of the families -/

section Families
variable {L : ℕ} {W : Type*} [Fintype W] [DecidableEq W] {𝒳 : Bits L} {pos : W → Site L} {q dL d : ℕ}
  {AL εL A ε : ℝ}

/-- At most `N` layers with at most `sz` gates, and every site lies in at most `m₀` of the sets of one layer.
-/
def Sized (N sz m₀ : ℕ) (Fs : List (List (GateFam 𝒳 pos q d A ε))) : Prop :=
  Fs.length ≤ N ∧ ∀ l ∈ Fs, l.length ≤ sz ∧ ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ m₀

theorem overlap_map {κ : Type*} {reg : κ → Finset W} {f : GateFam 𝒳 pos q d A ε → κ}
    (hf : ∀ g, reg (f g) = g.reg) {l : List (GateFam 𝒳 pos q d A ε)} {m₀ : ℕ}
    (h : ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ m₀) (y : W) :
    ((l.map f).filter fun i => y ∈ reg i).length ≤ m₀ := by
  rw [List.filter_map, List.length_map]
  refine le_trans (le_of_eq ?_) (h (pos y))
  congr 1
  refine List.filter_congr fun g _ => ?_
  rw [Function.comp_apply, hf, decide_eq_decide]
  exact mem_spinsAt

/-- **The sizes of the two lists** that belong to the families of the stages. -/
theorem sizes_of_lists {len : ℕ → ℕ} (hlen : ∀ j, 2 * len j ≤ len (j + 1))
    (hmono : ∀ {i j}, i ≤ j → len i ≤ len j) {Fl : ℕ → List (List (GateFam 𝒳 pos q dL AL εL))}
    {Fs : ℕ → List (List (GateFam 𝒳 pos q d A ε))}
    {Cf Bf : List (List (GateFam 𝒳 pos q d A ε))} {K ρ k sz m₀ j₁ j₂ : ℕ} (hj : j₁ ≤ j₂)
    (hFl : ∀ j, j₁ ≤ j → j < j₂ → Sized 256 sz m₀ (Fl j)) (hFs : ∀ j, j < j₁ → Sized 256 sz m₀ (Fs j))
    (hCf : Sized 6416 sz m₀ Cf) (hBf : Sized k sz m₀ Bf)
    {Lg : List (ℕ × List (GateFam 𝒳 pos q dL AL εL))} {Sh : List (ℕ × List (GateFam 𝒳 pos q d A ε))}
    (hLg : Lg = withDiam K (stagePart len Fl j₁ j₂))
    (hSh : Sh = branchLayers K ρ (stagePart len Fs 0 j₁ ++ Cf.map fun l => (len 0, l)) Bf) :
    Sh.length ≤ 256 * j₁ + 6416 + k ∧ (branchLayersOf Lg Sh).length ≤ 256 * j₂ + 6416 + k ∧
      (∀ p ∈ branchLayersOf Lg Sh, p.2.length ≤ sz ∧
        ∀ y : W, (p.2.filter fun i => y ∈ gateReg i).length ≤ m₀) ∧
      ((branchLayersOf Lg Sh).map Prod.fst).sum ≤ K * 6928 * len j₂ + k * ρ := by
  have a1 := length_stagePart_le (len := len) fun j h h' => (hFl j h h').1
  have a2 := length_stagePart_le (len := len) (a := 0) fun j _ h' => (hFs j h').1
  have a3 := sum_stagePart_le hlen fun j h h' => (hFl j h h').1
  have a4 := sum_stagePart_le hlen (a := 0) fun j _ h' => (hFs j h').1
  have lSh : Sh.length ≤ 256 * j₁ + 6416 + k := by
    rw [hSh, branchLayers, List.length_append, List.length_map, List.length_map, List.length_append,
      List.length_map]
    have := hCf.1; have := hBf.1; omega
  have lLg : Lg.length ≤ 256 * (j₂ - j₁) := by rw [hLg, withDiam, List.length_map]; exact a1
  refine ⟨lSh, ?_, fun p hp => ?_, ?_⟩
  · rw [branchLayersOf, List.length_append, List.length_map, List.length_map]; omega
  · rcases List.mem_append.mp hp with hp | hp <;> obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    · rw [hLg] at hp₀
      obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp hp₀
      obtain ⟨j, h1, h2, -, h3⟩ := mem_stagePart hp₁
      obtain ⟨h4, h5⟩ := (hFl j h1 h2).2 _ h3
      exact ⟨by rw [List.length_map]; exact h4, overlap_map (reg := gateReg) (fun _ => rfl) h5⟩
    · have key : p₀.2.length ≤ sz ∧ ∀ y, (p₀.2.filter fun g => y ∈ g.sites).length ≤ m₀ := by
        rw [hSh] at hp₀
        rcases List.mem_append.mp hp₀ with hp₀ | hp₀ <;> obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp hp₀
        · rcases List.mem_append.mp hp₁ with hp₁ | hp₁
          · obtain ⟨j, -, h2, -, h3⟩ := mem_stagePart hp₁
            exact (hFs j h2).2 _ h3
          · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp₁
            exact hCf.2 l hl
        · exact hBf.2 p₁ hp₁
      exact ⟨by rw [List.length_map]; exact key.1, overlap_map (reg := gateReg) (fun _ => rfl) key.2⟩
  · have e1 : (branchLayersOf Lg Sh).map Prod.fst = Lg.map Prod.fst ++ Sh.map Prod.fst := by
      rw [branchLayersOf, List.map_append, List.map_map, List.map_map]; rfl
    have e2 : (Lg.map Prod.fst).sum = K * ((stagePart len Fl j₁ j₂).map Prod.fst).sum := by
      rw [hLg, withDiam, List.map_map, ← List.sum_map_mul_left]; rfl
    have e3 : ((Cf.map fun l => (len 0, l)).map Prod.fst).sum = Cf.length * len 0 := by
      rw [List.map_map,
        show (Prod.fst ∘ fun l : List (GateFam 𝒳 pos q d A ε) => (len 0, l)) = fun _ => len 0 from rfl,
        List.map_const', List.sum_replicate, smul_eq_mul]
    have e4 : (Sh.map Prod.fst).sum = K * (((stagePart len Fs 0 j₁).map Prod.fst).sum + Cf.length * len 0) +
        Bf.length * ρ := by
      rw [hSh, sum_branchLayers, List.map_append, List.sum_append, e3]
    have h0 : len 0 ≤ len j₂ := hmono (Nat.zero_le _)
    have h1 : len j₁ ≤ len j₂ := hmono hj
    have h2 : ((stagePart len Fl j₁ j₂).map Prod.fst).sum +
        (((stagePart len Fs 0 j₁).map Prod.fst).sum + Cf.length * len 0) ≤ 6928 * len j₂ := by
      have h3 : Cf.length * len 0 ≤ 6416 * len j₂ := Nat.mul_le_mul hCf.1 h0
      have h4 : 256 * len j₁ ≤ 256 * len j₂ := Nat.mul_le_mul_left _ h1
      omega
    rw [e1, List.sum_append, e2, e4, ← Nat.add_assoc, ← Nat.mul_add, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left K h2) (Nat.mul_le_mul_right ρ hBf.1)

/-- Families whose gates at one input are given. -/
theorem sized_of_layersAt {Fs : List (List (GateFam 𝒳 pos q d A ε))} {x : 𝒳.Cfg} {T : List (List (Gate W q))}
    {N sz m₀ : ℕ} (h : layersAt Fs x = T) (hN : T.length ≤ N) (hT : ∀ l ∈ T, l.length ≤ sz)
    (hm : ∀ l ∈ Fs, ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ m₀) : Sized N sz m₀ Fs := by
  obtain ⟨h1, h2⟩ := length_of_layersAt h hT
  exact ⟨h1 ▸ hN, fun l hl => ⟨h2 l hl, hm l hl⟩⟩

end Families

/-! ### The means in the vectors of the lists -/

/-- The conditions on the omitted stages. -/
theorem far_numbers {j₂ p : ℕ} {ε' y : ℝ} {N : ℕ} (hj : j₂ ≤ p) (h1 : j₂ < p → 64 * (N : ℝ) * y ≤ ε')
    (h2 : ε' ≤ 1) (h0 : 0 ≤ ε') : ∃ n : ℕ, (j₂ < p → n = N) ∧ (j₂ = p → n = 0) ∧ (n : ℝ) * y ≤ 1 ∧
      ε' / 2 + 4 * (8 * n * y) ≤ ε' := by
  rcases hj.lt_or_eq with h | h
  · exact ⟨N, fun _ => rfl, fun h' => absurd h' h.ne, by linarith [h1 h], by linarith [h1 h]⟩
  · exact ⟨0, fun h' => absurd h h'.ne, fun _ => rfl, by simp, by simp; linarith⟩

/-- **The means in the vectors prepared by the lists `branchOps`** are local computations. The first layers
`Bs` are given by families that are read from tables. -/
theorem exists_listMeans (R c₁ c₂ : ℕ) : ∃ (Q K : ℕ) (C₀ c : ℝ), 1 ≤ Q ∧ 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {𝒩 : MeasurementNumbers}, 𝒩.c₁ = c₁ → 𝒩.c₂ = c₂ → ∀ {b : ℝ}, C₀ * (1 + b) ≤ Real.log 𝒩.s → 1 ≤ 𝒩.ρ →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {κw Cw : ℝ}, LongGateWords R 10000 b κw Cw →
    ∀ {L : ℕ} [NeZero L] {𝒳 : Bits L} {p p₂ : ℕ} (Hf : InputHam 𝒳 2 R b (lowBound R p p₂))
      (Hf' : InputHam 𝒳 2 R b 0) (G : Scales L R), G.M = 10000 → G.s = 𝒩.s →
      (∀ x Z, ‖(Hf.H x).term Z - (Hf'.H x).term Z‖ ≤ ε₀) →
    ∀ {𝔫 : LocalNumbers}, 𝔫.Fits 𝒩 G b Q K c p p₂ κw Cw (Q * (22 * 𝒩.ρ) ^ 9 : ℕ) →
    ∀ {w : 𝒳.J → ℝ}, (∀ j, 𝒳.R j ≤ (1 / 2) ^ (p₂ - 𝔫.p₃) * w j) → Hf.LowLE w (lowBound R p 𝔫.p₃) →
    ∀ {Bs : 𝒳.Cfg → List (List (Gate (Spins L) 2))} {η : ℝ},
      (∀ x, PatternLayers (𝒩.c₁ + 𝒩.c₂ + 6) (22 * 𝒩.ρ) η (Bs x)) → 0 ≤ η →
      (Q ^ 2 * (22 * 𝒩.ρ) ^ 11 : ℕ) * η ≤ 1 →
      (Q ^ 2 * (22 * 𝒩.ρ) ^ 11 : ℕ) * Real.exp (-(c * (𝒩.s * Real.log 𝒩.s))) ≤ 1 →
      (∀ x, ∀ l ∈ Bs x, l.length ≤ 3 * L ^ 2) →
    ∀ {d₀ : ℕ} (Bf : List (List (GateFam 𝒳 Spins.pos 2 d₀ 2 0))), d₀ ≤ 22 * 𝒩.ρ →
      (∀ x, layersAt Bf x = Bs x) →
      (∀ l ∈ Bf, (∀ g ∈ l, DiamLE g.sites (22 * 𝒩.ρ)) ∧
        ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ tableOverlap 𝒩.ρ) →
    ∀ {X : Finset (Spins L)}, #X ≤ 𝔫.x₀ →
      LocalMeans 𝒳 Spins.pos (fun x => gprod (branchOps G (Hf.H x) (Hf'.H x) (Bs x)) *ᵥ Pi.single 0 1) X
        𝔫.ρ₀ 𝔫.A₀ 𝔫.Λ 𝔫.μ (4 * 𝔫.w) (𝔫.A' ^ 𝔫.Nw) 𝔫.m 𝔫.Nw 𝔫.ε 𝔫.ε' := by
  obtain ⟨K₁, Q, C₁, c, -, hQ, hC₁, hc, hops⟩ := exists_branchGates_ops R (c₁ + c₂ + 6) (famDiam 10000)
  obtain ⟨C₂, hC₂, hsize⟩ := exists_size_physLayers R 10000
  refine ⟨Q, K₁ * 6928, max C₁ C₂, c, hQ, hC₁.trans (le_max_left _ _), hc, fun {𝒩} h₁ h₂ {b} hs hρ => ?_⟩
  subst h₁ h₂
  by_cases hb : 0 ≤ b
  swap
  · exact ⟨1, one_pos, fun {κw Cw} _ {L} _ {𝒳 p p₂} Hf => absurd Hf.bound_nonneg hb⟩
  obtain ⟨ε₀, hε₀, hops⟩ := hops 𝒩.s b
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hs)
  refine ⟨ε₀, hε₀, fun {κw Cw} hwords {L} _ {𝒳 p p₂} Hf Hf' G hM hGs hd {𝔫} h {w} hw hlow {Bs η} hB hη h1 h2
    hBsz {d₀} Bf hd₀ hBf hBf' {X} hX => ?_⟩
  have hsz : ∀ x, ∀ g ∈ (G.physLayers (Hf'.H x) 0).flatten, g.size ≤ 1 := fun x => by
    refine hsize (Hf'.H x) G hM ?_
    rw [hGs]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hs
  have hA0 : 0 ≤ 𝔫.A := by linarith [h.two_le_A]
  have hj₁ : 𝔫.j₁ ≤ G.p := h.j_le.trans h.j_le_p
  have hM' : ((G.M : ℕ) : ℝ) = 10000 := by rw [hM]; norm_num
  -- the families
  obtain ⟨AL, Fl, hFl⟩ := exists_longFams Hf G 𝔫.j₂
  obtain ⟨Fs, Cf, hFs, hCf, hCf'⟩ := exists_correctionFams Hf Hf' G (θ := (1 / 2) ^ (p₂ - 𝔫.p₃)) (d := 𝔫.d)
    (A := 𝔫.A)
    (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) hw hlow le_rfl le_rfl hsz hj₁
    (by rw [hM', hM, hGs]; exact h.low_short) (by rw [hM]; exact h.d_stage)
    (by rw [hM', hM, hGs]; exact h.A_ge)
  have hθA : (0 : ℝ) ≤ (1 / 2) ^ (p₂ - 𝔫.p₃) * 𝔫.A := mul_nonneg (by positivity) hA0
  set Bf' := monoFams (hd₀.trans h.d_table) h.two_le_A hθA Bf with hBfdef
  have hBf'' := sites_monoFams (hd₀.trans h.d_table) h.two_le_A hθA hBf'
  have hBfat : ∀ x, layersAt Bf' x = Bs x := fun x => by rw [hBfdef, layersAt_monoFams, hBf]
  have hm₀ : 1 ≤ tableOverlap 𝒩.ρ := Nat.mul_pos (by norm_num) (Nat.pow_pos (Nat.succ_pos _))
  -- the lists
  obtain ⟨Lg, hLg⟩ : ∃ Lg, Lg = withDiam K₁ (stagePart G.len Fl 𝔫.j₁ 𝔫.j₂) := ⟨_, rfl⟩
  obtain ⟨Sh, hSh⟩ : ∃ Sh, Sh = branchLayers K₁ (22 * 𝒩.ρ)
    (stagePart G.len Fs 0 𝔫.j₁ ++ Cf.map fun l => (𝒩.s, l)) Bf' := ⟨_, rfl⟩
  obtain ⟨hg, hfar⟩ := hops (fun x => Hf.H x) (fun x => Hf'.H x) G le_rfl le_rfl hM hGs hd hB (by omega) hη h1
    h2 h.j_le h.j_le_p (fun j _ hj' => (hFl j hj').1) (fun j hj' => (hFs j hj').1) hCf hBfat
    (fun j _ hj' l hl g hg => hM ▸ (((hFl j hj').2 l hl).1 g hg).mono
      (three_side_le_famDiam G (by have := h.j_le_p; omega)))
    (fun j hj' l hl => ⟨by have := ((hFs j hj').2 l hl).1; rwa [hM] at this,
      fun y => (((hFs j hj').2 l hl).2 y).trans hm₀⟩)
    (fun l hl => ⟨by have := (hCf' l hl).1; rwa [hM, hGs] at this, fun y => ((hCf' l hl).2 y).trans hm₀⟩)
    hBf'' hLg hSh
  -- the sizes of the lists
  have hszL : (G.p + 1) * L ^ 2 ≤ layerSize G.p L := by
    rw [layerSize, mul_assoc]; exact Nat.le_mul_of_pos_left _ (by norm_num)
  have hstage : ∀ (x : 𝒳.Cfg) (j : ℕ), (liftLayers (G.lengthLayers (Hf.H x) j)).length ≤ 256 ∧
      ∀ l ∈ liftLayers (G.lengthLayers (Hf.H x) j), l.length ≤ layerSize G.p L := fun x j => by
    obtain ⟨a1, a2⟩ := length_lengthLayers_le G (Hf.H x) j
    obtain ⟨a3, a4⟩ := length_liftLayers a2
    exact ⟨a3 ▸ a1, fun l hl => (a4 l hl).trans hszL⟩
  have hSh' : Sh = branchLayers K₁ (22 * 𝒩.ρ)
      (stagePart G.len Fs 0 𝔫.j₁ ++ Cf.map fun l => (G.len 0, l)) Bf' := by rw [hSh, G.len_zero, hGs]
  let x₁ : 𝒳.Cfg := default
  obtain ⟨b1, b2⟩ := length_cellLayers_le G (Hf.H x₁) (Hf'.H x₁)
  obtain ⟨b3, b4⟩ := length_liftLayers b2
  obtain ⟨s1, s2, s3, s4⟩ := sizes_of_lists (sz := layerSize G.p L) (m₀ := tableOverlap 𝒩.ρ)
    (k := 𝒩.c₁ + 𝒩.c₂ + 6) (len := G.len)
    (fun j => by rw [G.len_succ]; exact Nat.mul_le_mul_right _ (by rw [hM]; norm_num))
    (fun h => G.len_mono h) h.j_le
    (fun j _ hj' => sized_of_layersAt ((hFl j hj').1 x₁) (hstage x₁ j).1 (hstage x₁ j).2
      fun l hl y => (((hFl j hj').2 l hl).2 y).trans hm₀)
    (fun j hj' => sized_of_layersAt ((hFs j hj').1 x₁) (hstage x₁ j).1 (hstage x₁ j).2
      fun l hl y => (((hFs j hj').2 l hl).2 y).trans hm₀)
    (sized_of_layersAt (hCf x₁) (b3.trans_le b1) (fun l hl => (b4 l hl).trans hszL)
      fun l hl y => ((hCf' l hl).2 y).trans hm₀)
    (sized_of_layersAt (hBfat x₁) (hB x₁).length_le (fun l hl => (hBsz x₁ l hl).trans (by
      rw [layerSize, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
      fun l hl => (hBf'' l hl).2) hLg hSh'
  -- the long gates
  have hlong : ∀ g ∈ allOf Lg, NearWords 𝒳 Spins.pos 𝔫.ρ₀ 𝔫.A₀ 𝔫.Λ 𝔫.μ 𝔫.P 𝔫.M 𝔫.δ
      fun x => (g.gate x).op - 1 := fun g hg' => by
    obtain ⟨q, hq, hgq⟩ := mem_allOf.mp hg'
    rw [hLg] at hq
    obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.mp hq
    obtain ⟨j, c1, c2, -, c3⟩ := mem_stagePart hq₁
    have hl := h.long (c1.trans_lt c2)
    have hside : G.side (j + 1) ≤ 𝔫.E := (G.side_mono c2).trans hl.side_le
    exact ((hwords Hf G hM c1 (c2.trans_le h.j_le_p) hside hl.side_ge hl.low h.one_lt_Λ.le hl.Λ_le h.μ_pos
      hl.μ_le ((hFl j c2).1) q₁.2 c3 g hgq).weaken hl.ρ₀_ge hl.A₀_ge).mono hl.P_ge hl.M_ge hl.δ_ge
  -- the omitted stages
  obtain ⟨n, n1, n2, n3, n4⟩ := far_numbers h.j_le_p h.ε'_ge' h.ε'_le h.ε'_nonneg
  have hξ : (0 : ℝ) < (Q * (22 * 𝒩.ρ) ^ 9 : ℕ) := by
    exact_mod_cast Nat.mul_pos hQ (Nat.pow_pos (by omega))
  refine (localMeans_branchVec h hξ (hg h.r_ge h.one_le_ℓ) (s1.trans (by rw [layerCount]; omega))
    (s2.trans (by rw [layerCount]; omega)) (fun q hq => (s3 q hq).1) (fun q hq => (s3 q hq).2) s4 hlong
    hX).of_close (fun x O hO => (hfar (n := n) (fun x => ?_) n3 x O).trans
      (mul_le_of_le_one_right (by positivity) hO)) n4
  rcases h.j_le_p.lt_or_eq with hlt | heq
  · have m1 := length_stagePart_le (len := G.len) (T := G.lengthLayers (Hf.H x)) (a := 𝔫.j₂) (n := G.p)
      fun j _ _ => (length_lengthLayers_le G (Hf.H x) j).1
    have m2 := length_flatten_le (Ls := (stagePart G.len (G.lengthLayers (Hf.H x)) 𝔫.j₂ G.p).map Prod.snd)
      (s := layerSize G.p L) fun l hl => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
        obtain ⟨j, -, -, -, c3⟩ := mem_stagePart hq
        exact ((length_lengthLayers_le G (Hf.H x) j).2 _ c3).trans hszL
    rw [n1 hlt]
    rw [List.length_map] at m2
    exact m2.trans (Nat.mul_le_mul_right _ (m1.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))))
  · rw [n2 heq, heq, stagePart_of_le le_rfl]; simp

/-- The number of gates in one layer of a pattern: there is one gate for every junction and for every
corridor. -/
theorem length_slotLayers_le {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {n : ℕ} [NeZero n] {sq : Site L → Vtx n}
    {δ₁ Λ₁ δ₂ Λ₂ η : ℝ} {c₁ c₂ ρ : ℕ} {D : DiskPass q sq δ₁ Λ₁ c₁ η ρ} {exc : Finset (Vtx n)} {ξ : ∀ v, D.Ξ v}
    {C : CorridorPass D δ₂ Λ₂ c₂ exc ξ} {ζ₁ ζ₂ : ℝ} (P : Pattern C ζ₁ ζ₂) :
    ∀ l ∈ P.slotLayers, l.length ≤ 3 * L ^ 2 := fun l hl => by
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hl
  have h₁ := Fintype.card_le_of_injective _ (x₀_injective D)
  have e₁ : Fintype.card (Site L) = L ^ 2 := by rw [Fintype.card_prod, ZMod.card, ← pow_two]
  have e₂ : Fintype.card (Edg n) = Fintype.card (Vtx n) * 2 := by rw [Fintype.card_prod, Fintype.card_bool]
  rw [e₁] at h₁
  rw [Pattern.slotLayer, List.length_map, length_toList, card_univ, Fintype.card_sum, e₂]
  omega

/-- A number is small if its product with a large number is small. -/
theorem le_one_of_mul_le {N : ℕ} {y : ℝ} (hN : 1 ≤ N) (hy : 0 ≤ y) (h : (N : ℝ) * y ≤ 1) : y ≤ 1 :=
  (le_mul_of_one_le_left hy (by exact_mod_cast hN)).trans h

end BranchLocalMeans

open BranchLocalMeans

/-- **All local means in the branches of the measurement are local computations.** The constants `Q`, `K`,
`C`, `c` depend only on the range and on the numbers of colours of the passes. If the numbers `𝒩` of the
measurement are small enough for these constants (`exists_measurementSetup` with the power `11`), there is a
precision `ε₀` for the rounded Hamiltonian. Then for every torus with a measurement, for every shape of the
input, and for all numbers that satisfy the conditions `Fits`, the means of the operators on a set `X` of at
most `x₀` spins, in the branch without the steps near `X₀`, are local computations. -/
theorem exists_branch_localMeans (R : ℕ) : ∃ (Q K : ℕ → ℕ → ℕ) (C c : ℕ → ℕ → ℝ),
    (∀ c₁ c₂, 1 ≤ Q c₁ c₂ ∧ 0 < c c₁ c₂) ∧ ∀ {b : ℝ} {𝒩 : MeasurementNumbers},
      𝒩.Small (inputBound R b) (Q 𝒩.c₁ 𝒩.c₂ ^ 2 * 22 ^ 11) 11 (C 𝒩.c₁ 𝒩.c₂) (c 𝒩.c₁ 𝒩.c₂) → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {κw Cw : ℝ}, LongGateWords R 10000 (inputBound R b) κw Cw →
    ∀ {L p : ℕ} [NeZero L] (𝒮 : InputShape L R b p) (S : MeasurementSetup 𝒩 R (inputBound R b) L)
      (H₀ : Interaction L 2 R (inputBound R b)) (e : flags L S.n 𝒩.k ≃ Fin 𝒮.d),
      (∀ f, 𝒮.posLabel (e f) = digitPos (S.F.P H₀).D.x₀ 𝒩.k f) → 2 ^ (ballCard R + 1) / 2 ^ 𝒮.p₀ ≤ ε₀ →
    ∀ {𝔫 : LocalNumbers}, 𝔫.Fits 𝒩 S.G (inputBound R b) (Q 𝒩.c₁ 𝒩.c₂) (K 𝒩.c₁ 𝒩.c₂) (c 𝒩.c₁ 𝒩.c₂) p 𝒮.p₂ κw Cw
        (Q 𝒩.c₁ 𝒩.c₂ * (22 * 𝒩.ρ) ^ 9 : ℕ) →
    ∀ (X₀ : Finset (Site L)) (hs : ∀ x, (S.F.design S.ch S.hδ₁ S.hδ₂ S.hB H₀ (𝒮.rounded x)).SmallGroups
        (𝒮.branchDigits e (S.F.stepsNear S.ch H₀ (4 * 𝒩.m) X₀) x) (S.F.stepsNear S.ch H₀ (4 * 𝒩.m) X₀)ᶜ 𝒩.ρ)
      (X : Finset (Spins L)), #X ≤ 𝔫.x₀ →
      LocalMeans 𝒮.bits Spins.pos (S.F.branchPsi 𝒮 S.ch S.hδ₁ S.hδ₂ S.hB H₀ S.G e X₀ hs) X 𝔫.ρ₀ 𝔫.A₀ 𝔫.Λ 𝔫.μ
        (4 * 𝔫.w) (𝔫.A' ^ 𝔫.Nw) 𝔫.m 𝔫.Nw 𝔫.ε 𝔫.ε' := by
  choose Q K C₁ c hQ hC₁ hc hmeans using fun c₁ c₂ => exists_listMeans R c₁ c₂
  obtain ⟨C₃, hC₃, hroot⟩ := root_mul_frame_rounded R 10000
  refine ⟨Q, K, fun c₁ c₂ => max (C₁ c₁ c₂) C₃, c, fun c₁ c₂ => ⟨hQ _ _, hc _ _⟩, fun {b 𝒩} hsm => ?_⟩
  have hβ : 0 ≤ inputBound R b := by rw [inputBound]; positivity
  have hβ' : 0 ≤ 1 + inputBound R b := by linarith
  have hs₁ := (mul_le_mul_of_nonneg_right (le_max_left (C₁ 𝒩.c₁ 𝒩.c₂) C₃) hβ').trans hsm.s_large
  have hs₃ := (mul_le_mul_of_nonneg_right (le_max_right (C₁ 𝒩.c₁ 𝒩.c₂) C₃) hβ').trans hsm.s_large
  obtain ⟨ε₀, hε₀, hm⟩ := hmeans 𝒩.c₁ 𝒩.c₂ rfl rfl hs₁ hsm.one_le_ρ
  refine ⟨ε₀, hε₀, fun {κw Cw} hw {L p} _ 𝒮 S H₀ e he hp₀ {𝔫} h X₀ hs X hX => ?_⟩
  -- the sizes of the small changes
  have hN : Q 𝒩.c₁ 𝒩.c₂ ^ 2 * 22 ^ 11 * 𝒩.ρ ^ 11 = Q 𝒩.c₁ 𝒩.c₂ ^ 2 * (22 * 𝒩.ρ) ^ 11 := by
    rw [mul_pow, mul_assoc]
  have hN1 : 1 ≤ Q 𝒩.c₁ 𝒩.c₂ ^ 2 * (22 * 𝒩.ρ) ^ 11 := by
    have h1 := hsm.one_le_ρ
    exact Nat.mul_pos (Nat.pow_pos (hQ _ _)) (Nat.pow_pos (by omega))
  have e₁ := hsm.passes
  have e₂ := hsm.tail
  have e₃ := hsm.boxes₁
  have e₄ := hsm.boxes₂
  rw [hN] at e₁ e₂ e₃ e₄
  have hη0 : 0 ≤ 6 * 𝒩.η := by linarith [hsm.η_pos]
  have hz₁ : 0 ≤ 2 * 𝒩.ζ₁ * Real.exp 𝒩.Λ₁ := by have := hsm.ζ₁_pos; positivity
  have hz₂ : 0 ≤ 2 * 𝒩.ζ₂ * Real.exp 𝒩.Λ₂ := by have := hsm.ζ₂_pos; positivity
  obtain ⟨η, hη⟩ : ∃ η, η = max (6 * 𝒩.η) (max (2 * 𝒩.ζ₁ * Real.exp 𝒩.Λ₁) (2 * 𝒩.ζ₂ * Real.exp 𝒩.Λ₂)) :=
    ⟨_, rfl⟩
  have hη1 : 6 * 𝒩.η ≤ η := hη ▸ le_max_left _ _
  have hη2 : 2 * S.ch.ζ₁ * Real.exp 𝒩.Λ₁ ≤ η := by
    rw [S.hζ₁, hη]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hη3 : 2 * S.ch.ζ₂ * Real.exp 𝒩.Λ₂ ≤ η := by
    rw [S.hζ₂, hη]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hη4 : (Q 𝒩.c₁ 𝒩.c₂ ^ 2 * (22 * 𝒩.ρ) ^ 11 : ℕ) * η ≤ 1 := by
    rcases max_choice (6 * 𝒩.η) (max (2 * 𝒩.ζ₁ * Real.exp 𝒩.Λ₁) (2 * 𝒩.ζ₂ * Real.exp 𝒩.Λ₂)) with h1 | h1
    · rw [hη, h1]; exact e₁
    · rcases max_choice (2 * 𝒩.ζ₁ * Real.exp 𝒩.Λ₁) (2 * 𝒩.ζ₂ * Real.exp 𝒩.Λ₂) with h2 | h2
      · rw [hη, h1, h2]; exact e₃
      · rw [hη, h1, h2]; exact e₄
  -- the layers of the patterns as tables
  have hr : 2 * PassFamily.tableRadius 𝒩.ρ S.G.zw 𝒩.D₁ 𝒩.D₂ (4 * 𝒩.m) ≤ 22 * 𝒩.ρ := by
    have := S.table_le; omega
  obtain ⟨Bf, hBf, hBf'⟩ := S.F.exists_branchTables S.amp S.dist S.ch S.hδ₁ S.hδ₂ S.hB H₀ 𝒮.rounded
    (𝒮.branchDigits e (S.F.stepsNear S.ch H₀ (4 * 𝒩.m) X₀)) (fun _ _ _ h => 𝒮.rounded_term_congr_fst h)
    (fun _ _ _ h => InputShape.branchDigits_congr he _ h) _ hs (le_one_of_mul_le hN1 hη0 e₁)
    (by rw [S.hζ₁]; exact le_one_of_mul_le hN1 hz₁ e₃) (by rw [S.hζ₂]; exact le_one_of_mul_le hN1 hz₂ e₄)
  -- the means in the vectors of the lists
  have hlist := hm hw 𝒮.ham
    (InputHam.ofTable 𝒮.rounded (fun _ _ _ h => 𝒮.rounded_term_congr_fst h) 𝒮.rounded_term_empty) S.G
    S.scale_M S.scale_s (fun x Z => by
      rw [norm_sub_rev]; exact (𝒮.norm_rounded_sub_le x Z).trans hp₀) h (R_le_weightsAt h.p₃_le)
    (lowLE_ham h.p₃_le) (fun x => PassFamily.patternLayers_pattern (hs x) (by omega) hη1 hη2 hη3)
    (hη0.trans hη1) hη4 e₂ (fun x => length_slotLayers_le _) Bf hr hBf
    (fun l hl => ⟨fun g hg => ((hBf' l hl).1 g hg).mono hr, fun y => ((hBf' l hl).2 y).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))⟩) hX
  exact hlist.of_smul fun x => PassFamily.exists_asVector_pattern S.amp (hs x)
    (hroot (𝒮.ham.H x) (𝒮.rounded x) S.G S.scale_M (by rw [S.scale_s]; exact hs₃))

end LocalExpectations
