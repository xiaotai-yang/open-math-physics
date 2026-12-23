import GibbsDepth.FastRounds
import GibbsDepth.FastLocality
import GibbsDepth.FastBlanks
import GibbsDepth.FastNumbers
import GibbsDepth.SharpStatement

/-!
# The sharp depth on large tori from fast circuits for the phases

This file proves Proposition 2 for all tori of side `L ≥ C₀ R`, where `R = E / log (2 + E)` and
`E = log (2 L / ε)`, from the two inputs of `FastInputs.lean`: the change of scale with circuits
(`CircuitAmplitudes`) and circuits for phases about local kernel projections (`FastPhases`).

**Main results**
* `FastUpdates.exists_reachAbove`: Proposition 2 for `L ≥ C₀ R`, `ReachAbove`, for the mesh function
  `exp (y³)`.
* `FastUpdates.exists_largeAbove`: the special case `E ≤ L ^ (1/2)`, `LargeAbove`.
* `sharp_large_of_inputs`, `sharp_large_depth_of_inputs`: the sharp depth on large tori,
  `exp (exp (C (1 + β J)³)) + C E / log (2 + E)` for `E ≤ L ^ c₀`.
* `FastUpdates.exists_branch_circuits`: circuits of depth `O(R)` for the vectors of one branch.

**The proof.** The thermal corrections with lengths above `N = O(R)` are dropped, which costs `e^{-4 E}`. A
branch vector is then `F U |w⟩` up to normalization, where `F` contains the other corrections and the weak
gates, and `U` is an exact circuit of depth `ℓ ^ p ≤ R`. The direction of `U† F U |w⟩` is prepared from the
word `w`, and `U` is applied at the end.
1. The torus is divided into cells of size `N` with a bounded number of colors (`exists_cells`). One round
   includes all gates of the cells of one color, for all lengths at once and in the inherited order.
2. For one cell the product changes by a gate within `O(N)` of the cell that is close to the identity
   (`exists_cell_change`). By `exists_two_local_phases` two phases about local kernel projections are enough.
3. The projections are localized with the ideal list of the branch (`exists_line_physical`), and the blank
   sites come from a square of side `O(N)` beside the data (`exists_workSpace_physical`). See `exists_ready`.
4. There are at most `L² ≤ e^{2 E}` cells, and one update has the error `18 e^{-6 E}`.

**Differences from the paper.** The unitary frame comes last, so no work space for a list with a frame is
needed (the frame in the proof of Lemma 46). The change of one cell is never implemented as a block. Only
phases about the old and the new projection are needed.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open LocalUpdates LocalProjection LengthSteps FastRounds FastLocality FastBlanks FastNumbers

namespace FastUpdates

/-! ### The lists of one branch -/

section Corrections
variable {L q r₀ K M ℓ N : ℕ} [NeZero L] {b c : ℝ} {G : Scales L r₀} {H : Interaction L q r₀ b}

/-- The total diameter of a preparation list. -/
theorem totalDiamLE_of_preparationList {Ls : List (ℕ × List (Gate (Site L) q))}
    (h : PreparationList Site.dist K M ℓ c Ls) (hℓ : ℓ ≤ N) (hlen : ∀ p ∈ Ls, p.1 ≤ N) :
    TotalDiamLE Gate.supp (Ls.map Prod.snd) (K * (M * N)) := by
  refine ⟨Ls.map fun p => K * p.1, ?_, ?_⟩
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun p hp => ⟨h.disjoint p hp, fun g hg => h.diam p hp g hg⟩
  · have h1 := h.sum_len N hℓ
    rw [List.filter_eq_self.mpr fun s hs => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      exact decide_eq_true (hlen p hp)] at h1
    have h2 : (Ls.map fun p => K * p.1).sum = K * (Ls.map Prod.fst).sum := by
      rw [← List.sum_map_mul_left]
    rw [h2]
    exact Nat.mul_le_mul_left K h1

/-- The corrections have lengths above `ℓ`. -/
theorem lt_len_of_mem_correctionList {p : ℕ × List (Gate (Site L) q)} (hp : p ∈ correctionList G H ℓ N) :
    ℓ < p.1 := by
  obtain ⟨j, hj, h1, -⟩ := mem_stageList hp
  have h2 := cut_le G N
  rw [h1]
  exact (lt_len_cut G (y := ℓ) (by omega)).trans_le (G.len_mono (Nat.le_add_right _ _))

/-- The sum of the lengths of layers with one common length. -/
theorem sum_const_len_le {W : Type*} (ms : List W) (a r : ℕ) :
    (((ms.map fun m => (a, m)).map Prod.fst).filter fun s => decide (s ≤ r)).sum ≤ ms.length * r := by
  rw [List.map_map, show (Prod.fst ∘ fun m : W => (a, m)) = fun _ => a from rfl, List.map_const']
  by_cases h : a ≤ r
  · refine (List.Sublist.sum_le_sum List.filter_sublist fun _ _ => Nat.zero_le _).trans ?_
    rw [List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul_left _ h
  · rw [List.filter_eq_nil_iff.mpr fun s hs => by simpa [List.eq_of_mem_replicate hs] using h]
    exact Nat.zero_le _

end Corrections

/-- **The lists of one branch.** The physical list `l` contains the thermal corrections with lengths in
`(ℓ, N]`, the repair gates and the weak gates, in the layers `ls`. The unitary gates `us` have the range
`k X`. The list `Fs` contains the same gates and the defects `ds`, with their lengths, and `vs` are the ideal
unitaries. -/
structure BranchLayers {L q : ℕ} [NeZero L] (K Kv M k X ℓ N ρ : ℕ) (c : ℝ) (w : Word (Site L) q)
    (l us : List (Gate (Site L) q)) (ls : List (List (Gate (Site L) q)))
    (Fs : List (ℕ × List (Gate (Site L) q))) (vs ds : List (Gate (Site L) q)) : Prop where
  flat : ls.flatten = l
  disjoint : ∀ m ∈ ls, DisjointLayer m
  total : TotalDiamLE Gate.supp ls ((512 * K + k) * N)
  length : ls.length ≤ 256 * N + k
  gate : ∀ g ∈ ls.flatten, ∃ r, ℓ ≤ r ∧ r ≤ N ∧ DiamLE g.supp (K * r + X) ∧
    g.size ≤ Real.exp (-(c * (r * Real.log r)))
  unitary : ∀ g ∈ us, g.IsUnitary
  cone : ∀ Z, cone us Z ⊆ nbhd Z (k * X)
  cone_reverse : ∀ Z, GibbsDepth.cone us.reverse Z ⊆ nbhd Z (k * X)
  ideal : IdealLayers K Kv M ℓ N c Fs vs
  range : RangeRel ρ w us vs ds
  sub : (l ++ ds).Sublist (Fs.map Prod.snd).flatten

/-- The branches of input (a) have such lists. -/
theorem exists_branchLayers {L q r₀ k K K' C₁ p ℓ ρ N : ℕ} [NeZero L] {b c c' c₁ : ℝ} {G : Scales L r₀}
    {H : Interaction L q r₀ b} (hF : Facts C₁ c₁ G H) {W : Gate (Site L) q → Prop} {w : Word (Site L) q}
    {hs ws us vs ds : List (List (Gate (Site L) q))}
    (hbr : CircuitBranch k (ℓ ^ p) (Real.exp (-(c * (ℓ * Real.log ℓ)))) (ℓ ^ p) W (hs ++ ws) us)
    (hid : IdealBranch k K ℓ ρ c w hs ws us vs ds) (hρ1 : ℓ ≤ ρ) (hρ2 : ρ ≤ N) (hX : ℓ ^ p ≤ N) (hKK : K ≤ K')
    (hCK : C₁ ≤ K') (hK1 : 1 ≤ K') (hcc : c' ≤ c) (hcc₁ : c' ≤ c₁) (hℓ1 : 1 ≤ ℓ) (hℓN : ℓ ≤ N)
    (hsmall : (((256 * N + 2 * k) *
      (2 * (idealConst K' (k * K) (512 + 3 * k) * N + k * K * ℓ) + 1) ^ 2 : ℕ) : ℝ) *
        Real.exp (-(c' / 2 * (ℓ * Real.log ℓ))) ≤ 1) :
    ∃ ls Fs, BranchLayers K' (k * K) (512 + 3 * k) k (ℓ ^ p) ℓ N ρ c' w (weakList G H ℓ N (hs ++ ws))
      us.flatten ls Fs vs.flatten ds.flatten := by
  set Ts := correctionList G H ℓ N with hTs
  have hT : PreparationList Site.dist K' (2 * 256) ℓ c' Ts := hF.preparationList hCK hcc₁
  have hTℓ : ∀ p ∈ Ts, ℓ < p.1 := fun p hp => lt_len_of_mem_correctionList hp
  have hTN : ∀ p ∈ Ts, p.1 ≤ N := fun p hp => correctionList_len_le hp
  have hTsize : ∀ p ∈ Ts, ∀ g ∈ p.2, g.size ≤ Real.exp (-(c' * (p.1 * Real.log p.1))) := fun p hp g hg =>
    (hT.gates p hp g hg).resolve_left fun h => (hTℓ p hp).ne' h.1
  have hTlen : Ts.length ≤ 256 * N := by
    have h1 := hF.length_correctionList_le (ℓ := ℓ) (X₀ := N)
    have h2 := le_of_len_le G (len_le_of_lt_cut G (y := N))
    rw [← hTs] at h1
    omega
  -- sizes for the smaller rate
  have hrate : ∀ r : ℕ, 1 ≤ r → Real.exp (-(c * (r * Real.log r))) ≤ Real.exp (-(c' * (r * Real.log r))) :=
    fun r hr => Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hcc
      (mul_nonneg (Nat.cast_nonneg r) (Real.log_nonneg (by exact_mod_cast hr)))))
  have hhs : ∀ m ∈ hs, DisjointLayer m := fun m hm => (hbr.weak.2 m (List.mem_append_left _ hm)).1
  have hws : ∀ m ∈ ws, DisjointLayer m := fun m hm => (hbr.weak.2 m (List.mem_append_right _ hm)).1
  have hwlen : hs.length + ws.length ≤ k := by
    have := hbr.weak.1
    rwa [List.length_append] at this
  have hmemw : ∀ m ∈ ws, ∀ g ∈ m, g ∈ (hs ++ ws).flatten := fun m hm g hg =>
    List.mem_flatten.mpr ⟨m, List.mem_append_right _ hm, hg⟩
  have hflat : ∀ (ms : List (List (Gate (Site L) q))), ∀ m ∈ ms, ∀ g ∈ m, g ∈ ms.flatten :=
    fun ms m hm g hg => List.mem_flatten.mpr ⟨m, hm, hg⟩
  refine ⟨Ts.map Prod.snd ++ (hs ++ ws), Ts ++ (hs.map (fun m => (ρ, m)) ++ (ws.map (fun m => (ℓ, m)) ++
    ds.map fun m => (ρ, m))), ?_, ?_, ?_, ?_, ?_, hbr.unitary, hbr.frame.cone_subset_nbhd,
    hbr.frame.cone_reverse_subset_nbhd, ?_, hid.range, ?_⟩
  · rw [List.flatten_append]; rfl
  · intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact hT.disjoint p hp
    · exact (hbr.weak.2 m hm).1
  · refine ((totalDiamLE_of_preparationList hT hℓN hTN).append hbr.weak.totalDiamLE).mono ?_
    calc K' * (2 * 256 * N) + k * ℓ ^ p ≤ K' * (2 * 256 * N) + k * N :=
          Nat.add_le_add_left (Nat.mul_le_mul_left k hX) _
      _ = (512 * K' + k) * N := by ring
  · rw [List.length_append, List.length_map]
    have := hbr.weak.1
    omega
  · intro g hg
    rw [List.flatten_append, List.mem_append] at hg
    rcases hg with hg | hg
    · obtain ⟨m, hm, hg⟩ := List.mem_flatten.mp hg
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact ⟨p.1, (hTℓ p hp).le, hTN p hp,
        GateCalculus.diamLE_mono (hT.diam p hp g hg) Subset.rfl (Nat.le_add_right _ _), hTsize p hp g hg⟩
    · exact ⟨ℓ, le_rfl, hℓN, GateCalculus.diamLE_mono (hbr.weak.diamLE hg) Subset.rfl (Nat.le_add_left _ _),
        (hbr.size g hg).trans (hrate ℓ hℓ1)⟩
  · -- the ideal layers
    have hmem : ∀ p ∈ Ts ++ (hs.map (fun m => (ρ, m)) ++
        (ws.map (fun m => (ℓ, m)) ++ ds.map fun m => (ρ, m))),
          p ∈ Ts ∨ p.1 = ρ ∧ p.2 ∈ hs ∨ p.1 = ℓ ∧ p.2 ∈ ws ∨ p.1 = ρ ∧ p.2 ∈ ds := fun p hp => by
      rcases List.mem_append.mp hp with hp | hp
      · exact Or.inl hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
        exact Or.inr (Or.inl ⟨rfl, hm⟩)
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
        exact Or.inr (Or.inr (Or.inl ⟨rfl, hm⟩))
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
        exact Or.inr (Or.inr (Or.inr ⟨rfl, hm⟩))
    have hρ0 : 1 ≤ ρ := hℓ1.trans hρ1
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp g hg => ?_, fun r hr => ?_,
      fun p hp g hg => ?_, hid.ideal_unitary, fun Z => ?_, ?_⟩
    · rcases hmem p hp with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      exacts [hT.disjoint p h, hhs _ h, hws _ h, (hid.defect.2 _ h).1]
    · rcases hmem p hp with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      exacts [(hTℓ p h).le, h ▸ hρ1, h.ge, h ▸ hρ1]
    · rcases hmem p hp with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      exacts [hTN p h, h ▸ hρ2, h ▸ hℓN, h ▸ hρ2]
    · have hρK : ρ ≤ K' * ρ := Nat.le_mul_of_pos_left ρ hK1
      rcases hmem p hp with h | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩
      · exact hT.diam p h g hg
      · rw [h1]
        exact GateCalculus.diamLE_mono (hid.repair_diam g (hflat hs _ h g hg)) Subset.rfl hρK
      · rw [h1]
        exact GateCalculus.diamLE_mono (hid.weak_diam g (hflat ws _ h g hg)) Subset.rfl
          (Nat.mul_le_mul_right ℓ hKK)
      · rw [h1]
        exact GateCalculus.diamLE_mono ((hid.defect.2 _ h).2 g hg) Subset.rfl hρK
    · rw [List.map_append, List.map_append, List.map_append, List.filter_append, List.filter_append,
        List.filter_append, List.sum_append, List.sum_append, List.sum_append]
      have h1 := hT.sum_len r hr
      have h2 := sum_const_len_le hs ρ r
      have h3 := sum_const_len_le ws ℓ r
      have h4 := sum_const_len_le ds ρ r
      have h5 : ds.length * r ≤ k * r := Nat.mul_le_mul_right r hid.defect.1
      have h6 : (hs.length + ws.length) * r ≤ k * r := Nat.mul_le_mul_right r hwlen
      have e : (512 + 3 * k) * r = 2 * 256 * r + k * r + k * r + k * r := by ring
      rw [add_mul] at h6
      omega
    · rcases hmem p hp with h | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩
      · exact hTsize p h g hg
      · rw [h1]; exact (hid.repair_size g (hflat hs _ h g hg)).trans (hrate ρ hρ0)
      · rw [h1]; exact (hbr.size g (hmemw _ h g hg)).trans (hrate ℓ hℓ1)
      · rw [h1]; exact (hid.defect_size g (hflat ds _ h g hg)).trans (hrate ρ hρ0)
    · have h1 := hid.ideal.cone_subset_nbhd Z
      rwa [← mul_assoc] at h1
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hsmall
      have h1 : (Ts ++ (hs.map (fun m => (ρ, m)) ++
          (ws.map (fun m => (ℓ, m)) ++ ds.map fun m => (ρ, m)))).length ≤ 256 * N + 2 * k := by
        have := hid.defect.1
        simp only [List.length_append, List.length_map]
        omega
      exact_mod_cast Nat.mul_le_mul_right _ h1
  · -- the gates of the physical list and the defects
    have e : ∀ (a : ℕ) (ms : List (List (Gate (Site L) q))), (ms.map fun m => (a, m)).map Prod.snd = ms :=
      fun a ms => by rw [List.map_map]; exact List.map_id _
    rw [List.map_append, List.map_append, List.map_append, e, e, e, List.flatten_append, List.flatten_append,
      List.flatten_append, weakList, List.flatten_append, List.append_assoc, List.append_assoc]

/-! ### The data for the updates of one branch -/

/-- **Localized projections and work space.** For the lists of one branch, circuits for the phases of a
sublist `m` of the physical list are all that is needed for the updates (`Ready`). The projections are
localized by `exists_line_physical`, and the blank sites come from `exists_workSpace_physical`, in a square
of side `n` beside the data. -/
theorem exists_ready (K Kv M : ℕ) {c : ℝ} (hc : 0 < c) : ∃ (ℓ₀ : ℕ) (c₂ α κ : ℝ), 1 ≤ ℓ₀ ∧ 0 < c₂ ∧
    0 < α ∧ 0 < κ ∧ ∀ (q : ℕ) [NeZero q], ∃ Cw : ℕ,
    ∀ {L k X ℓ N ρ ρ₀ ρ₁ r X₁ Xd n Xw X₂ T d₁ : ℕ} [NeZero L] {ε₁ s δ : ℝ}
      {w : Word (Site L) q} {l us : List (Gate (Site L) q)} {ls : List (List (Gate (Site L) q))}
      {Fs : List (ℕ × List (Gate (Site L) q))} {vs ds : List (Gate (Site L) q)}, ℓ₀ ≤ ℓ →
      BranchLayers K Kv M k X ℓ N ρ c w l us ls Fs vs ds → ρ₀ + k * X + Kv * ℓ ≤ ρ₁ → ρ₁ + ρ + r ≤ X₁ →
      X₁ + (k * X + (512 * K + k) * N + k * X) ≤ Xd → n + 2 * Xd + 1 ≤ L → Xd + 2 * n ≤ Xw →
      (T : ℝ) ≤ κ * (n : ℝ) ^ 2 → T ≤ n ^ 2 → 0 ≤ s → 0 ≤ δ →
      (∀ g ∈ ls.flatten, Real.exp (s * #(cone us g.supp)) * g.size ≤ δ) →
      ((ls.length * (n + 2 * (k * X + (512 * K + k) * N)) ^ 2 : ℕ) : ℝ) * δ ≤ 1 →
      ∀ m : List (Gate (Site L) q), m.Sublist l → PhaseCircuits w X₁ Xd Xw X₂ T d₁ ε₁ (m.map (Gate.conj us)) →
        Ready w ρ₀ X₁ Xd Xw X₂ T d₁ (Cw * n) ε₁ (Real.exp (2 - s * (α * (n : ℝ) ^ 2))) (lineError c₂ ρ₁ r ℓ)
          (m.map (Gate.conj us)) := by
  obtain ⟨ℓ₀, c₂, h1, h2, h3⟩ := exists_line_physical K Kv M hc
  obtain ⟨α, κ, hα, hκ, h4⟩ := exists_workSpace_physical
  refine ⟨ℓ₀, c₂, α, κ, h1, h2, hα, hκ, fun q _ => ?_⟩
  obtain ⟨Cw, h5⟩ := h4 q
  refine ⟨Cw, ?_⟩
  intro L k X ℓ N ρ ρ₀ ρ₁ r X₁ Xd n Xw X₂ T d₁ _ ε₁ s δ w l us ls Fs vs ds hℓ h hρ₁ hX₁ hXd hnL hXw hT hTn
    hs hδ0 hδ hcount m hm hphase
  have hm' : m.Sublist ls.flatten := by rw [h.flat]; exact hm
  refine ⟨fun x A hA hA1 => ?_, fun x => ?_, hphase, ?_⟩
  · -- Lemma 38
    refine (h3 hℓ h.ideal h.unitary h.cone_reverse h.range ((hm.append (List.Sublist.refl ds)).trans h.sub)
      (nbhd {x} X₁) (nbhd {x} ρ₀) (r := r) hA hA1 fun i hi y hy => ?_).trans ?_
    · rw [nbhd_nbhd, mem_nbhd_singleton] at hy
      have h6 : X₁ < Site.dist x i + ρ := by
        by_contra h7
        refine hi fun z hz => ?_
        rw [mem_nbhd_singleton] at hz ⊢
        have := Site.dist_triangle x i z
        omega
      have := Site.dist_triangle x y i
      omega
    · refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h6 : #(nbhd (nbhd {x} ρ₀) (k * X + Kv * ℓ)) ≤ (2 * ρ₁ + 1) ^ 2 := by
        rw [nbhd_nbhd]
        exact (card_nbhd_singleton_le x _).trans (Nat.pow_le_pow_left (by omega) 2)
      have h7 : (#(nbhd (nbhd {x} ρ₀) (k * X + Kv * ℓ)) : ℝ) ≤ (2 * ρ₁ + 1) ^ 2 := by exact_mod_cast h6
      linarith
  · -- the support
    refine (supportedOn_rowProj_conj h.total h.cone h.cone_reverse hm' _).mono ?_
    rw [nbhd_nbhd]
    exact nbhd_mono Subset.rfl hXd
  · exact h5 w hnL hXw hT hTn h.disjoint h.total h.unitary h.cone hm' hs hδ0 hδ hcount

/-! ### The updates of one branch -/

/-- **All weak gates of a branch by a bounded number of rounds.** The number `Kc` of rounds depends only on
the ratio `B` of the range `X₂` of an update and the size `N` of a cell. The list `ls` contains layers of
disjoint weak gates, and `us` is a list of unitary gates. If all sublists without scalar gates, conjugated by
`us`, have the data for the updates, the unit vector of the conjugated list is prepared from the word `w` at
the depth `Kc * (2 d₁ + 2 d₂)`. -/
theorem exists_prepares (B : ℕ) : ∃ Kc : ℕ, ∀ {L q N ρ r R R' X₁ Xd Xw X₂ T d₁ d₂ : ℕ} [NeZero L] [NeZero q]
    {η ε₁ ε₂ κ : ℝ} {w : Word (Site L) q} {ls : List (List (Gate (Site L) q))} {us : List (Gate (Site L) q)},
    1 ≤ N → N ≤ L → X₂ ≤ B * N → Xw ≤ X₂ → (∀ l ∈ ls, DisjointLayer l) → TotalDiamLE Gate.supp ls R →
    (∀ g ∈ ls.flatten, DiamLE g.supp r) → 0 ≤ η → (∀ g ∈ ls.flatten, g.size ≤ η) → (∀ g ∈ us, g.IsUnitary) →
    (∀ Z, cone us Z ⊆ nbhd Z R') → N + r + R + R' ≤ ρ → (ls.length * (2 * ρ + 1) ^ 2 : ℕ) * η ≤ 1 / 100 →
    0 ≤ ε₁ → (∀ m : List (Gate (Site L) q), m.Sublist ls.flatten → (∀ g ∈ m, g.supp.Nonempty) →
      Ready w ρ X₁ Xd Xw X₂ T d₁ d₂ ε₁ ε₂ κ (m.map (Gate.conj us))) →
    Prepares w (ls.flatten.map (Gate.conj us)) (Kc * (2 * d₁ + 2 * d₂))
      ((L : ℝ) ^ 2 * (4 * ε₁ + 4 * ε₂ + 10 * κ)) := by
  obtain ⟨Kc, hcells⟩ := exists_cells B
  refine ⟨Kc, ?_⟩
  intro L q N ρ r R R' X₁ Xd Xw X₂ T d₁ d₂ _ _ η ε₁ ε₂ κ w ls us hN hNL hX₂ hXw hdis hls hdiam hη0 hsize hus
    hcone hρ hη hε₁ hready
  obtain ⟨P, β, color, hβ, hcolor⟩ := hcells L N X₂ hN hNL hX₂
  -- the gates that are not scalars
  set ls' := ls.map (List.filter fun g => decide g.supp.Nonempty) with hls'
  have hflat : ls'.flatten = ls.flatten.filter fun g => decide g.supp.Nonempty := flatten_map_filter _ _
  have hsub : ls'.flatten.Sublist ls.flatten := by rw [hflat]; exact List.filter_sublist
  have hne : ∀ g ∈ ls'.flatten, g.supp.Nonempty := fun g hg => by
    rw [hflat] at hg
    exact of_decide_eq_true (List.mem_filter.mp hg).2
  have hlen : ls'.length = ls.length := List.length_map _
  have hlist : ∀ S, Ready w ρ X₁ Xd Xw X₂ T d₁ d₂ ε₁ ε₂ κ ((cellGates β S ls'.flatten).map (Gate.conj us)) :=
    fun S => hready _ (List.filter_sublist.trans hsub) fun g hg => hne g (List.mem_filter.mp hg).1
  have h1 := prepares_cells (x := fun b => b)
    (l := fun S => (cellGates β S ls'.flatten).map (Gate.conj us)) hlist
    (fun S b hb => exists_cell_change (fun y => (hβ y).2) (fun l hl => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
        exact (hdis m hm).filter _) (hls.filter _) hne (fun g hg => hdiam g (hsub.subset hg)) hη0
      (fun g hg => hsize g (hsub.subset hg)) hus hcone hρ (by rw [hlen]; exact hη) S hb) hε₁ hXw
    (by dsimp only; rw [cellGates_empty]; rfl) P (color := color) hcolor
  dsimp only at h1
  rw [cellGates_eq_self fun y => (hβ y).1] at h1
  -- the scalar gates
  obtain ⟨a, ha, h2⟩ := BlockEnsemble.gprod_eq_smul_filter ls.flatten
  obtain ⟨hε₂, hκ⟩ := (hlist ∅).nonneg
  refine (h1.of_smul ha (l' := ls.flatten.map (Gate.conj us)) ?_).mono le_rfl ?_
  · rw [gprod_map_conj, gprod_map_conj, h2, hflat, Matrix.mul_smul, Matrix.smul_mul]
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h3 := card_le_univ P
    rw [Fintype.card_prod, ZMod.card] at h3
    calc (#P : ℝ) ≤ ((L * L : ℕ) : ℝ) := by exact_mod_cast h3
      _ = (L : ℝ) ^ 2 := by push_cast; ring

/-- The unitary frame is applied at the end. -/
theorem exists_circuit_of_prepares {L q D D' : ℕ} [NeZero L] {ε : ℝ} {us l : List (Gate (Site L) q)}
    (hus : ∀ g ∈ us, g.IsUnitary) (hD : HasDepth D' (gprod us)) {w : Word (Site L) q}
    (h : Prepares w (l.map (Gate.conj us)) D ε) : ∃ U : Op (Site L) q, HasDepth (D + D') U ∧
      ∃ θ : ℂ, ‖θ‖ = 1 ∧ vnorm (U *ᵥ Pi.single w 1 - θ • gateVec w (l ++ us)) ≤ ε := by
  obtain ⟨U, hU, θ, hθ, h1⟩ := h
  have hF := depthOn_univ.mpr hD
  refine ⟨gprod us * U, ((hF.mul hU).mono_depth (by omega)).hasDepth, θ, hθ, ?_⟩
  rw [gateVec_frame hus, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, vnorm_unitary_mulVec hF.unitary]
  exact h1

/-! ### One branch, with all constants -/

/-- The weighted size of the gates of a branch. For every site of the support of a conjugated gate a factor
`e^s` is allowed, `s = c_s log ℓ / N`. -/
theorem weighted_size_le {L q K Kv M k p ℓ N ρ : ℕ} [NeZero L] {c cs : ℝ} {w : Word (Site L) q}
    {l us : List (Gate (Site L) q)} {ls : List (List (Gate (Site L) q))}
    {Fs : List (ℕ × List (Gate (Site L) q))} {vs ds : List (Gate (Site L) q)}
    (h : BranchLayers K Kv M k (ℓ ^ p) ℓ N ρ c w l us ls Fs vs ds) (hc : 0 ≤ c) (hcs0 : 0 ≤ cs)
    (hcs1 : cs * (4 * (2 * K + 1) ^ 2) ≤ c) (hcs2 : cs * (8 * ((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1)
    (hℓ1 : 1 ≤ ℓ) (hpN : ℓ ^ (2 * p + 1) ≤ N) : ∀ g ∈ ls.flatten,
      Real.exp (cs * Real.log ℓ / N * #(cone us g.supp)) * g.size ≤
        3 * Real.exp (-(c / 2 * (ℓ * Real.log ℓ))) := fun g hg => by
  obtain ⟨r, hr1, hr2, hd, hs⟩ := h.gate g hg
  have hcard : #(cone us g.supp) ≤ (2 * (K * r + (k + 1) * ℓ ^ p) + 1) ^ 2 := by
    rcases g.supp.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · rw [h0, cone_empty, card_empty]
      exact Nat.zero_le _
    · refine (card_le_card ((h.cone _).trans (nbhd_mono (hd.subset_nbhd_singleton hx) le_rfl))).trans ?_
      rw [nbhd_nbhd]
      refine (card_nbhd_singleton_le x _).trans (Nat.pow_le_pow_left (le_of_eq ?_) 2)
      ring
  refine (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans ?_
  exact weight_le hc hcs0 hcs1 hcs2 hℓ1 hr1 hr2 le_rfl hpN hcard

set_option maxHeartbeats 400000 in
/-- **Circuits for the branch vectors.** The constants `k`, `K`, `C₁`, `p`, `c`, `c₁` are those of input (a),
and `B₀` bounds the ratio of the largest length `N` and `R = E / log (2 + E)`. For every branch `hs`, `ws`,
`us` of input (a) with the word `w` a circuit of depth `Cf N` maps the word to a unit multiple of the unit
vector of the thermal corrections with lengths in `(ℓ, N]`, the repair gates, the weak gates and the unitary
gates, up to the error `18 e^{-4 E}`. -/
theorem exists_branch_circuits {q r₀ : ℕ} [NeZero q] {W : WeakData q} (hb : FastPhases q r₀ W) (k K C₁ p : ℕ)
    {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) : ∃ K₀ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ B₀ : ℕ,
      ∃ (A : ℝ) (Cf C₀ : ℕ), ∀ (L : ℕ) [NeZero L] (J β E : ℝ) (H : Interaction L q r₀ J) (hβ : 0 ≤ β)
        (G : Scales L r₀) (ℓ N ρ : ℕ) (hs ws us vs ds : List (List (Gate (Site L) q))) (w : Word (Site L) q),
        LargeRange A (β * J) E L → G.M = 10000 → K₀ * (1 + β * J) ≤ Real.log G.s →
        (G.s : ℝ) ≤ E ^ (γ / 16) →
        Facts C₁ c₁ G (scaled H hβ) → E ^ γ ≤ ℓ → (ℓ : ℝ) ≤ E ^ (2 * γ) →
        E / Real.log (2 + E) ≤ N → (N : ℝ) ≤ B₀ * (E / Real.log (2 + E)) →
        C₀ * (E / Real.log (2 + E)) ≤ L →
        CircuitBranch k (ℓ ^ p) (Real.exp (-(c * (ℓ * Real.log ℓ)))) (ℓ ^ p) (W L E ℓ) (hs ++ ws) us → ℓ ≤ ρ →
        ρ ≤ ℓ ^ p → IdealBranch k K ℓ ρ c w hs ws us vs ds →
        ∃ U : Op (Site L) q, HasDepth (Cf * N) U ∧ ∃ θ : ℂ, ‖θ‖ = 1 ∧
          vnorm (U *ᵥ Pi.single w 1 - θ • gateVec w (weakList G (scaled H hβ) ℓ N (hs ++ ws) ++ us.flatten)) ≤
            18 * Real.exp (-(4 * E)) := by
  obtain ⟨K₀, γ₀, hγ₀, hb⟩ := hb k C₁ p c c₁ hc hc₁
  refine ⟨K₀, min γ₀ (1 / (8 * (p + 1))), lt_min hγ₀ (by positivity), fun γ hγ hγ' B₀ => ?_⟩
  have hγ1 : γ ≤ γ₀ := hγ'.trans (min_le_left _ _)
  have hγ2 : γ * (8 * (p + 1)) ≤ 1 := by
    have h1 := hγ'.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at h1
  -- the constants of the lists
  obtain ⟨K', hK'⟩ : ∃ K', K' = max (max K C₁) 1 := ⟨_, rfl⟩
  obtain ⟨M', hM'⟩ : ∃ M', M' = 512 + 3 * k := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = min c c₁ := ⟨_, rfl⟩
  have hc'0 : 0 < c' := by rw [hc']; exact lt_min hc hc₁
  have hKK : K ≤ K' := hK' ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hCK : C₁ ≤ K' := hK' ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hK1 : 1 ≤ K' := hK' ▸ le_max_right _ _
  have hcc : c' ≤ c := hc' ▸ min_le_left _ _
  have hcc₁ : c' ≤ c₁ := hc' ▸ min_le_right _ _
  obtain ⟨ℓ₀, c₂, α, κ, hℓ₀, hc₂, hα, hκ, hready⟩ := exists_ready K' (k * K) M' hc'0
  obtain ⟨Cw, hready⟩ := hready q
  -- the weight for the wrong letters
  obtain ⟨cs, hcs0, hcs1, hcs2⟩ : ∃ cs : ℝ, 0 < cs ∧ cs * (4 * (2 * K' + 1) ^ 2) ≤ c' ∧
      cs * (8 * ((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
    refine ⟨min (c' / (4 * (2 * K' + 1) ^ 2)) (1 / (8 * ((k + 1 : ℕ) : ℝ) ^ 2)), lt_min (by positivity)
      (by positivity), ?_, ?_⟩
    · have h1 := min_le_left (c' / (4 * (2 * (K' : ℝ) + 1) ^ 2)) (1 / (8 * ((k + 1 : ℕ) : ℝ) ^ 2))
      rwa [le_div_iff₀ (by positivity)] at h1
    · have h1 := min_le_right (c' / (4 * (2 * (K' : ℝ) + 1) ^ 2)) (1 / (8 * ((k + 1 : ℕ) : ℝ) ^ 2))
      rwa [le_div_iff₀ (by positivity)] at h1
  -- the constants of the geometry
  obtain ⟨CR, hCR⟩ : ∃ CR : ℕ, CR = 512 * K' + k := ⟨_, rfl⟩
  obtain ⟨Cρ, hCρ⟩ : ∃ Cρ : ℕ, Cρ = 2 + K' + CR + k := ⟨_, rfl⟩
  obtain ⟨Cσ, hCσ⟩ : ∃ Cσ : ℕ, Cσ = Cρ + k + k * K := ⟨_, rfl⟩
  obtain ⟨b, hb1⟩ : ∃ b : ℕ, 14 / (c₂ * γ) ≤ b := ⟨_, Nat.le_ceil _⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = B₀ + Cσ + 1 + b := ⟨_, rfl⟩
  obtain ⟨A₁, C, D, hphase⟩ := hb γ hγ hγ1 6 B
  obtain ⟨C', hC'⟩ : ∃ C', C' = C + B + 2 * k + CR := ⟨_, rfl⟩
  obtain ⟨V, hV1, hV2, hV3, hV4⟩ : ∃ V : ℕ, 1 ≤ V ∧ C / κ ≤ V ∧ C ≤ V ∧ 16 / (cs * α * γ) ≤ V := by
    refine ⟨1 + ⌈C / κ⌉₊ + C + ⌈16 / (cs * α * γ)⌉₊, by omega, ?_, by omega, ?_⟩
    · exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
    · exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
  obtain ⟨Cτ, hCτ⟩ : ∃ Cτ : ℕ, Cτ = Cσ + idealConst K' (k * K) M' + k * K + V + 2 * k + 2 * CR := ⟨_, rfl⟩
  obtain ⟨Kc, hprep⟩ := exists_prepares (2 * (C' + 2 * V))
  obtain ⟨E₀, hE₀, hnum⟩ := exists_numbers ((256 * B₀ + (2 * k : ℕ)) * (2 * Cτ * B₀ + 1) ^ 2)
    (2 + 64 * (2 * Cσ * B₀ + 1) ^ 2) (max ℓ₀ 3 : ℕ) hγ (half_pos hc'0)
  refine ⟨max A₁ E₀, Kc * (2 * (D * (C' + 2 * V)) + 2 * (Cw * V)) + 1,
    (4 * (C' + 2 * V) + V + 2 * C' + 1) * B₀ + 1, ?_⟩
  intro L _ J β E H hβ G ℓ N ρ hs ws us vs ds w hrange hGM hGs hGsE hF hℓ1 hℓ2 hN1 hN2 hLR hbr hρ1 hρ2 hid
  have hb0 : 0 ≤ β * J := mul_nonneg hβ H.strength_nonneg
  have hE : E₀ ≤ E := (le_max_right A₁ E₀).trans (hrange.le (le_trans (by linarith) (le_max_right _ _)) hb0)
  obtain ⟨n1, n2, n3, n6⟩ := hnum E hE
  have hE1 : 1 ≤ E := hE₀.trans hE
  have hE0 : 0 ≤ E := by linarith
  obtain ⟨hℓN, hpN, hNℓ, hRE⟩ := budget_facts hE1 n1 hγ hγ2 hℓ1 hℓ2 hN1
  have hR0 : 0 ≤ E / Real.log (2 + E) := div_nonneg hE0 (Real.log_nonneg (by linarith))
  have hNE : (N : ℝ) ≤ B₀ * E := hN2.trans (mul_le_mul_of_nonneg_left hRE (Nat.cast_nonneg _))
  have hℓm : max ℓ₀ 3 ≤ ℓ := by exact_mod_cast n2.trans hℓ1
  have hℓ₀ℓ : ℓ₀ ≤ ℓ := (le_max_left _ _).trans hℓm
  have hℓ3 : 3 ≤ ℓ := (le_max_right _ _).trans hℓm
  have hℓ1' : 1 ≤ ℓ := by omega
  have hN0 : 1 ≤ N := by omega
  have hℓN' : ℓ ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hXN : ℓ ^ p ≤ N := (Nat.pow_le_pow_right hℓ1' (by omega)).trans hpN
  have hlogℓ : 1 ≤ Real.log ℓ := by
    have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ3
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  -- all polynomials times the size of a weak gate are small
  set y := Real.exp (-(c' / 2 * (ℓ * Real.log ℓ))) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have htotal := total_size_le (C := Cτ) (k := 2 * k) hE1 (half_pos hc'0).le hNE hℓ1 hlogℓ n3
  have hsmall : ∀ a b : ℕ, a ≤ 256 * N + 2 * k → b ≤ 2 * (Cτ * N) + 1 → ((a * b ^ 2 : ℕ) : ℝ) * y ≤ 1 / 300 :=
    fun a b ha hb => (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.mul_le_mul ha (Nat.pow_le_pow_left hb 2)) hy0.le).trans htotal
  -- the lists of the branch
  have hgeo1 : idealConst K' (k * K) M' * N + k * K * ℓ ≤ Cτ * N := by
    calc _ ≤ idealConst K' (k * K) M' * N + k * K * N := Nat.add_le_add_left (Nat.mul_le_mul_left _ hℓN') _
      _ = (idealConst K' (k * K) M' + k * K) * N := by ring
      _ ≤ Cτ * N := Nat.mul_le_mul_right N (by omega)
  obtain ⟨ls, Fs, hl⟩ := exists_branchLayers hF hbr hid hρ1 (hρ2.trans hXN) hXN hKK hCK hK1 hcc hcc₁ hℓ1'
    hℓN' ((hsmall _ _ le_rfl (by rw [← hM']; omega)).trans (by norm_num))
  rw [← hM'] at hl
  have hlen := hl.length
  -- the lengths
  obtain ⟨Xw, hXw⟩ : ∃ Xw, Xw = (C' + 2 * V) * N := ⟨_, rfl⟩
  have hregion : (4 * (C' + 2 * V) + V + 2 * C' + 1) * N + 1 ≤ L := by
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = 4 * (C' + 2 * V) + V + 2 * C' + 1 := ⟨_, rfl⟩
    rw [← hQ] at hLR ⊢
    have h1 : (Q : ℝ) * N + 1 ≤ L := by
      have h2 : 1 ≤ E / Real.log (2 + E) := by
        have h3 := Real.one_le_rpow hE1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        linarith
      push_cast at hLR
      calc (Q : ℝ) * N + 1 ≤ Q * (B₀ * (E / Real.log (2 + E))) + E / Real.log (2 + E) :=
            add_le_add (mul_le_mul_of_nonneg_left hN2 (Nat.cast_nonneg Q)) h2
        _ = (Q * B₀ + 1) * (E / Real.log (2 + E)) := by ring
        _ ≤ L := hLR
    exact_mod_cast h1
  have e1 : (4 * (C' + 2 * V) + V + 2 * C' + 1) * N + 1 = 4 * Xw + V * N + 2 * (C' * N) + N + 1 := by
    rw [hXw]; ring
  rw [e1] at hregion
  have e2 : Xw = C' * N + 2 * (V * N) := by rw [hXw]; ring
  have hNB : (N : ℝ) ≤ B * (E / Real.log (2 + E)) := by
    refine hN2.trans (mul_le_mul_of_nonneg_right ?_ hR0)
    exact_mod_cast (by omega : B₀ ≤ B)
  have hT : ((C * N ^ 2 : ℕ) : ℝ) ≤ κ * ((V * N : ℕ) : ℝ) ^ 2 := by
    rw [div_le_iff₀ hκ] at hV2
    have h1 : (1 : ℝ) ≤ V := by exact_mod_cast hV1
    push_cast
    calc (C : ℝ) * N ^ 2 ≤ V * κ * N ^ 2 := by gcongr
      _ ≤ V * κ * N ^ 2 * V := le_mul_of_one_le_right (by positivity) h1
      _ = _ := by ring
  have hT' : C * N ^ 2 ≤ (V * N) ^ 2 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (hV3.trans (Nat.le_self_pow two_ne_zero V))
  have hkX : k * ℓ ^ p ≤ k * N := Nat.mul_le_mul_left k hXN
  have hkK : k * K * ℓ ≤ k * K * N := Nat.mul_le_mul_left _ hℓN'
  have hρN : ρ ≤ N := hρ2.trans hXN
  have g1 : Cρ * N + k * ℓ ^ p + k * K * ℓ ≤ Cσ * N := by
    have : Cσ * N = Cρ * N + k * N + k * K * N := by rw [hCσ]; ring
    omega
  have g2 : Cσ * N + ρ + b * N ≤ B * N := by
    have : B * N = B₀ * N + Cσ * N + N + b * N := by rw [hB]; ring
    omega
  have g3 : B * N + (k * ℓ ^ p + (512 * K' + k) * N + k * ℓ ^ p) ≤ C' * N := by
    have : C' * N = C * N + B * N + 2 * (k * N) + (512 * K' + k) * N := by rw [hC', hCR]; ring
    omega
  have g4 : C * N ≤ C' * N := Nat.mul_le_mul_right N (by omega)
  have g5 : V * N + 2 * (k * ℓ ^ p + (512 * K' + k) * N) ≤ 2 * (Cτ * N) + 1 := by
    have h1 : (V + 2 * k + 2 * CR) * N ≤ Cτ * N := Nat.mul_le_mul_right N (by omega)
    have h2 : (V + 2 * k + 2 * CR) * N = V * N + 2 * (k * N) + 2 * ((512 * K' + k) * N) := by rw [hCR]; ring
    omega
  have g6 : Cρ * N ≤ Cτ * N := Nat.mul_le_mul_right N (by omega)
  -- the errors
  have hκ' := line_error_le (C := Cσ) hE1 hγ hc₂ hb1 hNℓ hNE n6
  have hs0 : 0 ≤ cs * Real.log ℓ / N := by positivity
  have hε₂ := blank_error_le (a := cs * α) (V := V) (s := cs * Real.log ℓ / N) (α := α) hE1 hγ (by positivity)
    hV1 hV4 hNℓ (by push_cast; field_simp)
  have hcount : ((ls.length * (V * N + 2 * (k * ℓ ^ p + (512 * K' + k) * N)) ^ 2 : ℕ) : ℝ) * (3 * y) ≤ 1 := by
    have h1 := hsmall ls.length _ (by omega) g5
    linarith
  -- the data for all updates
  have hdata : ∀ m : List (Gate (Site L) q), m.Sublist ls.flatten → (∀ g ∈ m, g.supp.Nonempty) →
      Ready w (Cρ * N) (B * N) (C' * N) Xw (2 * Xw) (C * N ^ 2) (D * Xw) (Cw * (V * N)) (Real.exp (-(6 * E)))
        (Real.exp (2 - cs * Real.log ℓ / N * (α * ((V * N : ℕ) : ℝ) ^ 2))) (lineError c₂ (Cσ * N) (b * N) ℓ)
        (m.map (Gate.conj us.flatten)) := fun m hm hne => by
    rw [hl.flat] at hm
    refine hready hℓ₀ℓ hl g1 g2 g3 (by omega) (by omega) hT hT' hs0 (by positivity)
      (weighted_size_le hl hc'0.le hcs0.le hcs1 hcs2 hℓ1' hpN) hcount m hm ?_
    exact (hphase L J β E H hβ G ℓ N (hs ++ ws) us (hrange.mono (le_max_left A₁ E₀) hb0) hGM hGs hGsE hF
      hℓ1 hℓ2
      hN1 hNB hbr m hm hne w Xw (by omega) (by omega)).mono g4 le_rfl le_rfl le_rfl le_rfl
  have hdiam : ∀ g ∈ ls.flatten, DiamLE g.supp ((K' + 1) * N) := fun g hg => by
    obtain ⟨r, -, hr, hd, -⟩ := hl.gate g hg
    refine GateCalculus.diamLE_mono hd Subset.rfl ?_
    calc K' * r + ℓ ^ p ≤ K' * N + N := Nat.add_le_add (Nat.mul_le_mul_left K' hr) hXN
      _ = _ := by ring
  have hsize : ∀ g ∈ ls.flatten, g.size ≤ y := fun g hg => by
    obtain ⟨r, hr, -, -, hs⟩ := hl.gate g hg
    refine hs.trans ((exp_size_anti hc'0.le hℓ1' hr).trans (Real.exp_le_exp.mpr (neg_le_neg ?_)))
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hcells := hprep (X₂ := 2 * Xw) hN0 (by omega) (le_of_eq (by rw [hXw]; ring)) (by omega) hl.disjoint
    hl.total hdiam hy0.le hsize hbr.unitary (R' := k * N)
    (fun Z => (hl.cone Z).trans (nbhd_mono Subset.rfl hkX))
    (ρ := Cρ * N) (le_of_eq (by rw [hCρ, hCR]; ring))
    ((hsmall _ _ (by omega) (by omega)).trans (by norm_num)) (Real.exp_pos _).le hdata
  rw [hl.flat] at hcells
  obtain ⟨U, hU, θ, hθ, h1⟩ := exists_circuit_of_prepares hbr.unitary hbr.depth hcells
  refine ⟨U, ((depthOn_univ.mpr hU).mono_depth ?_).hasDepth, θ, hθ, h1.trans ?_⟩
  · -- the depth
    have e3 : Kc * (2 * (D * Xw) + 2 * (Cw * (V * N))) =
        Kc * (2 * (D * (C' + 2 * V)) + 2 * (Cw * V)) * N := by
      rw [hXw]; ring
    rw [e3, add_mul, one_mul]
    exact Nat.add_le_add_left hXN _
  · -- the error
    have h2 : (L : ℝ) ^ 2 ≤ Real.exp (2 * E) := by
      calc (L : ℝ) ^ 2 ≤ Real.exp E ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg L) hrange.le_exp 2
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    have h3 := Real.exp_pos (-(6 * E))
    have h4 := Real.exp_pos (2 - cs * Real.log ℓ / N * (α * ((V * N : ℕ) : ℝ) ^ 2))
    have h5 : 0 ≤ lineError c₂ (Cσ * N) (b * N) ℓ := by unfold lineError; positivity
    calc _ ≤ Real.exp (2 * E) * (18 * Real.exp (-(6 * E))) :=
          mul_le_mul h2 (by linarith) (by linarith) (Real.exp_pos _).le
      _ = 18 * (Real.exp (2 * E) * Real.exp (-(6 * E))) := by ring
      _ = _ := by rw [← Real.exp_add]; ring_nf

/-! ### The Gibbs state -/

/-- The condition for the mesh function `exp (y³)`, as a lower bound for the budget. -/
theorem exp_exp_le_of_threshold {a y E : ℝ} (hE : 0 < E) (h : Real.exp (y ^ 3) ^ a ≤ Real.log E) :
    Real.exp (Real.exp (a * y ^ 3)) ≤ E := by
  rw [← Real.exp_mul, mul_comm] at h
  rwa [← Real.le_log_iff_exp_le hE]

/-- **The largest length** `N = ⌈B₀ R⌉`. The constant `B₀` depends only on the rate `c₁` of the thermal
corrections. The corrections with lengths above `N` have the size `e^{-6 E}`. -/
theorem exists_largest_length {c₁ : ℝ} (hc₁ : 0 < c₁) : ∃ B₀ : ℕ, ∀ E : ℝ, 1 ≤ E →
    2 * E ^ (1 / 2 : ℝ) ≤ E / Real.log (2 + E) → ∃ N : ℕ, 1 ≤ N ∧ E / Real.log (2 + E) ≤ N ∧
      (N : ℝ) ≤ B₀ * (E / Real.log (2 + E)) ∧ 6 * E ≤ c₁ / 2 * (N * Real.log N) := by
  obtain ⟨B₀, hB₀, hB₁⟩ : ∃ B₀ : ℕ, 24 / c₁ ≤ B₀ ∧ 1 ≤ B₀ :=
    ⟨⌈24 / c₁⌉₊ + 1, (Nat.le_ceil _).trans (by push_cast; linarith), Nat.le_add_left _ _⟩
  refine ⟨B₀ + 1, fun E hE1 n1 => ?_⟩
  have hlogE : 0 < Real.log (2 + E) := Real.log_pos (by linarith)
  have hR1 : 1 ≤ E / Real.log (2 + E) := by
    have h1 := Real.one_le_rpow hE1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    linarith
  set R := E / Real.log (2 + E) with hR
  have hB₁' : (1 : ℝ) ≤ B₀ := by exact_mod_cast hB₁
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈(B₀ : ℝ) * R⌉₊ := ⟨_, rfl⟩
  have hN1 : (B₀ : ℝ) * R ≤ N := by rw [hN]; exact Nat.le_ceil _
  have hRN : R ≤ N := le_trans (le_mul_of_one_le_left (by linarith) hB₁') hN1
  have hNpos : (0 : ℝ) < N := by linarith
  refine ⟨N, by exact_mod_cast (show (0 : ℝ) < N from hNpos), hRN, ?_, ?_⟩
  · have h1 := (Nat.ceil_lt_add_one (show 0 ≤ (B₀ : ℝ) * R by positivity)).le
    rw [hN]
    push_cast
    linarith
  · have h1 := log_le_two_mul_log hE1 n1 hRN
    have h2 : R * Real.log (2 + E) = E := div_mul_cancel₀ E hlogE.ne'
    rw [div_le_iff₀ hc₁] at hB₀
    calc 6 * E = 24 * E / 4 := by ring
      _ ≤ B₀ * c₁ * E / 4 := by gcongr
      _ = c₁ / 2 * (B₀ * R * (Real.log (2 + E) / 2)) := by rw [← h2]; ring_nf; rw [h2]
      _ ≤ c₁ / 2 * (N * Real.log N) := by gcongr; linarith

/-- **From the branches to the Gibbs state.** Let the amplitude through the length `ℓ` have a resolution into
branches `ws z`, `us z` with the words `w z`. The density is the one of the amplitude through the length `N`,
up to a factor that is close to the identity. If the unit vectors of all branches, with the thermal
corrections of the lengths in `(ℓ, N]`, are prepared by circuits of depth `D` up to the error `18 e^{-4 E}`,
the Gibbs state has an exact ensemble as in Eq. (23). -/
theorem exactEnsemble_of_resolution {L q r₀ C₁ : ℕ} [NeZero L] [NeZero q] {J β E c₁ : ℝ}
    (H : Interaction L q r₀ J) (hβ : 0 ≤ β) {G : Scales L r₀} (hF : Facts C₁ c₁ G (scaled H hβ))
    (hc₁ : 0 < c₁) {ℓ N D : ℕ} (hℓN : ℓ ≤ N) (hN0 : 1 ≤ N) (hE0 : 0 ≤ E) (hLE : (L : ℝ) ≤ Real.exp E)
    (htail : 6 * E ≤ c₁ / 2 * (N * Real.log N)) (hexpE : (8 * ((C₁ : ℝ) + 1) + 22) * Real.exp (-E) ≤ 1)
    {Z : Type} [Fintype Z] {a : Z → ℝ} {ws us : Z → List (List (Gate (Site L) q))}
    {w : Z → Word (Site L) q} (ha : ∀ z, 0 ≤ a z)
    (hsum : ampProd G (scaled H hβ) (cut G ℓ) * (ampProd G (scaled H hβ) (cut G ℓ))ᴴ =
      ∑ z, (a z : ℂ) • ket (gprod ((ws z).flatten ++ (us z).flatten) *ᵥ Pi.single (w z) 1))
    (hU : ∀ z, ∃ U : Op (Site L) q, HasDepth D U ∧ ∃ θ : ℂ, ‖θ‖ = 1 ∧
      vnorm (U *ᵥ Pi.single (w z) 1 - θ • gateVec (w z) (weakList G (scaled H hβ) ℓ N (ws z) ++
        (us z).flatten)) ≤ 18 * Real.exp (-(4 * E))) :
    ExactEnsemble (D + 1) (Real.exp (-2 * E)) (H.gibbs β) := by
  -- the long corrections
  set u := Real.exp (-(c₁ / 2) * (N * Real.log N)) with hu
  have hu6 : u ≤ Real.exp (-(6 * E)) := Real.exp_le_exp.mpr (by linarith)
  have hC₁ : (0 : ℝ) ≤ C₁ := Nat.cast_nonneg _
  have hexp0 := Real.exp_pos (-E)
  have hu1 : 8 * ((C₁ : ℝ) + 1) * u ≤ 1 := by
    have h1 : u ≤ Real.exp (-E) := hu6.trans (Real.exp_le_exp.mpr (by linarith))
    have h2 : 8 * ((C₁ : ℝ) + 1) * u ≤ 8 * ((C₁ : ℝ) + 1) * Real.exp (-E) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  obtain ⟨S, Si, t, ht, hS, hSi, hexp⟩ :=
    hF.exists_tail hc₁ (cut_le G N) hN0 (fun h => (lt_len_cut G h).le) hu1
  obtain ⟨t', ht', hexp'⟩ := exp_scaled H hβ
  -- the density as a combination of branch vectors
  set T := gprod ((correctionList G (scaled H hβ) ℓ N).map Prod.snd).flatten with hT
  set B := NormedSpace.exp (-((β : ℂ) • H.energy)) with hB
  have hbranch : ∀ z, ket (gprod (weakList G (scaled H hβ) ℓ N (ws z) ++ (us z).flatten) *ᵥ
      Pi.single (w z) 1) =
        T * ket (gprod ((ws z).flatten ++ (us z).flatten) *ᵥ Pi.single (w z) 1) * Tᴴ :=
    fun z => by
      rw [mul_ket_mul, mulVec_mulVec, hT, ← gprod_append, weakList, List.append_assoc]
  have hB1 : B = S * (∑ z, ((t' * t * a z : ℝ) : ℂ) •
      ket (gprod (weakList G (scaled H hβ) ℓ N (ws z) ++ (us z).flatten) *ᵥ Pi.single (w z) 1)) * Sᴴ := by
    have h1 : ampProd G (scaled H hβ) (cut G N) * (ampProd G (scaled H hβ) (cut G N))ᴴ =
        ∑ z, (a z : ℂ) • ket (gprod (weakList G (scaled H hβ) ℓ N (ws z) ++ (us z).flatten) *ᵥ
          Pi.single (w z) 1) := by
      rw [← gprod_correctionList_mul hℓN, conjTranspose_mul]
      calc T * ampProd G (scaled H hβ) (cut G ℓ) * ((ampProd G (scaled H hβ) (cut G ℓ))ᴴ * Tᴴ)
          = T * (ampProd G (scaled H hβ) (cut G ℓ) * (ampProd G (scaled H hβ) (cut G ℓ))ᴴ) * Tᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hsum, Matrix.mul_sum, Matrix.sum_mul]
            refine sum_congr rfl fun z _ => ?_
            rw [Matrix.mul_smul, Matrix.smul_mul, hbranch]
    rw [hexp', hexp, h1, smul_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, smul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    push_cast
    rw [mul_assoc (t' : ℂ)]
  have hB0 : B ≠ 0 := fun h0 => by
    have h4 := (posSemidef_exp (isHermitian_smul_energy H β).neg).trace_pos
    rw [← hB, h0, trace_zero] at h4
    exact lt_irrefl _ h4
  obtain ⟨n, P, φ, U, e1, e2, e3, e4, e5, e6⟩ :=
    exactEnsemble_of_branches hS hSi (fun z => mul_nonneg (mul_pos ht' ht).le (ha z)) hB1 hB0 hU
  -- the error
  refine ⟨n, P, φ, U, e1, e2, e3, e4, e5, fun z => (e6 z).imp fun θ hθ => ⟨hθ.1, hθ.2.trans ?_⟩⟩
  have h1 : (L : ℝ) ^ 2 * u ≤ Real.exp (-(4 * E)) := by
    calc (L : ℝ) ^ 2 * u ≤ Real.exp E ^ 2 * Real.exp (-(6 * E)) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg L) hLE 2) hu6 (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have h2 : Real.exp (-(4 * E)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h3 := GateCalculus.exp_sub_one_le_two_mul (x := (L : ℝ) ^ 2 * u) (by positivity) (h1.trans h2)
  have h4 : 22 * Real.exp (-E) ≤ 1 := by
    have : 0 ≤ 8 * ((C₁ : ℝ) + 1) * Real.exp (-E) := by positivity
    linarith
  have h5 : Real.exp (-(4 * E)) = Real.exp (-E) * Real.exp (-(3 * E)) := by rw [← Real.exp_add]; ring_nf
  have h6 : Real.exp (-(3 * E)) ≤ Real.exp (-2 * E) := Real.exp_le_exp.mpr (by linarith)
  calc 18 * Real.exp (-(4 * E)) + 2 * (Real.exp ((L : ℝ) ^ 2 * u) - 1)
      ≤ 22 * Real.exp (-(4 * E)) := by linarith
    _ = 22 * Real.exp (-E) * Real.exp (-(3 * E)) := by rw [h5]; ring
    _ ≤ 1 * Real.exp (-(3 * E)) := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ ≤ _ := by rw [one_mul]; exact h6

/-- **Proposition 2 on large tori from the two inputs**, with the threshold `exp (exp (A (1 + β J)³)) ≤ E`
for the budget `E = log (2 L / ε)` and for `L ≥ C₀ R`. The constant `C₀` leaves room for the blocks of one
update. Every branch vector is prepared by `exists_branch_circuits`. -/
theorem exists_large_ensemble {q r₀ : ℕ} [NeZero q] {W : WeakData q} (ha : CircuitAmplitudes q r₀ W)
    (hb : FastPhases q r₀ W) : ∃ A C C₀ : ℝ, 0 < A ∧ 0 < C ∧ 0 < C₀ ∧ ∀ (L : ℕ) [NeZero L] (J β ε : ℝ)
      (H : Interaction L q r₀ J), 0 ≤ β → 0 < ε → ε < 1 / 2 → C₀ * reach L ε ≤ L →
      Real.exp (Real.exp (A * (1 + β * J) ^ 3)) ≤ budget L ε →
      ∃ D : ℕ, (D : ℝ) ≤ C * reach L ε ∧ ExactEnsemble D (Real.exp (-2 * budget L ε)) (H.gibbs β) := by
  obtain ⟨k, K, C₁, p, c, c₁, γ₁, hc, hc₁, hγ₁, ha⟩ := ha
  obtain ⟨K₀, γ₀, hγ₀, hb⟩ := exists_branch_circuits hb k K C₁ p hc hc₁
  obtain ⟨γ, hγ, hγ1, hγ0, hγ8⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ γ₁ ∧ γ ≤ γ₀ ∧ γ ≤ 1 / 8 :=
    ⟨min (min γ₁ γ₀) (1 / 8), lt_min (lt_min hγ₁ hγ₀) (by norm_num),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  obtain ⟨A₂, ha⟩ := ha K₀ γ hγ hγ1
  obtain ⟨B₀, hB₀⟩ := exists_largest_length hc₁
  obtain ⟨A₃, Cf, C₀, hb⟩ := hb γ hγ hγ0 B₀
  obtain ⟨E₀, hE₀, hnum⟩ := exists_numbers 0 (8 * (C₁ + 1) + 22) 0 hγ one_pos
  refine ⟨max (max A₂ A₃) E₀, Cf * B₀ + 1, C₀ + 1, lt_of_lt_of_le (by linarith) (le_max_right _ _),
    by positivity, by positivity, ?_⟩
  intro L _ J β ε H hβ hε hε1 hEL hhot
  obtain ⟨E, hEdef⟩ : ∃ E, E = budget L ε := ⟨_, rfl⟩
  have hreach : reach L ε = E / Real.log (2 + E) := by rw [hEdef]; rfl
  rw [hreach] at hEL ⊢
  rw [← hEdef] at hhot ⊢
  have hb0 : 0 ≤ β * J := mul_nonneg hβ H.strength_nonneg
  have hE : E₀ ≤ E := (le_max_right _ E₀).trans
    (le_of_exp_exp_le (le_trans (by linarith) (le_max_right _ _)) hb0 hhot)
  obtain ⟨n1, -, -, n6⟩ := hnum E hE
  have hE1 : 1 ≤ E := hE₀.trans hE
  have hsqrt : 1 ≤ E ^ (1 / 2 : ℝ) := Real.one_le_rpow hE1 (by norm_num)
  obtain ⟨N, hN0, hRN, hN2, htail⟩ := hB₀ E hE1 n1
  set R := E / Real.log (2 + E) with hR
  have hR1 : 1 ≤ R := by linarith
  have hC₀R : (C₀ : ℝ) * R + R ≤ L := by linarith
  have hC₀0 : 0 ≤ (C₀ : ℝ) * R := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hrange : LargeRange (max (max A₂ A₃) E₀) (β * J) E L :=
    ⟨hhot, by linarith, hEdef ▸ PolylogDepth.side_le_exp_budget hε hε1⟩
  -- the resolution at the length `ℓ`
  have hA₂ : A₂ ≤ max (max A₂ A₃) E₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hA₃ : A₃ ≤ max (max A₂ A₃) E₀ := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨G, ℓ, hGM, hGs, hGsE, hF, hℓ1, hℓ2, Z, _, a, hs, ws, us, w, ha0, hbr, hid, hsum⟩ :=
    ha L J β E H hβ (hrange.mono hA₂ hb0)
  have hℓN : ℓ ≤ N := by
    have h1 : (ℓ : ℝ) ≤ E ^ (1 / 2 : ℝ) := hℓ2.trans (Real.rpow_le_rpow_of_exponent_le hE1 (by linarith))
    have h3 : (ℓ : ℝ) ≤ N := by linarith
    exact_mod_cast h3
  have hexpE : (8 * ((C₁ : ℝ) + 1) + 22) * Real.exp (-E) ≤ 1 := by
    refine le_trans ?_ n6
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hE1)
  refine ⟨Cf * N + 1, ?_, exactEnsemble_of_resolution H hβ hF hc₁ hℓN hN0 (by linarith) hrange.le_exp htail
    hexpE ha0 hsum fun z => ?_⟩
  · push_cast
    have h1 : (Cf : ℝ) * N ≤ Cf * (B₀ * R) := mul_le_mul_of_nonneg_left hN2 (Nat.cast_nonneg _)
    calc (Cf : ℝ) * N + 1 ≤ Cf * (B₀ * R) + R := add_le_add h1 hR1
      _ = _ := by ring
  · obtain ⟨ρ, vs, ds, hρ1, hρ2, hz⟩ := hid z
    exact hb L J β E H hβ G ℓ N ρ (hs z) (ws z) (us z) vs ds (w z) (hrange.mono hA₃ hb0) hGM hGs hGsE hF hℓ1
      hℓ2
      hRN hN2 (by linarith) (hbr z) hρ1 hρ2 hz

/-- **Proposition 2 for all tori of side `L ≥ C₀ R`** (`ReachAbove`) from the two inputs, for the mesh
function `exp (y³)`. -/
theorem exists_reachAbove {q r₀ : ℕ} [NeZero q] {W : WeakData q} (ha : CircuitAmplitudes q r₀ W)
    (hb : FastPhases q r₀ W) : ∃ a₀ : ℝ, 0 < a₀ ∧ ReachAbove q r₀ (fun y => Real.exp (y ^ 3)) a₀ := by
  obtain ⟨A, C, C₀, hA, hC, hC₀, h⟩ := exists_large_ensemble ha hb
  exact ⟨A, hA, C, C₀, hC, hC₀, fun L _ J β ε H hβ hε hε1 hE hthr =>
    h L J β ε H hβ hε hε1 hE (exp_exp_le_of_threshold (budget_pos hε hε1) hthr)⟩

/-- For budgets up to the square root of the side the condition `L ≥ C₀ R` follows from the threshold. -/
theorem _root_.GibbsDepth.ReachAbove.largeAbove {q r₀ : ℕ} [NeZero q] {a₀ : ℝ}
    (h : ReachAbove q r₀ (fun y => Real.exp (y ^ 3)) a₀) :
    ∃ a₁ : ℝ, 0 < a₁ ∧ LargeAbove q r₀ (fun y => Real.exp (y ^ 3)) a₁ (1 / 2) := by
  obtain ⟨C, C₀, hC, hC₀, h⟩ := h
  refine ⟨max a₀ (max C₀ 1), lt_max_of_lt_right (lt_max_of_lt_left hC₀), C, hC,
    fun L _ J β ε H hβ hε hε1 hE hthr => ?_⟩
  have hE0 := budget_pos (L := L) hε hε1
  have hb0 : 0 ≤ β * J := mul_nonneg hβ H.strength_nonneg
  have h1 := le_of_exp_exp_le (le_max_of_le_right (le_max_of_le_right zero_le_one)) hb0
    (exp_exp_le_of_threshold hE0 hthr)
  have h2 : C₀ ≤ budget L ε := ((le_max_left _ _).trans (le_max_right _ _)).trans h1
  have h3 : 1 ≤ budget L ε := ((le_max_right _ _).trans (le_max_right _ _)).trans h1
  refine h L J β ε H hβ hε hε1 ?_ (le_trans ?_ hthr)
  · have h4 : reach L ε ≤ budget L ε := by
      refine div_le_self hE0.le ?_
      have h5 := Real.add_one_le_exp (1 : ℝ)
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have h6 : ((L : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg L)]
      norm_num
    calc C₀ * reach L ε ≤ budget L ε * budget L ε := mul_le_mul h2 h4 (reach_nonneg hε hε1) hE0.le
      _ = budget L ε ^ 2 := (sq _).symm
      _ ≤ ((L : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ hE0.le hE 2
      _ = L := h6
  · exact Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp (by positivity)) (le_max_left _ _)

/-- **Proposition 2 on large tori** (`LargeAbove`) from the two inputs, for the mesh function `exp (y³)` and
budgets up to the square root of the side. -/
theorem exists_largeAbove {q r₀ : ℕ} [NeZero q] {W : WeakData q} (ha : CircuitAmplitudes q r₀ W)
    (hb : FastPhases q r₀ W) : ∃ a₀ : ℝ, 0 < a₀ ∧ LargeAbove q r₀ (fun y => Real.exp (y ^ 3)) a₀ (1 / 2) := by
  obtain ⟨_, -, h⟩ := exists_reachAbove ha hb
  exact h.largeAbove

end FastUpdates

open FastUpdates

/-- **The sharp depth on large tori, from the two inputs of `FastInputs.lean`.** The minimum depth of the
Gibbs state is at most `exp (exp (C (1 + β J)³)) + C E / log (2 + E)` for all budgets
`E = log (2 L / ε) ≤ L ^ c₀`. The inputs are only needed for `q ≥ 2`. -/
theorem sharp_large_of_inputs {q r₀ : ℕ} [NeZero q] {W : WeakData q} (ha : 2 ≤ q → CircuitAmplitudes q r₀ W)
    (hb : 2 ≤ q → FastPhases q r₀ W) : SharpLargeEnsemble q r₀ := by
  rcases Nat.lt_or_ge q 2 with hq | hq
  · obtain rfl : q = 1 := by have := NeZero.ne q; omega
    refine ⟨1, 1, one_pos, one_pos, fun L _ J β ε H _ hε hε1 _ =>
      ⟨0, ?_, PolylogDepth.exactEnsemble_one H β (Real.exp_pos _).le⟩⟩
    have := reach_nonneg (L := L) hε hε1
    rw [Nat.cast_zero, one_mul]
    positivity
  · obtain ⟨a₀, ha₀, h⟩ := exists_largeAbove (ha hq) (hb hq)
    exact sharpLargeEnsemble_of_above cubicMesh_exp ha₀.le (by norm_num) h

/-- **The sharp bound for the minimum depth on large tori**, from the two inputs of `FastInputs.lean`. -/
theorem sharp_large_depth_of_inputs {q r₀ : ℕ} [NeZero q] {W : WeakData q}
    (ha : 2 ≤ q → CircuitAmplitudes q r₀ W) (hb : 2 ≤ q → FastPhases q r₀ W) : SharpLargeTheorem q r₀ :=
  (sharp_large_of_inputs ha hb).depth

end GibbsDepth
