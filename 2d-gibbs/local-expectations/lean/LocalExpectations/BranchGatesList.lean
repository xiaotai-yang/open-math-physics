import LocalExpectations.NormalizeBranch
import LocalExpectations.BranchMean
import LocalExpectations.BranchLists
import LocalExpectations.ThermalFamilies

/-!
# The gates of a branch satisfy the hypotheses of the theorem on branch means

`exists_branchMean` computes the mean of a local operator in a branch vector whose gates are functions of the
input bits. Its hypotheses are collected in `BranchGates`. This file proves them for the list of gates of a
branch.

* `BranchFams Tl Tc Bf …`: the gates are given by families. For every input the long corrections `Tl`, the
  short corrections `Tc` and the first layers `Bf` form the list of a branch (`BranchList`), with the same
  constants. In one layer the fixed sets of sites overlap at most `m₀` times.
* `exists_branchGates`: such families satisfy `BranchGates`. The decay length is `ξ = Q ρ⁹` (Lemma 4), the
  boundary cost is `κ = 1 / (100 ξ)` (Eq. (59)), and the cones of the short gates have radii at most `Q t + k
  ρ`, where `t` is the largest length of a short correction. The sizes of the small changes have to be at most
  `1 / (Q² ρ¹¹)`. The power `11` is the power `9` of the decay length plus the power `2` in the boundary cost.
* `BranchList.norm_vecMean_sub_le`: the longest corrections can be omitted. They act last, and their product
  is close to one.
* `exists_branchGates_ops`: both results for the list `branchOps` of the measurement. The stages below `j₁`
  are short, the stages from `j₁` to `j₂` are long, and the later stages are omitted. -/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations
open BranchDecay BranchVector

/-! ### Parts of the list of a branch -/

section Parts
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {K K' M k s R R' : ℕ} {c η : ℝ}
  {A B : List (ℕ × List (Gate V q))} {Bs : List (List (Gate V q))}

/-- The corrections that act first. -/
theorem BranchList.of_append_right (h : BranchList dist K M k s R c η (A ++ B) Bs) :
    BranchList dist K M k s R c η B Bs := by
  have hs : ∀ p ∈ B, p ∈ A ++ B := fun p hp => List.mem_append_right _ hp
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.corrections
  refine ⟨⟨fun p hp => a1 p (hs p hp), fun p hp => a2 p (hs p hp), fun p hp => a3 p (hs p hp),
    (List.pairwise_append.mp a4).2.1, fun r hr => le_trans ?_ (a5 r hr), fun p hp => a6 p (hs p hp)⟩,
    fun p hp => h.weak p (hs p hp), h.length_le, h.disjoint, h.diam, h.gates⟩
  refine List.Sublist.sum_le_sum (List.Sublist.filter _ ?_) fun _ _ => Nat.zero_le _
  rw [List.map_append]; exact List.sublist_append_right _ _

/-- Weaker bounds for the diameters. -/
theorem BranchList.mono_diam (h : BranchList dist K M k s R c η B Bs) (hK : K ≤ K') (hR : R ≤ R') :
    BranchList dist K' M k s R' c η B Bs := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.corrections
  exact ⟨⟨a1, a2, fun p hp g hg x hx y hy => (a3 p hp g hg x hx y hy).trans (Nat.mul_le_mul_right _ hK),
    a4, a5, a6⟩, h.weak, h.length_le, h.disjoint,
    fun l hl g hg x hx y hy => (h.diam l hl g hg x hx y hy).trans hR, h.gates⟩

theorem PartsDecay.mono {ξ ξ' : ℝ} {w : Word V q} {gs : List (Gate V q)} (h : PartsDecay dist ξ w gs)
    (hξ : 0 < ξ) (hξ' : ξ ≤ ξ') : PartsDecay dist ξ' w gs := fun hs hsub X Y A B l hA hB hl => by
  refine (h hs hsub X Y A B l hA hB hl).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_))
    (by positivity))
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg l) hξ hξ'

/-- The function `r log r` is increasing. -/
theorem mul_log_le_mul_log {a b : ℕ} (ha : 1 ≤ a) (h : a ≤ b) :
    (a : ℝ) * Real.log a ≤ b * Real.log b ∧ 0 ≤ (a : ℝ) * Real.log a := by
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (a : ℝ) ≤ b := by exact_mod_cast h
  have h3 := Real.log_nonneg h1
  exact ⟨mul_le_mul h2 (Real.log_le_log (by linarith) h2) h3 (by linarith), mul_nonneg (by linarith) h3⟩

/-- **Omitting the longest corrections** of a branch. They act last. If all of them have lengths at least `t`
and if there are at most `n` such gates, then every mean changes by at most `8 n e^{-c t log t}`. -/
theorem BranchList.norm_vecMean_sub_le (h : BranchList dist K M k s R c η (A ++ B) Bs) (hc : 0 ≤ c) {t n : ℕ}
    (ht : 1 ≤ t) (hA : ∀ p ∈ A, t ≤ p.1) (hn : (A.map Prod.snd).flatten.length ≤ n)
    (hsmall : n * Real.exp (-(c * (t * Real.log t))) ≤ 1) (w : Word V q) (O : Op V q) :
    ‖vecMean (gprod (branchGates (A ++ B) Bs) *ᵥ Pi.single w 1) O -
        vecMean (gprod (branchGates B Bs) *ᵥ Pi.single w 1) O‖ ≤
      8 * n * Real.exp (-(c * (t * Real.log t))) * ‖O‖ := by
  set y := Real.exp (-(c * (t * Real.log t))) with hy
  have hy0 : 0 ≤ y := (Real.exp_pos _).le
  have e : branchGates (A ++ B) Bs = (A.map Prod.snd).flatten ++ branchGates B Bs := by
    rw [branchGates, branchGates, List.map_append, List.flatten_append, List.append_assoc]
  have h1 : (((A.map Prod.snd).flatten).map Gate.size).sum ≤ n * y := by
    have h2 := List.sum_le_card_nsmul (((A.map Prod.snd).flatten).map Gate.size) y fun a ha => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
      obtain ⟨l, hl, hg'⟩ := List.mem_flatten.mp hg
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
      refine (h.weak p (List.mem_append_left _ hp) g hg').trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
      exact mul_le_mul_of_nonneg_left (mul_log_le_mul_log ht (hA p hp)).1 hc
    rw [List.length_map, nsmul_eq_mul] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hy0)
  have h3 := norm_gprod_sub_one_le (A.map Prod.snd).flatten
  rw [e, gprod_append, ← mulVec_mulVec]
  refine (norm_vecMean_mulVec_sub_le _ (NearList.gprod_mulVec_ne _ w) O).trans ?_
  have hny : 0 ≤ (n : ℝ) * y := mul_nonneg (Nat.cast_nonneg n) hy0
  have h4 := Real.abs_exp_sub_one_le (x := n * y) (by rw [abs_of_nonneg hny]; exact hsmall)
  rw [abs_of_nonneg hny] at h4
  have h5 : ‖gprod (A.map Prod.snd).flatten - 1‖ ≤ 2 * (n * y) :=
    h3.trans ((sub_le_sub_right (Real.exp_le_exp.mpr h1) 1).trans ((le_abs_self _).trans h4))
  calc 4 * ‖gprod (A.map Prod.snd).flatten - 1‖ * ‖O‖ ≤ 4 * (2 * (n * y)) * ‖O‖ := by gcongr
    _ = _ := by ring

end Parts

/-! ### The gates of a branch as families -/

section Families
variable {L : ℕ} [NeZero L] {W : Type*} [Fintype W] [DecidableEq W] {𝒳 : Bits L} {pos : W → Site L} {q : ℕ}
  [NeZero q] {dL d : ℕ} {AL εL A ε : ℝ}

/-- Layers with the diameters `K r` in the place of the lengths `r`. -/
def withDiam {E : Type*} (K : ℕ) (Ts : List (ℕ × List E)) : List (ℕ × List E) :=
  Ts.map fun p => (K * p.1, p.2)

/-- The layers with their lengths at one input. -/
def lengthsAt (Ts : List (ℕ × List (GateFam 𝒳 pos q d A ε))) (x : 𝒳.Cfg) : List (ℕ × List (Gate W q)) :=
  Ts.map fun p => (p.1, gatesAt p.2 x)

/-- **The gates of a branch as families.** The long corrections `Tl` act last, then come the short corrections
`Tc` and the first layers `Bf`. For every input they form the list of a branch, with the same constants. The
numbers `K` and `ρ` also bound the fixed sets of sites. In one short layer a site lies in the sets of at most
`m₀` families. -/
structure BranchFams (Tl : List (ℕ × List (GateFam 𝒳 pos q dL AL εL)))
    (Tc : List (ℕ × List (GateFam 𝒳 pos q d A ε)))
    (Bf : List (List (GateFam 𝒳 pos q d A ε))) (K M k s ρ m₀ : ℕ) (c η : ℝ) : Prop where
  list : ∀ x, BranchList (posDist pos) K M k s ρ c η (lengthsAt Tl x ++ lengthsAt Tc x) (layersAt Bf x)
  diam_long : ∀ p ∈ Tl, ∀ g ∈ p.2, DiamLE g.sites (K * p.1)
  diam_short : ∀ p ∈ Tc, ∀ g ∈ p.2, DiamLE g.sites (K * p.1)
  diam_first : ∀ l ∈ Bf, ∀ g ∈ l, DiamLE g.sites ρ
  overlap_short : ∀ p ∈ Tc, ∀ y, (p.2.filter fun g => y ∈ g.sites).length ≤ m₀
  overlap_first : ∀ l ∈ Bf, ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ m₀

/-- The number of the families in one layer whose patches meet a given patch. -/
def crowdBound (m₀ ℓ d : ℕ) : ℕ := m₀ * (4 * (2 * ℓ + d) + 1) ^ 2

variable {Tl : List (ℕ × List (GateFam 𝒳 pos q dL AL εL))} {Tc : List (ℕ × List (GateFam 𝒳 pos q d A ε))}
  {Bf : List (List (GateFam 𝒳 pos q d A ε))} {K M k s ρ m₀ : ℕ} {c η : ℝ}

omit [NeZero L] [NeZero q] in
theorem gatesAt_withDiam (K : ℕ) (Ts : List (ℕ × List (GateFam 𝒳 pos q d A ε))) (x : 𝒳.Cfg) :
    gatesAt (allOf (withDiam K Ts)) x = ((lengthsAt Ts x).map Prod.snd).flatten := by
  rw [gatesAt, allOf, withDiam, lengthsAt, List.map_flatten, List.map_map, List.map_map, List.map_map]
  rfl

omit [NeZero L] [NeZero q] in
theorem gatesAt_branchLayers (K ρ : ℕ) (Tc : List (ℕ × List (GateFam 𝒳 pos q d A ε)))
    (Bf : List (List (GateFam 𝒳 pos q d A ε))) (x : 𝒳.Cfg) :
    gatesAt (allOf (branchLayers K ρ Tc Bf)) x = branchGates (lengthsAt Tc x) (layersAt Bf x) :=
  map_allOf_branchLayers K ρ (fun g : GateFam 𝒳 pos q d A ε => g.gate x) Tc Bf

omit [NeZero L] in
/-- The vector of the families is the vector of the list. -/
theorem branchVec_eq (Tl : List (ℕ × List (GateFam 𝒳 pos q dL AL εL)))
    (Tc : List (ℕ × List (GateFam 𝒳 pos q d A ε)))
    (Bf : List (List (GateFam 𝒳 pos q d A ε))) (K ρ : ℕ) (x : 𝒳.Cfg) :
    branchVec (withDiam K Tl) (branchLayers K ρ Tc Bf) x =
      gprod (branchGates (lengthsAt Tl x ++ lengthsAt Tc x) (layersAt Bf x)) *ᵥ Pi.single 0 1 := by
  rw [branchVec, gatesAt_withDiam, gatesAt_branchLayers, branchGates, branchGates, List.map_append,
    List.flatten_append, List.append_assoc]

omit [NeZero L] [NeZero q] in
theorem GateFam.dist_le_of_mem_reg {g : GateFam 𝒳 pos q d A ε} {r : ℕ} (h : DiamLE g.sites r) :
    ∀ x ∈ g.reg, ∀ y ∈ g.reg, posDist pos x y ≤ r := fun _ hx _ hy =>
  h _ (mem_spinsAt.mp hx) _ (mem_spinsAt.mp hy)

omit [NeZero L] [NeZero q] in
theorem GateFam.centre_eq_core (g : GateFam 𝒳 pos q d A ε) : g.centre = Normal.core g.sites := by
  unfold GateFam.centre Normal.core
  split_ifs <;> rfl

omit [NeZero q] in
/-- In one layer few patches meet a given patch. -/
theorem length_patch_conflicts_le {l : List (GateFam 𝒳 pos q d A ε)}
    (hl : ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ m₀) (ℓ : ℕ) (g : GateFam 𝒳 pos q d A ε) :
    (l.filter fun h => ¬ Disjoint (g.patch ℓ) (h.patch ℓ)).length ≤ crowdBound m₀ ℓ d := by
  have h1 := Normal.length_conflicts_le (sites := GateFam.sites) hl (2 * ℓ + d) g
  simpa only [GateFam.patch, GateFam.centre_eq_core, crowdBound] using h1

end Families

/-! ### The constants -/

/-- The constant of the gates of a branch. -/
def gatesConst (K M k N₀ : ℕ) : ℕ := branchConst K M k (4 * N₀) 2 +
  12800 * N₀ * (1 + k + K * M) ^ 2 * (k + M) + K * M + 10

section Constants
variable {K M k N₀ s ρ : ℕ} {c η : ℝ}

/-- The conditions on the sizes, in the form in which they are used. -/
theorem gatesConst_spec (hρ : 1 ≤ ρ)
    (h1 : (gatesConst K M k N₀ ^ 2 * ρ ^ 11 : ℕ) * η ≤ 1) (hη : 0 ≤ η)
    (h2 : (gatesConst K M k N₀ ^ 2 * ρ ^ 11 : ℕ) * Real.exp (-(c / 2 * (s * Real.log s))) ≤ 1) :
    (0 : ℝ) < (gatesConst K M k N₀ * ρ ^ 9 : ℕ) ∧ (0 : ℝ) < decayLength K M k (4 * N₀) 2 ρ ∧
    (decayLength K M k (4 * N₀) 2 ρ : ℝ) ≤ (gatesConst K M k N₀ * ρ ^ 9 : ℕ) ∧
    decayLength K M k (4 * N₀) 2 ρ * η ≤ 1 ∧
    decayLength K M k (4 * N₀) 2 ρ * Real.exp (-(c / 2 * (s * Real.log s))) ≤ 1 ∧
    η ≤ 1 / 10 ∧ Real.exp (-(c / 2 * (s * Real.log s))) ≤ 1 / 10 ∧
    Normal.edgeCost N₀ K M k s ρ c η ≤ 1 / (100 * (gatesConst K M k N₀ * ρ ^ 9 : ℕ)) := by
  set e := Real.exp (-(c / 2 * (s * Real.log s))) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  set Q := gatesConst K M k N₀ with hQ
  have hQb : branchConst K M k (4 * N₀) 2 ≤ Q := by rw [hQ, gatesConst]; omega
  have hQ10 : 10 ≤ Q := by rw [hQ, gatesConst]; omega
  have hQe : 12800 * N₀ * (1 + k + K * M) ^ 2 * (k + M) ≤ Q := by rw [hQ, gatesConst]; omega
  have hQ1 : 1 ≤ branchConst K M k (4 * N₀) 2 := one_le_branchConst
  have hρ9 : 1 ≤ ρ ^ 9 := Nat.one_le_pow _ _ hρ
  have hρ11 : ρ ^ 9 ≤ ρ ^ 11 := Nat.pow_le_pow_right hρ (by norm_num)
  have hd : decayLength K M k (4 * N₀) 2 ρ = branchConst K M k (4 * N₀) 2 * ρ ^ 9 := rfl
  have hdQ : decayLength K M k (4 * N₀) 2 ρ ≤ Q * ρ ^ 9 := hd ▸ Nat.mul_le_mul_right _ hQb
  have hQQ : Q * ρ ^ 9 ≤ Q ^ 2 * ρ ^ 11 := Nat.mul_le_mul (by nlinarith) hρ11
  have h10 : 10 ≤ Q ^ 2 * ρ ^ 11 := le_trans (by nlinarith) hQQ
  have hdT : (decayLength K M k (4 * N₀) 2 ρ : ℝ) ≤ (Q ^ 2 * ρ ^ 11 : ℕ) := by exact_mod_cast hdQ.trans hQQ
  have h10' : (10 : ℝ) ≤ (Q ^ 2 * ρ ^ 11 : ℕ) := by exact_mod_cast h10
  have hsm : ∀ {y : ℝ}, 0 ≤ y → (Q ^ 2 * ρ ^ 11 : ℕ) * y ≤ 1 → y ≤ 1 / 10 := fun {y} hy h => by nlinarith
  refine ⟨by exact_mod_cast (by positivity : 0 < Q * ρ ^ 9), by
    rw [hd]; exact_mod_cast (by positivity : 0 < branchConst K M k (4 * N₀) 2 * ρ ^ 9), by exact_mod_cast hdQ,
    (mul_le_mul_of_nonneg_right hdT hη).trans h1, (mul_le_mul_of_nonneg_right hdT he0).trans h2,
    hsm hη h1, hsm he0 h2, ?_⟩
  -- the boundary cost
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hρ0 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hQe' : 12800 * (N₀ : ℝ) * (1 + k + K * M) ^ 2 * (k + M) ≤ Q := by exact_mod_cast hQe
  rw [le_div_iff₀ (by positivity), Normal.edgeCost, ← he]
  push_cast at h1 h2 ⊢
  have h3 : (1 + (k : ℝ) * ρ + K * M) ^ 2 ≤ ((1 + k + K * M) * ρ) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have h4 : (0 : ℝ) ≤ K * M := by positivity
    nlinarith
  have h5 : (Q : ℝ) * (128 * N₀ * (1 + k * ρ + K * M) ^ 2 * (k * η + M * e) * (100 * (Q * ρ ^ 9))) ≤
      Q * 1 := by
    calc (Q : ℝ) * (128 * N₀ * (1 + k * ρ + K * M) ^ 2 * (k * η + M * e) * (100 * (Q * ρ ^ 9)))
        ≤ Q * (128 * N₀ * ((1 + k + K * M) * ρ) ^ 2 * (k * η + M * e) * (100 * (Q * ρ ^ 9))) := by gcongr
      _ = 12800 * N₀ * (1 + k + K * M) ^ 2 * (k * (Q ^ 2 * ρ ^ 11 * η) + M * (Q ^ 2 * ρ ^ 11 * e)) := by ring
      _ ≤ 12800 * N₀ * (1 + k + K * M) ^ 2 * (k * 1 + M * 1) := by gcongr
      _ ≤ Q * 1 := by rw [mul_one, mul_one, mul_one]; exact hQe'
  exact le_of_mul_le_mul_left h5 hQ0

end Constants

/-- **The hypotheses of `exists_branchMean` for the gates of a branch.** The number `Q` depends only on the
constants of the list, and `ξ = Q ρ⁹` is the decay length. Let `η` and `e^{-(c/2) s log s}` be at most `1 /
(Q² ρ¹¹)`. Let `t` bound the lengths of the short corrections, and let `r ≥ Q t + k ρ`. Then the families
satisfy `BranchGates`, with the boundary cost `κ = 1 / (100 ξ)`. -/
theorem exists_branchGates (K M k N₀ : ℕ) {c : ℝ} (hc : 0 < c) : ∃ Q s₀ : ℕ, 1 ≤ Q ∧ 1 ≤ s₀ ∧
    ∀ {L : ℕ} [NeZero L] {W : Type*} [Fintype W] [DecidableEq W] {𝒳 : Bits L} {pos : W → Site L} {q : ℕ}
      [NeZero q] {dL d s ρ m₀ t ℓ r : ℕ} {AL εL A ε η : ℝ} {Tl : List (ℕ × List (GateFam 𝒳 pos q dL AL εL))}
      {Tc : List (ℕ × List (GateFam 𝒳 pos q d A ε))} {Bf : List (List (GateFam 𝒳 pos q d A ε))},
      (∀ y, #{w | pos w = y} ≤ N₀) → s₀ ≤ s → 1 ≤ ρ → 0 ≤ η → BranchFams Tl Tc Bf K M k s ρ m₀ c η →
      (Q ^ 2 * ρ ^ 11 : ℕ) * η ≤ 1 → (Q ^ 2 * ρ ^ 11 : ℕ) * Real.exp (-(c / 2 * (s * Real.log s))) ≤ 1 →
      (∀ p ∈ Tc, p.1 ≤ t) → s ≤ t → Q * t + k * ρ ≤ r → 1 ≤ ℓ →
      BranchGates (withDiam K Tl) (branchLayers K ρ Tc Bf) ℓ r (crowdBound m₀ ℓ d) (Q * ρ ^ 9 : ℕ)
        (1 / (100 * (Q * ρ ^ 9 : ℕ))) := by
  obtain ⟨s₁, hs₁, hdecay⟩ := exists_partsDecay 2 hc
  obtain ⟨s₂, hs₂, hedge⟩ := Normal.exists_edge_le hc
  refine ⟨gatesConst K M k N₀, max s₁ s₂, by rw [gatesConst]; omega, hs₁.trans (le_max_left _ _),
    fun {L} _ {W} _ _ {𝒳 pos q} _ {dL d s ρ m₀ t ℓ r AL εL A ε η Tl Tc Bf} hN₀ hs hρ hη h h1 h2 ht hst
      hr hℓ => ?_⟩
  obtain ⟨hξ0, hξ0', hξ, h3, h4, h5, h6, h7⟩ := gatesConst_spec hρ h1 hη h2
  set Q := gatesConst K M k N₀ with hQ
  have hdist := isDist_posDist pos
  have hs1 : 1 ≤ s := (hs₁.trans (le_max_left _ _)).trans hs
  have hKM : K * M ≤ Q := by rw [hQ, gatesConst]; omega
  -- the corrections are small
  have hweak : ∀ x, ∀ p ∈ lengthsAt Tl x ++ lengthsAt Tc x, ∀ g ∈ p.2, g.size ≤ 1 / 10 :=
      fun x p hp g hg => by
    refine ((h.list x).weak p hp g hg).trans (le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) h6)
    obtain ⟨h8, h9⟩ := mul_log_le_mul_log hs1 ((h.list x).corrections.le_len p hp)
    nlinarith
  have hshort := fun x => (h.list x).of_append_right
  -- the regions
  have hTr : ∀ p ∈ Tc, ∀ g ∈ p.2, ∀ x : 𝒳.Cfg, (g.gate x).supp ⊆ g.reg ∧ ∀ a ∈ g.reg, ∀ b ∈ g.reg,
      posDist pos a b ≤ K * p.1 := fun p hp g hg x =>
    ⟨g.supp x, g.dist_le_of_mem_reg (h.diam_short p hp g hg)⟩
  have hBr : ∀ l ∈ Bf, ∀ g ∈ l, ∀ x : 𝒳.Cfg, (g.gate x).supp ⊆ g.reg ∧ ∀ a ∈ g.reg, ∀ b ∈ g.reg,
      posDist pos a b ≤ ρ := fun l hl g hg x => ⟨g.supp x, g.dist_le_of_mem_reg (h.diam_first l hl g hg)⟩
  have hlayS : ∀ x, Layers (posDist pos) GateFam.reg (fun g : GateFam 𝒳 pos q d A ε => g.gate x)
      (branchLayers K ρ Tc Bf) := fun x =>
    (hshort x).layers (fun p hp g hg => hTr p hp g hg x) fun l hl g hg => hBr l hl g hg x
  have hdec : ∀ x, PartsDecay (posDist pos) (Q * ρ ^ 9 : ℕ) 0
      (gatesAt (allOf (withDiam K Tl)) x ++ gatesAt (allOf (branchLayers K ρ Tc Bf)) x) := fun x => by
    have h8 := hdecay hdist (card_distBall_posDist_le hN₀) ((le_max_left _ _).trans hs) hρ hη (h.list x)
      h3 h4 0
    have e : gatesAt (allOf (withDiam K Tl)) x ++ gatesAt (allOf (branchLayers K ρ Tc Bf)) x =
        branchGates (lengthsAt Tl x ++ lengthsAt Tc x) (layersAt Bf x) := by
      rw [gatesAt_withDiam, gatesAt_branchLayers, branchGates, branchGates, List.map_append,
        List.flatten_append, List.append_assoc]
    rw [e]
    exact h8.mono hξ0' hξ
  refine ⟨fun x => ?_, hdec, fun g hg x => ?_, ⟨fun m hm x => ?_, fun x => ?_, fun g hg x => ?_,
    fun x w => ?_, fun x l hl C hC => ?_, fun m hm m₁ g m₂ e => ?_⟩⟩
  · -- the layers
    refine ⟨fun p hp => ?_, fun p hp i hi => ?_, fun p hp i hi => ?_⟩ <;>
      rcases List.mem_append.mp hp with hp | hp <;> obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    · obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp'
      have h8 := (h.list x).corrections.disjoint _ (List.mem_append_left _ (List.mem_map_of_mem hp₀))
      simpa only [List.map_map] using h8
    · have h8 := (hlayS x).disjoint p' hp'
      simpa only [List.map_map] using h8
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hi; exact g.supp x
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hi; exact g.supp x
    · obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hi
      exact g.dist_le_of_mem_reg (h.diam_long p₀ hp₀ g hg)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hi
      exact (hlayS x).diam p' hp' g hg
  · -- the long gates are small
    obtain ⟨p, hp, hg'⟩ := mem_allOf.mp hg
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    exact Or.inr ((hweak x _ (List.mem_append_left _ (List.mem_map_of_mem hp₀)) _
      (List.mem_map_of_mem hg')).trans (by norm_num))
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    exact (hlayS x).disjoint p hp
  · exact (hdec x).sublist (List.sublist_append_right _ _)
  · -- the short gates are unitary or small
    obtain ⟨p, hp, hg'⟩ := mem_allOf.mp (show g ∈ allOf (branchLayers K ρ Tc Bf) from hg)
    rcases List.mem_append.mp hp with hp | hp <;> obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    · exact Or.inr (hweak x _ (List.mem_append_right _ (List.mem_map_of_mem hp₀)) _ (List.mem_map_of_mem hg'))
    · exact ((h.list x).gates _ (List.mem_map_of_mem hp₀) _ (List.mem_map_of_mem hg')).imp id
        fun h => h.trans h5
  · -- the cones
    refine ((hlayS x).reach_subset hdist w).trans (distBall_mono (le_trans ?_ hr))
    rw [sum_branchLayers]
    have h8 : (Tc.map Prod.fst).sum ≤ M * t := by
      have h9 := (hshort x).corrections.sum_len t hst
      have e : (lengthsAt Tc x).map Prod.fst = Tc.map Prod.fst := by rw [lengthsAt, List.map_map]; rfl
      rw [e, List.filter_eq_self.mpr fun a ha => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        simpa using ht p hp] at h9
      exact h9
    have h9 : Bf.length ≤ k := by
      have h10 := (h.list x).length_le
      rwa [layersAt, List.length_map] at h10
    refine Nat.add_le_add ((Nat.mul_le_mul_left K h8).trans ?_) (Nat.mul_le_mul_right ρ h9)
    rw [← mul_assoc]; exact Nat.mul_le_mul_right t hKM
  · -- the boundary
    refine (hedge hN₀ ((le_max_right _ _).trans hs) hη (hshort x) (fun p hp g hg => hTr p hp g hg x)
      (fun l hl g hg => hBr l hl g hg x) (show l.Sublist (allOf (branchLayers K ρ Tc Bf)) from hl)
      C hC ℓ hℓ).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h7 (Nat.cast_nonneg ℓ)))
  · -- the patches
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    have h8 : ∀ y, (p.2.filter fun g => y ∈ g.sites).length ≤ m₀ := by
      rcases List.mem_append.mp hp with hp | hp <;> obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      exacts [h.overlap_short p₀ hp₀, h.overlap_first p₀ hp₀]
    refine length_patch_conflicts_le
      (fun y => le_trans (List.Sublist.length_le (List.Sublist.filter _ ?_)) (h8 y)) ℓ g
    exact e ▸ (List.sublist_cons_self g m₂).trans (List.sublist_append_right m₁ _)

/-! ### Stages -/

section Stages
variable {E E' : Type*} {len : ℕ → ℕ} {T : ℕ → List (List E)} {a m n : ℕ}

/-- The layers of the stages `a ≤ j < n` with the lengths `len j`, the last stage first. -/
def stagePart (len : ℕ → ℕ) (T : ℕ → List (List E)) (a : ℕ) : ℕ → List (ℕ × List E)
  | 0 => []
  | n + 1 => if a ≤ n then ((T n).map fun l => (len n, l)) ++ stagePart len T a n else []

theorem stagePart_of_le (h : n ≤ a) : stagePart len T a n = [] := by
  cases n with
  | zero => rfl
  | succ n => rw [stagePart, if_neg (by omega)]

theorem stagePart_append (h : a ≤ m) (h' : m ≤ n) :
    stagePart len T a n = stagePart len T m n ++ stagePart len T a m := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    rw [stagePart_of_le (Nat.zero_le _), stagePart_of_le (Nat.zero_le _), List.nil_append]
  | succ n ih =>
    rcases Nat.lt_or_ge n m with h1 | h1
    · obtain rfl : m = n + 1 := by omega
      rw [stagePart_of_le le_rfl, List.nil_append]
    · rw [stagePart, if_pos (h.trans h1), ih h1, stagePart, if_pos h1, List.append_assoc]

theorem stageList_eq_stagePart {L q : ℕ} [NeZero L] (len : ℕ → ℕ)
    (T : ℕ → List (List (Gate (Site L) q))) (n : ℕ) : stageList len T n = stagePart len T 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stageList, stagePart, if_pos (Nat.zero_le _), ih]

/-- The omitted stages come first. -/
theorem stageList_eq_append {L q : ℕ} [NeZero L] (len : ℕ → ℕ) (T : ℕ → List (List (Gate (Site L) q)))
    {a n : ℕ} (h : a ≤ n) : stageList len T n = stagePart len T a n ++ stageList len T a := by
  rw [stageList_eq_stagePart, stagePart_append (Nat.zero_le a) h, stageList_eq_stagePart]

theorem mem_stagePart {p : ℕ × List E} (hp : p ∈ stagePart len T a n) :
    ∃ j, a ≤ j ∧ j < n ∧ p.1 = len j ∧ p.2 ∈ T j := by
  induction n with
  | zero => simp [stagePart] at hp
  | succ n ih =>
    rw [stagePart] at hp
    split_ifs at hp with h
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
        exact ⟨n, h, Nat.lt_succ_self n, rfl, hl⟩
      · obtain ⟨j, h1, h2, h3⟩ := ih hp
        exact ⟨j, h1, h2.trans (Nat.lt_succ_self n), h3⟩
    · simp at hp

/-- Functions of the entries, stage by stage. -/
theorem map_stagePart {f : List E → List E'} {T' : ℕ → List (List E')}
    (h : ∀ j, a ≤ j → j < n → (T j).map f = T' j) :
    (stagePart len T a n).map (fun p => (p.1, f p.2)) = stagePart len T' a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stagePart, stagePart]
    split_ifs with h1
    · rw [List.map_append, ih fun j h2 h3 => h j h2 (h3.trans (Nat.lt_succ_self n)), List.map_map,
        ← h n h1 (Nat.lt_succ_self n), List.map_map]
      rfl
    · rfl

end Stages

/-! ### The actual list -/

/-- Layers on the physical sites as layers on all spins. -/
def liftLayers {L q : ℕ} [NeZero L] (Ls : List (List (Gate (Site L) q))) : List (List (Gate (Spins L) q)) :=
  Ls.map fun l => l.map (extendGate phys)

/-- The corrections of a branch, split into the omitted, the long and the short stages. -/
theorem liftCorrections_branchCorrections {L R q : ℕ} [NeZero L] [NeZero q] {b₁ b₂ : ℝ} (G : Scales L R)
    (H : Interaction L q R b₁) (H' : Interaction L q R b₂) {j₁ j₂ : ℕ} (h₁ : j₁ ≤ j₂) (h₂ : j₂ ≤ G.p) :
    liftCorrections (branchCorrections G H H') =
      liftCorrections (stagePart G.len (G.lengthLayers H) j₂ G.p) ++
        (stagePart G.len (fun j => liftLayers (G.lengthLayers H j)) j₁ j₂ ++
          (stagePart G.len (fun j => liftLayers (G.lengthLayers H j)) 0 j₁ ++
            (liftLayers (roundingLayers G H H' ++ G.physLayers H' 0)).map fun l => (G.s, l))) := by
  have h (a n : ℕ) : liftCorrections (stagePart G.len (G.lengthLayers H) a n) =
      stagePart G.len (fun j => liftLayers (G.lengthLayers H j)) a n := by
    rw [liftCorrections]; exact map_stagePart fun j _ _ => rfl
  rw [branchCorrections, stageList_eq_stagePart, stagePart_append (Nat.zero_le j₂) h₂,
    stagePart_append (n := j₂) (Nat.zero_le j₁) h₁, ← h j₁ j₂, ← h 0 j₁, liftCorrections, liftCorrections,
    liftCorrections, liftCorrections, List.map_append, List.map_append, List.map_append, List.append_assoc,
    List.append_assoc, liftLayers, List.map_map, List.map_map]
  rfl

/-- **The branches of the measurement.** The list `branchOps` has the thermal corrections of the stages `j <
G.p`, the rounding layers, the physical layers and the layers `Bs` of a pattern. The stages `j < j₁` are
short, the stages `j₁ ≤ j < j₂` are long, and the stages `j ≥ j₂` are omitted. Let families be given for the
gates that are kept. Their sets of sites have diameters at most `K₁` times the length, and in one layer they
overlap at most `m₀` times. Then the families satisfy the hypotheses of `exists_branchMean`, and for every
input the omitted stages change every mean by at most `8 n e^{-c t log t}`, where `n` bounds the number of the
omitted gates and `t` is the length of the stage `j₂`. -/
theorem exists_branchGates_ops (R k K₁ : ℕ) : ∃ (K Q : ℕ) (C₀ c : ℝ), K₁ ≤ K ∧ 1 ≤ Q ∧ 1 ≤ C₀ ∧ 0 < c ∧
    ∀ (s : ℕ) (b : ℝ), C₀ * (1 + b) ≤ Real.log s → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {L q : ℕ} [NeZero L] [NeZero q] {b₁ b₂ : ℝ} {𝒳 : Bits L} (H : 𝒳.Cfg → Interaction L q R b₁)
        (H' : 𝒳.Cfg → Interaction L q R b₂) (G : Scales L R), b₁ ≤ b → b₂ ≤ b → G.M = 10000 → G.s = s →
        (∀ x Z, ‖(H x).term Z - (H' x).term Z‖ ≤ ε₀) →
      ∀ {ρ : ℕ} {η : ℝ} {Bs : 𝒳.Cfg → List (List (Gate (Spins L) q))}, (∀ x, PatternLayers k ρ η (Bs x)) →
        1 ≤ ρ → 0 ≤ η → (Q ^ 2 * ρ ^ 11 : ℕ) * η ≤ 1 →
        (Q ^ 2 * ρ ^ 11 : ℕ) * Real.exp (-(c * (s * Real.log s))) ≤ 1 →
      ∀ {dL d m₀ j₁ j₂ : ℕ} {AL εL A ε : ℝ} {Fl : ℕ → List (List (GateFam 𝒳 Spins.pos q dL AL εL))}
        {Fs : ℕ → List (List (GateFam 𝒳 Spins.pos q d A ε))}
        {Cf Bf : List (List (GateFam 𝒳 Spins.pos q d A ε))},
        j₁ ≤ j₂ → j₂ ≤ G.p →
        -- the families are the gates of the list
        (∀ j, j₁ ≤ j → j < j₂ → ∀ x, layersAt (Fl j) x = liftLayers (G.lengthLayers (H x) j)) →
        (∀ j, j < j₁ → ∀ x, layersAt (Fs j) x = liftLayers (G.lengthLayers (H x) j)) →
        (∀ x, layersAt Cf x = liftLayers (roundingLayers G (H x) (H' x) ++ G.physLayers (H' x) 0)) →
        (∀ x, layersAt Bf x = Bs x) →
        -- the sets of sites
        (∀ j, j₁ ≤ j → j < j₂ → ∀ l ∈ Fl j, ∀ g ∈ l, DiamLE g.sites (K₁ * G.len j)) →
        (∀ j, j < j₁ → ∀ l ∈ Fs j, (∀ g ∈ l, DiamLE g.sites (K₁ * G.len j)) ∧
          ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ m₀) →
        (∀ l ∈ Cf, (∀ g ∈ l, DiamLE g.sites (K₁ * s)) ∧ ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ m₀) →
        (∀ l ∈ Bf, (∀ g ∈ l, DiamLE g.sites ρ) ∧ ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ m₀) →
      ∀ {Lg : List (ℕ × List (GateFam 𝒳 Spins.pos q dL AL εL))}
        {Sh : List (ℕ × List (GateFam 𝒳 Spins.pos q d A ε))},
        Lg = withDiam K (stagePart G.len Fl j₁ j₂) →
        Sh = branchLayers K ρ (stagePart G.len Fs 0 j₁ ++ Cf.map fun l => (s, l)) Bf →
        (∀ {ℓ r : ℕ}, Q * G.len j₁ + k * ρ ≤ r → 1 ≤ ℓ →
          BranchGates Lg Sh ℓ r (crowdBound m₀ ℓ d) (Q * ρ ^ 9 : ℕ) (1 / (100 * (Q * ρ ^ 9 : ℕ)))) ∧
        ∀ {n : ℕ}, (∀ x, ((stagePart G.len (G.lengthLayers (H x)) j₂ G.p).map Prod.snd).flatten.length ≤ n) →
          n * Real.exp (-(c * (G.len j₂ * Real.log (G.len j₂)))) ≤ 1 → ∀ (x : 𝒳.Cfg) (O : Op (Spins L) q),
          ‖vecMean (gprod (branchOps G (H x) (H' x) (Bs x)) *ᵥ Pi.single 0 1) O -
              vecMean (branchVec Lg Sh x) O‖ ≤
            8 * n * Real.exp (-(c * (G.len j₂ * Real.log (G.len j₂)))) * ‖O‖ := by
  obtain ⟨K₀, C₁, c₀, hC₁, hc₀, hcorr⟩ := exists_branchCorrections R 10000
  set K := max K₀ K₁ with hK
  obtain ⟨Q, s₀, hQ, hs₀, hgates⟩ := exists_branchGates.{0} K correctionCount k 4 hc₀
  refine ⟨K, Q, max C₁ s₀, c₀ / 2, le_max_right _ _, hQ, hC₁.trans (le_max_left _ _), half_pos hc₀,
    fun s b hs => ?_⟩
  by_cases hb : 0 ≤ b
  swap
  · -- there is no interaction with a negative bound
    exact ⟨1, one_pos, fun H _ _ hb₁ _ _ _ _ =>
      absurd ((Restoration.strength_nonneg (H default)).trans hb₁) hb⟩
  have hs₁ : C₁ * (1 + b) ≤ Real.log s :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hs
  obtain ⟨ε₀, hε₀, hcorr⟩ := hcorr s b hs₁
  refine ⟨ε₀, hε₀, fun {L q} _ _ {b₁ b₂ 𝒳} H H' G hb₁ hb₂ hM hGs hd {ρ η Bs} hB hρ hη h1 h2
    {dL d m₀ j₁ j₂ AL εL A ε Fl Fs Cf Bf} hj hj' hFl hFs hCf hBf dFl dFs dCf dBf {Lg Sh} hLg hSh => ?_⟩
  subst hLg hSh
  have hs₂ : s₀ ≤ s := by
    have h₉ : (s₀ : ℝ) ≤ Real.log s := by
      calc (s₀ : ℝ) ≤ max C₁ s₀ := le_max_right _ _
        _ ≤ max C₁ s₀ * (1 + b) :=
          le_mul_of_one_le_right (by linarith [le_max_left C₁ (s₀ : ℝ)]) (by linarith)
        _ ≤ _ := hs
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at h₉
      have : s₀ ≤ 0 := by exact_mod_cast h₉
      omega
    · have h₁₀ := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr h : (0 : ℝ) < s)
      have : (s₀ : ℝ) ≤ s := by linarith
      exact_mod_cast this
  have hK₀ : K₀ ≤ K := le_max_left _ _
  have hK₁ : K₁ ≤ K := le_max_right _ _
  set Tl := stagePart G.len Fl j₁ j₂ with hTl
  set Tc := stagePart G.len Fs 0 j₁ ++ Cf.map fun l => (s, l) with hTc
  -- the list at one input
  have hlist : ∀ x, liftCorrections (branchCorrections G (H x) (H' x)) =
      liftCorrections (stagePart G.len (G.lengthLayers (H x)) j₂ G.p) ++ (lengthsAt Tl x ++ lengthsAt Tc x) :=
    fun x => by
      rw [liftCorrections_branchCorrections G (H x) (H' x) hj hj', hTc, lengthsAt, lengthsAt, List.map_append]
      have e1 : Tl.map (fun p => (p.1, gatesAt p.2 x)) =
          stagePart G.len (fun j => liftLayers (G.lengthLayers (H x) j)) j₁ j₂ :=
        map_stagePart fun j h h' => hFl j h h' x
      have e2 : (stagePart G.len Fs 0 j₁).map (fun p => (p.1, gatesAt p.2 x)) =
          stagePart G.len (fun j => liftLayers (G.lengthLayers (H x) j)) 0 j₁ :=
        map_stagePart fun j _ h' => hFs j h' x
      have e3 : (Cf.map fun l => (s, l)).map (fun p => (p.1, gatesAt p.2 x)) =
          (liftLayers (roundingLayers G (H x) (H' x) ++ G.physLayers (H' x) 0)).map fun l => (G.s, l) := by
        rw [← hCf x, layersAt, List.map_map, List.map_map, hGs]; rfl
      rw [e1, e2, e3]
  have hfull : ∀ x, BranchList (posDist Spins.pos) K correctionCount k s ρ c₀ η
      (liftCorrections (stagePart G.len (G.lengthLayers (H x)) j₂ G.p) ++ (lengthsAt Tl x ++ lengthsAt Tc x))
        (Bs x) := fun x => by
    obtain ⟨h₇, h₈⟩ := hcorr (H x) (H' x) G hb₁ hb₂ hM hGs (hd x)
    rw [← hlist x]
    exact ((hB x).branchList h₇ h₈).mono_diam hK₀ le_rfl
  have hdiam : ∀ {S : Finset (Site L)} {r : ℕ}, DiamLE S (K₁ * r) → DiamLE S (K * r) := fun h =>
    h.mono (Nat.mul_le_mul_right _ hK₁)
  have hfam : BranchFams Tl Tc Bf K correctionCount k s ρ m₀ c₀ η := by
    refine ⟨fun x => ?_, fun p hp g hg => ?_, fun p hp g hg => ?_, fun l hl => (dBf l hl).1, fun p hp => ?_,
      fun l hl => (dBf l hl).2⟩
    · rw [hBf x]; exact (hfull x).of_append_right
    · obtain ⟨j, h3, h4, h5, h6⟩ := mem_stagePart hp
      rw [h5]; exact hdiam (dFl j h3 h4 p.2 h6 g hg)
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨j, -, h4, h5, h6⟩ := mem_stagePart hp
        rw [h5]; exact hdiam ((dFs j h4 p.2 h6).1 g hg)
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
        exact hdiam ((dCf l hl).1 g hg)
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨j, -, h4, h5, h6⟩ := mem_stagePart hp
        exact (dFs j h4 p.2 h6).2
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
        exact (dCf l hl).2
  have hsj : s ≤ G.len j₁ := hGs ▸ G.s_le_len j₁
  refine ⟨fun {ℓ r} hr hℓ => ?_, fun {n} hn hsmall x O => ?_⟩
  · refine hgates (fun y => (Spins.card_pos y).le) hs₂ hρ hη hfam h1 h2 (fun p hp => ?_) hsj hr hℓ
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨j, -, h4, h5, -⟩ := mem_stagePart hp
      rw [h5]; exact G.len_mono h4.le
    · obtain ⟨l, -, rfl⟩ := List.mem_map.mp hp
      exact hsj
  · -- the omitted stages
    have ht : 1 ≤ G.len j₂ := G.len_pos j₂
    have h3 : Real.exp (-(c₀ * (G.len j₂ * Real.log (G.len j₂)))) ≤
        Real.exp (-(c₀ / 2 * (G.len j₂ * Real.log (G.len j₂)))) :=
      Real.exp_le_exp.mpr (by nlinarith [(mul_log_le_mul_log ht (le_refl (G.len j₂))).2])
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h4 := (hfull x).norm_vecMean_sub_le hc₀.le ht (fun p hp => by
        obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
        obtain ⟨j, h5, -, h6, -⟩ := mem_stagePart hp₀
        exact h6 ▸ G.len_mono h5) (n := n) (by rw [flatten_liftCorrections, List.length_map]; exact hn x)
      ((mul_le_mul_of_nonneg_left h3 hn0).trans hsmall) 0 O
    rw [branchVec_eq, hBf x, branchOps, hlist x]
    exact h4.trans (by gcongr)

end LocalExpectations
