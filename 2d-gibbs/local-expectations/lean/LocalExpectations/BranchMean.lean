import LocalExpectations.NormalizeFamilies
import LocalExpectations.NearList
import LocalExpectations.GridAmplitude

/-!
# The mean of a local operator in a branch vector

This file puts Sections 7.2 to 7.4 together. The branch vector is an ordered product of gates on the blank
word, and the gates are functions of the input bits. The long gates act last. Each of them is one plus a small
word sum. The short gates come in a bounded number of layers and satisfy the hypotheses of Lemma 9.
* Near the operator only the gates near it matter (`NearList.lean`).
* The short gates have the normal form of Lemma 9 (`NormalizeFamilies.lean`).
* So the mean is a quotient of two local computations (`LocalMean.lean`, `GridAmplitude.lean`).

`exists_branchMean` is the result: there is one positive function `D` such that for all operators `O` near a
set `X` the number `⟨O⟩ D` is a local computation, up to a small error.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

/-! ### Near lists of two kinds of gates -/

section Lists
variable {V ι κ : Type*} [Fintype V] [DecidableEq V] {dist : V → V → ℕ} {reg : ι → Finset V} {X : Finset V}

theorem nearLayers_append (R : ℕ) (A B : List (ℕ × List ι)) : nearLayers dist reg X R (A ++ B) =
    nearLayers dist reg X R A ++ nearLayers dist reg X (R + (A.map Prod.fst).sum) B := by
  induction A generalizing R with
  | nil => simp [nearLayers]
  | cons p A ih =>
    rw [List.cons_append, nearLayers, ih, nearLayers, List.cons_append, List.map_cons, List.sum_cons,
      Nat.add_assoc]

theorem nearLayers_map' (f : κ → ι) (R : ℕ) (Ls : List (ℕ × List κ)) :
    nearLayers dist reg X R (Ls.map fun p => (p.1, p.2.map f)) =
      (nearLayers dist (fun k => reg (f k)) X R Ls).map fun p => (p.1, p.2.map f) := by
  induction Ls generalizing R with
  | nil => rfl
  | cons p Ls ih =>
    rw [List.map_cons, nearLayers, ih, nearLayers, List.map_cons, List.filter_map]
    rfl

theorem allOf_append (A B : List (ℕ × List ι)) : allOf (A ++ B) = allOf A ++ allOf B := by
  rw [allOf, List.map_append, List.flatten_append]; rfl

theorem allOf_map (f : κ → ι) (Ls : List (ℕ × List κ)) :
    allOf (Ls.map fun p => (p.1, p.2.map f)) = (allOf Ls).map f := by
  rw [allOf, allOf, List.map_flatten, List.map_map, List.map_map]; rfl

end Lists

variable {L : ℕ} [NeZero L] {W : Type*} [Fintype W] [DecidableEq W] {𝒳 : Bits L} {pos : W → Site L} {q : ℕ}
  [NeZero q] {dL d : ℕ} {AL εL A ε : ℝ}

/-! ### Parts of short layers -/

theorem ShortLayers.sublist {ls ls' : List (List (GateFam 𝒳 pos q d A ε))} {ℓ r N : ℕ} {ξ κ : ℝ}
    (h : ShortLayers ls ℓ r N ξ κ) (hs : List.Forall₂ List.Sublist ls' ls) : ShortLayers ls' ℓ r N ξ κ := by
  have hflat : ls'.flatten.Sublist ls.flatten := by
    clear h
    induction hs with
    | nil => exact List.Sublist.slnil
    | cons h1 _ ih => rw [List.flatten_cons, List.flatten_cons]; exact h1.append ih
  have hmem : ∀ m' ∈ ls', ∃ m ∈ ls, m'.Sublist m := by
    clear h hflat
    induction hs with
    | nil => intro m' hm'; simp at hm'
    | cons h1 _ ih =>
      intro m' hm'
      rcases List.mem_cons.mp hm' with rfl | hm'
      · exact ⟨_, List.mem_cons_self, h1⟩
      · obtain ⟨m, hm, h2⟩ := ih m' hm'
        exact ⟨m, List.mem_cons_of_mem _ hm, h2⟩
  have hgates : ∀ x, (gatesAt ls'.flatten x).Sublist (gatesAt ls.flatten x) := fun x => hflat.map _
  refine ⟨fun m' hm' x => ?_, fun x => (h.decay x).sublist (hgates x),
    fun g hg => h.near_one g (hflat.subset hg),
    fun x w => (BranchDecay.reach_mono (hgates x) Subset.rfl).trans (h.cone x w),
    fun x l hl => h.edge x l (hl.trans hflat), fun m' hm' m₁ g m₂ e => ?_⟩
  · obtain ⟨m, hm, h1⟩ := hmem m' hm'
    exact (h.disjoint m hm x).sublist (h1.map _)
  · obtain ⟨m, hm, h1⟩ := hmem m' hm'
    subst e
    obtain ⟨a, b, rfl, -, h2⟩ := List.append_sublist_iff.mp h1
    obtain ⟨c, e, rfl, hg, h3⟩ := List.cons_sublist_iff.mp h2
    obtain ⟨c₁, c₂, rfl⟩ := List.append_of_mem hg
    have h4 := h.crowd _ hm (a ++ c₁) g (c₂ ++ e) (by simp)
    refine le_trans (List.Sublist.length_le (List.Sublist.filter _ ?_)) h4
    exact h3.trans (List.sublist_append_right _ _)

/-! ### The gates of a branch -/

/-- The fixed set of spins of a long or a short gate. -/
def gateReg : GateFam 𝒳 pos q dL AL εL ⊕ GateFam 𝒳 pos q d A ε → Finset W := Sum.elim GateFam.reg GateFam.reg

/-- A long or a short gate at one input. -/
def gateAt (x : 𝒳.Cfg) : GateFam 𝒳 pos q dL AL εL ⊕ GateFam 𝒳 pos q d A ε → Gate W q :=
  Sum.elim (fun g => g.gate x) fun g => g.gate x

/-- All layers, the long ones first. -/
def branchLayersOf (Lg : List (ℕ × List (GateFam 𝒳 pos q dL AL εL)))
    (Sh : List (ℕ × List (GateFam 𝒳 pos q d A ε))) :
    List (ℕ × List (GateFam 𝒳 pos q dL AL εL ⊕ GateFam 𝒳 pos q d A ε)) :=
  (Lg.map fun p => (p.1, p.2.map Sum.inl)) ++ Sh.map fun p => (p.1, p.2.map Sum.inr)

/-- The branch vector, up to a number. -/
def branchVec (Lg : List (ℕ × List (GateFam 𝒳 pos q dL AL εL))) (Sh : List (ℕ × List (GateFam 𝒳 pos q d A ε)))
    (x : 𝒳.Cfg) : Word W q → ℂ := gprod (gatesAt (allOf Lg) x ++ gatesAt (allOf Sh) x) *ᵥ Pi.single 0 1

omit [NeZero L] [NeZero q] in
theorem allOf_branchLayersOf (Lg : List (ℕ × List (GateFam 𝒳 pos q dL AL εL)))
    (Sh : List (ℕ × List (GateFam 𝒳 pos q d A ε))) (x : 𝒳.Cfg) :
    (allOf (branchLayersOf Lg Sh)).map (gateAt x) = gatesAt (allOf Lg) x ++ gatesAt (allOf Sh) x := by
  rw [branchLayersOf, allOf_append, allOf_map, allOf_map, List.map_append, List.map_map, List.map_map]
  rfl

/-- **The hypotheses on the gates of a branch.** For every input all ordered parts have correlations that
decay with the length `ξ`. The short gates satisfy the hypotheses of Lemma 9. -/
structure BranchGates (Lg : List (ℕ × List (GateFam 𝒳 pos q dL AL εL)))
    (Sh : List (ℕ × List (GateFam 𝒳 pos q d A ε)))
    (ℓ r Nc : ℕ) (ξ κ : ℝ) : Prop where
  layers : ∀ x, Layers (posDist pos) gateReg (gateAt x) (branchLayersOf Lg Sh)
  decay : ∀ x, PartsDecay (posDist pos) ξ 0 (gatesAt (allOf Lg) x ++ gatesAt (allOf Sh) x)
  weak : ∀ g ∈ allOf Lg, ∀ x, (g.gate x).IsUnitary ∨ (g.gate x).size ≤ 1 / 2
  short : ShortLayers (Sh.map Prod.snd) ℓ r Nc ξ κ

/-- **The mean of a local operator in a branch vector.** Here `X` is the set of spins near which the operators
act, `R` is the radius of the near list, `n` bounds the number of gates in the near list, words have at most
`Nw` letters, and `w` is the pitch of the grid. The number of classes of the short gates is `kc`. -/
theorem exists_branchMean {Lg : List (ℕ × List (GateFam 𝒳 pos q dL AL εL))}
    {Sh : List (ℕ × List (GateFam 𝒳 pos q d A ε))}
    {ℓ r Nc N₀ : ℕ} {ξ κ : ℝ} (h : BranchGates Lg Sh ℓ r Nc ξ κ) (hN₀ : ∀ y, #{w | pos w = y} ≤ N₀)
    -- the normal form
    (hA : 2 ≤ A) (hε : 0 ≤ ε) (hℓ : 1 ≤ ℓ) (hℓ' : 4 * d + 2 * r ≤ ℓ) (hξ : 0 < ξ)
    (hκ : 100 * κ * ξ ≤ 1) {kc : ℕ}
    (hkc : Sh.length * (Nc + 1) ≤ kc)
    (hlow : A ^ (108 * kc + 36) * ε ≤ Real.exp (-(ℓ / (3 * ξ))) / 20)
    -- the letters
    {ρ₀ ρ' : ℕ} {A₀ A' Λ μ P M δ : ℝ} (hA₀ : 0 ≤ A₀) (hρ' : ρ₀ + 2 * (kc * patchDiam ℓ d) ≤ ρ')
    (hρ'' : patchDiam ℓ d + 2 * (kc * patchDiam ℓ d) ≤ ρ') (hA' : A₀ * A ^ conjExp kc ℓ d ρ₀ ≤ A')
    (hA'' : A ^ (45 * kc + 15 + conjExp kc ℓ d (patchDiam ℓ d)) / corrBound N₀ d ℓ ξ ≤ A') (hA1 : 1 ≤ A')
    (hΛ : 1 < Λ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hδ : 0 ≤ δ) (hPc : corrBound N₀ d ℓ ξ * Λ ≤ P) (hMμ : μ ≤ M)
    (hlong : ∀ g ∈ allOf Lg, NearWords 𝒳 pos ρ₀ A₀ Λ μ P M δ fun x => (g.gate x).op - 1)
    -- the near list
    (X : Finset W) (R : ℕ) {n : ℕ}
    (hn : (allOf (nearLayers (posDist pos) gateReg X R (branchLayersOf Lg Sh))).length ≤ n)
    (hP : n * (P + δ) ≤ 1 / 8) (hM : n * M ≤ 1 / 2)
    -- the words and the grid
    {Nw w : ℕ} (hw : 1 ≤ w) (hρw : ρ' ≤ 4 * w) :
    ∃ D : 𝒳.Cfg → ℝ, (∀ x, 1 / 2 ≤ D x ∧ D x ≤ 4) ∧ ∀ {K₁ K₂ : ℝ}, 1 ≤ K₁ → 1 ≤ K₂ → ∀ {O : 𝒳.Cfg → Op W q},
      NearWords 𝒳 pos ρ₀ A₀ Λ μ K₁ K₂ 0 O → (∀ x, ‖O x‖ ≤ 1) → (∀ x, SupportedOn X (O x)) →
      ∃ (k : ℕ) (g : 𝒳.Cfg → ℂ), (k : ℝ) ≤ 4 * K₂ * (1 / μ) ^ Nw ∧
        LocalSum 𝒳 (4 * w) (A' ^ Nw) (4 * K₁)
          (k * q ^ (2 * (N₀ * (2 * ρ' + 1) ^ 2) * (4 * ρ' * Nw / w))) Nw g ∧
        ∀ x, ‖vecMean (branchVec Lg Sh x) (O x) * (D x : ℂ) - g x‖ ≤
          16 * K₁ * (n * δ + (1 / Λ) ^ (Nw + 1)) +
            4 * ((allOf (branchLayersOf Lg Sh)).length * (6 * (2 + 3 * #X) * Real.exp (-(R / ξ)))) := by
  classical
  -- the two parts of the near list
  set R' : ℕ := R + (Lg.map Prod.fst).sum with hR'
  set nL := nearLayers (posDist pos) GateFam.reg X R Lg with hnL
  set nS := nearLayers (posDist pos) GateFam.reg X R' Sh with hnS
  have hnear : nearLayers (posDist pos) gateReg X R (branchLayersOf Lg Sh) = branchLayersOf nL nS := by
    rw [branchLayersOf, nearLayers_append, nearLayers_map', nearLayers_map']
    have e : (Lg.map fun p => (p.1, p.2.map (Sum.inl (β := GateFam 𝒳 pos q d A ε)))).map Prod.fst =
        Lg.map Prod.fst := by
      rw [List.map_map]; rfl
    rw [e]
    rfl
  rw [hnear] at hn
  have hlen : (allOf (branchLayersOf nL nS)).length = (allOf nL).length + (allOf nS).length := by
    rw [branchLayersOf, allOf_append, allOf_map, allOf_map, List.length_append, List.length_map,
      List.length_map]
  -- the normal form of the short part
  have hSsub : List.Forall₂ List.Sublist (nS.map Prod.snd) (Sh.map Prod.snd) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact (nearLayers_sublist X R' Sh).imp fun _ _ h => h.2
  obtain ⟨cs, hcs, hcsG, hcsn, hcsv⟩ := (h.short.sublist hSsub).exists_classes
  have hkcs : cs.length ≤ kc := by
    rw [hcs, List.length_map,
      (nearLayers_sublist (dist := posDist pos) (reg := GateFam.reg) X R' Sh).length_eq]
    exact hkc
  have hA1' : 1 ≤ A := by linarith
  have hcol : cs.length * patchDiam ℓ d ≤ kc * patchDiam ℓ d := Nat.mul_le_mul_right _ hkcs
  have hexp : ∀ ρ₀ : ℕ, conjExp cs.length ℓ d ρ₀ ≤ conjExp kc ℓ d ρ₀ := fun ρ₀ => by
    unfold conjExp; gcongr
  obtain ⟨U, Gc, hU, hGlen, hconj, hGw, hGv⟩ := exists_normal_family hcsG hN₀ hA hε hℓ hℓ' hξ hκ (le_trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA1' (by omega)) hε) hlow)
  -- the factors
  set F : List (𝒳.Cfg → Op W q) := (allOf nL).map fun g x => (g.gate x).op - 1 with hF
  have hFlen : F.length + Gc.length ≤ n := by
    rw [hF, List.length_map, hGlen, hcsn]
    exact hlen ▸ hn
  have hsubL : (allOf nL).Sublist (allOf Lg) := allOf_sublist (nearLayers_sublist X R Lg)
  have hcb : 0 < corrBound N₀ d ℓ ξ := by rw [corrBound]; positivity
  have hP0 : 0 ≤ P := (mul_nonneg hcb.le (by linarith)).trans hPc
  have hM0 : 0 ≤ M := hμ.le.trans hMμ
  have hgrid : GridBound 𝒳 pos q ρ' A' Nw (4 * w) (A' ^ Nw)
      (q ^ (2 * (N₀ * (2 * ρ' + 1) ^ 2) * (4 * ρ' * Nw / w))) Nw :=
    fun l hl => Letter.localSum_prod l hl hA1 hw hρw hN₀
  have hconj' := hconj (ρ₀ := ρ₀) (ρ' := ρ') hA₀ (by omega)
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1' (hexp _)) hA₀).trans hA')
  obtain ⟨D, hD, hmean⟩ := exists_unnormalized (v := branchVec nL nS) hgrid (one_le_pow₀ hA1) hΛ hμ hμ1 hP0
    hM0 hδ hP hM hU hconj' F Gc hFlen
    (fun f hf => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      exact hlong g (hsubL.subset hg))
    (fun g hg => (hGw g hg (by linarith) (by omega) (le_trans (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hA1' (by have := hexp (patchDiam ℓ d); omega)) hcb.le) hA'')).mono hPc hMμ hδ)
    (fun x => by
      obtain ⟨c, hc, hv⟩ := hGv x
      refine ⟨c, hc, ?_⟩
      have e1 : gprod (gatesAt (allOf nS) x) *ᵥ Pi.single 0 1 =
          gprod (gatesAt cs.flatten x) *ᵥ Pi.single 0 1 := by
        rw [hcsv x]; rfl
      have e2 : gprod (gatesAt (allOf nL) x) = (F.map fun f => 1 + f x).prod := by
        rw [hF, List.map_map, gprod, gatesAt, List.map_map]
        congr 1
        refine List.map_congr_left fun g _ => ?_
        simp
      rw [branchVec, gprod_append, ← mulVec_mulVec, e1, hv, e2, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc])
  refine ⟨D, hD, fun {K₁ K₂} hK₁ hK₂ {O} hO hO1 hOX => ?_⟩
  obtain ⟨k, g, hk, hg, hg1⟩ := hmean hK₁ hK₂ hO hO1
  refine ⟨k, g, hk, hg, fun x => ?_⟩
  -- the distant gates
  have hfar := norm_vecMean_sub_nearLayers_le (isDist_posDist pos) (h.layers x) (w := 0)
    (by rw [allOf_branchLayersOf]; exact h.decay x) (fun i hi => by
      rw [branchLayersOf, allOf_append, allOf_map, allOf_map] at hi
      rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hi
        exact h.weak g hg x
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hi
        exact (h.short.near_one g hg x).imp_right fun h => h.trans (by norm_num)) (hOX x) R
  rw [hnear, allOf_branchLayersOf, allOf_branchLayersOf] at hfar
  have hD4 := (hD x).2
  have hD0 : 0 ≤ D x := by linarith [(hD x).1]
  have e3 : vecMean (branchVec Lg Sh x) (O x) * (D x : ℂ) - g x =
      (vecMean (branchVec nL nS x) (O x) * (D x : ℂ) - g x) +
        (vecMean (branchVec Lg Sh x) (O x) - vecMean (branchVec nL nS x) (O x)) * (D x : ℂ) := by ring
  rw [e3]
  refine (norm_add_le _ _).trans (add_le_add (hg1 x) ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hD0, mul_comm]
  refine mul_le_mul hD4 (hfar.trans ?_) (norm_nonneg _) (by norm_num)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (Nat.cast_nonneg _)
  exact mul_le_of_le_one_right (by positivity) (hO1 x)

end LocalExpectations
