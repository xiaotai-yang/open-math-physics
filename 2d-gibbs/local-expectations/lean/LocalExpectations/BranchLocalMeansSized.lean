import LocalExpectations.BranchListsSized
import LocalExpectations.BranchLocalMeans
import LocalExpectations.ExplicitStatements

/-!
# The local means in the branches, with an explicit precision

`exists_branch_localMeans` says that the means in the branches of the measurement are local computations, if
the interaction is rounded with a precision `ε₀`. This file proves the same theorem with the lower bound
`ε₀ ≥ e^(-m^e')`, where `m` is the pitch of the mesh. The exponent `e'` depends only on the range, on the
numbers of colours, and on the exponent `e` in `MeasurementNumbers.Sized`.

The three theorems are those of BranchGatesList.lean and BranchLocalMeans.lean. The proofs are the same. They
only pass on the bound for `ε₀` from `exists_branchCorrections_sized`.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations
open BranchDecay BranchVector InputShape

/-- **The branches of the measurement.** The list `branchOps` has the thermal corrections of the stages
`j < G.p`, the rounding layers, the physical layers and the layers `Bs` of a pattern. The stages `j < j₁` are
short, the stages `j₁ ≤ j < j₂` are long, and the stages `j ≥ j₂` are omitted. Let families be given for the
gates that are kept. Their sets of sites have diameters at most `K₁` times the length, and in one layer they
overlap at most `m₀` times. Then the families satisfy the hypotheses of `exists_branchMean`, and for every
input the omitted stages change every mean by at most `8 n e^{-c t log t}`, where `n` bounds the number of the
omitted gates and `t` is the length of the stage `j₂`. This is `exists_branchGates_ops` with a lower bound for
the precision `ε₀`. -/
theorem exists_branchGates_ops_sized (R k K₁ : ℕ) : ∃ (K Q j₀ : ℕ) (C₀ c : ℝ),
    K₁ ≤ K ∧ 1 ≤ Q ∧ 1 ≤ C₀ ∧ 0 < c ∧
    ∀ (s : ℕ) (b : ℝ), C₀ * (1 + b) ≤ Real.log s → ∃ ε₀ : ℝ,
      Real.exp (-(s : ℝ) ^ j₀) ≤ ε₀ ∧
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
  obtain ⟨K₀, j₀, C₁, c₀, hC₁, hc₀, hcorr⟩ := exists_branchCorrections_sized R 10000
  set K := max K₀ K₁ with hK
  obtain ⟨Q, s₀, hQ, hs₀, hgates⟩ := exists_branchGates.{0} K correctionCount k 4 hc₀
  refine ⟨K, Q, j₀, max C₁ s₀, c₀ / 2, le_max_right _ _, hQ, hC₁.trans (le_max_left _ _), half_pos hc₀,
    fun s b hs => ?_⟩
  by_cases hb : 0 ≤ b
  swap
  · -- there is no interaction with a negative bound
    exact ⟨1, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)), fun H _ _ hb₁ _ _ _ _ =>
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

namespace BranchLocalMeans

/-- **The means in the vectors prepared by the lists `branchOps`** are local computations. The first layers
`Bs` are given by families that are read from tables. This is `exists_listMeans` with a lower bound for the
precision `ε₀`. -/
theorem exists_listMeans_sized (R c₁ c₂ : ℕ) : ∃ (Q K j₀ : ℕ) (C₀ c : ℝ), 1 ≤ Q ∧ 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {𝒩 : MeasurementNumbers}, 𝒩.c₁ = c₁ → 𝒩.c₂ = c₂ → ∀ {b : ℝ}, C₀ * (1 + b) ≤ Real.log 𝒩.s → 1 ≤ 𝒩.ρ →
    ∃ ε₀ : ℝ, Real.exp (-(𝒩.s : ℝ) ^ j₀) ≤ ε₀ ∧ ∀ {κw Cw : ℝ}, LongGateWords R 10000 b κw Cw →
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
  obtain ⟨K₁, Q, j₀, C₁, c, -, hQ, hC₁, hc, hops⟩ := exists_branchGates_ops_sized R (c₁ + c₂ + 6)
    (famDiam 10000)
  obtain ⟨C₂, hC₂, hsize⟩ := exists_size_physLayers R 10000
  refine ⟨Q, K₁ * 6928, j₀, max C₁ C₂, c, hQ, hC₁.trans (le_max_left _ _), hc, fun {𝒩} h₁ h₂ {b} hs hρ => ?_⟩
  subst h₁ h₂
  by_cases hb : 0 ≤ b
  swap
  · exact ⟨1, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)), fun {κw Cw} _ {L} _ {𝒳 p p₂} Hf =>
      absurd Hf.bound_nonneg hb⟩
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

end BranchLocalMeans

open BranchLocalMeans

/-- **All local means in the branches of the measurement are local computations.** The constants `Q`, `K`,
`C`, `c` depend only on the range and on the numbers of colours of the passes. If the numbers `𝒩` of the
measurement are small enough for these constants (`exists_measurementSetup` with the power `11`), there is a
precision `ε₀` for the rounded Hamiltonian. Then for every torus with a measurement, for every shape of the
input, and for all numbers that satisfy the conditions `Fits`, the means of the operators on a set `X` of at
most `x₀` spins, in the branch without the steps near `X₀`, are local computations. The precision is at least
`e^(-m^e')`, where `e'` depends only on the range, on the numbers of colours and on the exponent `e` for the
sizes of `𝒩`. -/
theorem exists_branch_localMeans_sized (R : ℕ) : ∃ (Q K : ℕ → ℕ → ℕ) (C c : ℕ → ℕ → ℝ),
    (∀ c₁ c₂, 1 ≤ Q c₁ c₂ ∧ 0 < c c₁ c₂) ∧ ∀ c₁ c₂ e : ℕ, ∃ e' : ℕ, ∀ {b : ℝ} {𝒩 : MeasurementNumbers},
      𝒩.c₁ = c₁ → 𝒩.c₂ = c₂ → 𝒩.Sized e →
      𝒩.Small (inputBound R b) (Q 𝒩.c₁ 𝒩.c₂ ^ 2 * 22 ^ 11) 11 (C 𝒩.c₁ 𝒩.c₂) (c 𝒩.c₁ 𝒩.c₂) →
      ∃ ε₀ : ℝ, Real.exp (-(𝒩.m : ℝ) ^ e') ≤ ε₀ ∧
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
  choose Q K j₀ C₁ c hQ hC₁ hc hmeans using fun c₁ c₂ => exists_listMeans_sized R c₁ c₂
  obtain ⟨C₃, hC₃, hroot⟩ := root_mul_frame_rounded R 10000
  refine ⟨Q, K, fun c₁ c₂ => max (C₁ c₁ c₂) C₃, c, fun c₁ c₂ => ⟨hQ _ _, hc _ _⟩,
    fun c₁ c₂ e₀ => ⟨e₀ * j₀ c₁ c₂, fun {b 𝒩} hc₁ hc₂ hsize hsm => ?_⟩⟩
  subst hc₁ hc₂
  have hβ : 0 ≤ inputBound R b := by rw [inputBound]; positivity
  have hβ' : 0 ≤ 1 + inputBound R b := by linarith
  have hs₁ := (mul_le_mul_of_nonneg_right (le_max_left (C₁ 𝒩.c₁ 𝒩.c₂) C₃) hβ').trans hsm.s_large
  have hs₃ := (mul_le_mul_of_nonneg_right (le_max_right (C₁ 𝒩.c₁ 𝒩.c₂) C₃) hβ').trans hsm.s_large
  obtain ⟨ε₀, hε₀, hm⟩ := hmeans 𝒩.c₁ 𝒩.c₂ rfl rfl hs₁ hsm.one_le_ρ
  have hε₁ : Real.exp (-(𝒩.m : ℝ) ^ (e₀ * j₀ 𝒩.c₁ 𝒩.c₂)) ≤ ε₀ := by
    refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) hε₀
    have h1 : 𝒩.s ≤ 𝒩.m ^ e₀ := by have := hsize.lengths_le; omega
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h1) _
  refine ⟨ε₀, hε₁, fun {κw Cw} hw {L p} _ 𝒮 S H₀ e he hp₀ {𝔫} h X₀ hs X hX => ?_⟩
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
