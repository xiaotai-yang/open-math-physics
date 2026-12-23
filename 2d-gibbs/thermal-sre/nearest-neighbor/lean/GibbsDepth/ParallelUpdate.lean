import GibbsDepth.BlankSites
import GibbsDepth.ParallelUpdateAux
import GibbsDepth.SparsePrograms

/-!
# A global update by regions in parallel, on a torus without free sites

A program for regions (`RegionProgram`) may act on the whole torus, for example if the side `L` of the torus
is of the order of the range of one update. Then there are no free sites for the key, its copies and the
blank spins of the regions. The state before the update is known: after a circuit is undone, it is the word
of zeros. So all sites are blank at the beginning, but the program itself writes on them. This file makes
room with Lemma 40 (`blank_sites`) and prepares the direction of `P.op |0⟩` in the depth
`C (c + 1) (L + 1 + d s)`.

**Hypotheses.** The program is sparse (`RegionProgram.Sparse`): the regions have diameter at most `L / 4`,
and for every key the operators of different regions commute and act on at most `α L²` sites. There are at
most `κ L²` blank spins, with the copies of the key. The constants `α` and `κ` are absolute.

**The circuit.** Take two squares `B₁` and `B₂` of side `L / 4` such that no region meets both.
1. The key is prepared in `B₂` and copied. The regions that do not meet `B₂` are run, with blank spins in
   `B₂`.
2. For every key at most `α L²` letters of `B₁` are not zero now. The circuit `C₁` of Lemma 40 makes a fixed
   set `Y` of sites of `B₁` blank.
3. All registers in `B₂` are exchanged with blank sites of `Y`. This gives `B₂` its zeros back.
4. The other regions do not meet `B₁`, so they commute with `C₁`. They are run with the registers in `Y`.
   Then the copies and the preparation of the key are undone.

If all letters on `Y` are zero at the end, then no region has failed, and the vector is `C₁ (P.op |0⟩)`,
without any error. In the proof the exchange is moved to the end of the circuit. The registers then stay in
`B₂`, and the data of the regions of step 4 are moved instead (`ParallelUpdate.exec_fixed`).

**Main results**
* `RegionProgram.exists_run`: the circuit for any circuit `V` that makes room, without the geometry.
* `exists_parallel_circuits`: the exact statement, in the form of the hypothesis of `exists_update_approx`.
* `exists_parallel_preparation`: a circuit for the direction of a vector close to a multiple of `P.op |0⟩`.
* `exists_parallel_update`: the same for `M F |0⟩`, where `F` is the circuit of the old state and `P.op` is
  close to a multiple of `F† M F`. The conclusion is the hypothesis of `CircuitSum.exactEnsemble`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open WordPhase Blocks LocalUpdates ParallelUpdate

/-- **The run of a program on a torus without free sites.** The circuit `V` acts on `S`, and it makes the
sites of `Y` blank on every vector that is blank off a set of at most `a₀` sites. The key, its copies and the
blank spins of the regions are in a set `A` off `S`. The regions `first` do not meet `A`, and they are run
before `V`. The other regions are run after `V`. They do not meet `S`, but they may meet `A`, so the
permutation `π` moves their data away from `A`, to sites of `Y`. At the end `π` brings everything back, and
then all work is in `Y`. -/
theorem RegionProgram.exists_run {L q : ℕ} [NeZero L] [NeZero q] {Z : Finset (Site L)}
    {c R s d T k r₀ D₀ : ℕ} {a₀ : ℝ} (P : RegionProgram L q Z c R s d T) (hs : 0 < s) (hsL : s ≤ L)
    (hR : R ≤ k * (L / s) ^ 2) (hP : P.Sparse r₀ a₀) {S A Y : Finset (Site L)} (hT : T ≤ #A)
    {V : Op (Site L) q} (hV : HasDepth D₀ V) (hVS : SupportedOn S V) (hSA : Disjoint S A)
    (hclean : ∀ (B : Finset (Site L)) (ψ : Word (Site L) q → ℂ), (#B : ℝ) ≤ a₀ → Blank Bᶜ ψ →
      Blank Y (V *ᵥ ψ)) (first : P.ι → Prop) {π : Equiv.Perm (Site L)}
    (h₁ : ∀ ρ ∈ P.rounds.flatten, first ρ → Disjoint (P.Q ρ) A)
    (h₂ : ∀ ρ ∈ P.rounds.flatten, ¬ first ρ → Disjoint (P.Q ρ) S ∧ ∀ y ∈ P.Q ρ, π y ∉ A)
    (hπA : ∀ y, π y ∈ A → y ∈ Y) (hπ : ∀ y, y ∉ Y → y ∉ A → π y = y) :
    ∃ W : Op (Site L) q, HasDepth (execDepth (2 * (k * c)) L s d d + D₀ + 3 * L) W ∧
      letterProj Y 0 *ᵥ (W *ᵥ Pi.single 0 1) = V *ᵥ (P.op *ᵥ Pi.single 0 1) := by
  classical
  set e : Word (Site L) q → ℂ := Pi.single 0 1 with he
  have hbox : box (0 : ZMod L) 0 L L = univ := box_eq_univ
  have hu := Unitary.mem_iff.mp (permOp_unitary (q := q) π)
  rw [star_eq_conjTranspose] at hu
  -- the rounds before and after `V`
  obtain ⟨rs, hrs, hrsc, hrsd⟩ := exists_small_rounds P.length_le hR P.disjoint
  generalize hl : P.rounds.flatten = l at *
  let rs₁ := rs.map (List.filter fun ρ => first ρ)
  let rs₂ := rs.map (List.filter fun ρ => ¬ first ρ)
  have hfl₁ : rs₁.flatten = l.filter fun ρ => first ρ := by rw [← hrs]; exact List.filter_flatten.symm
  have hfl₂ : rs₂.flatten = l.filter fun ρ => ¬ first ρ := by rw [← hrs]; exact List.filter_flatten.symm
  have hperm : (rs₂ ++ rs₁).flatten.Perm l := by
    rw [List.flatten_append, hfl₂, hfl₁]
    refine List.perm_append_comm.trans ?_
    simpa using List.filter_append_perm (fun ρ => decide (first ρ)) l
  -- the places of the data
  let r (ρ : P.ι) : P.Q ρ ↪ Site L := if first ρ then Function.Embedding.subtype _ else
    (Function.Embedding.subtype _).trans π.toEmbedding
  have hr₁ {ρ : P.ι} (h : first ρ) : r ρ = Function.Embedding.subtype _ := if_pos h
  have hr₂ {ρ : P.ι} (h : ¬ first ρ) : r ρ = (Function.Embedding.subtype _).trans π.toEmbedding := if_neg h
  obtain ⟨W, hW, hWA⟩ := exec_fixed (a := (0 : ZMod L)) (b := 0) (n := L) (c := 2 * (k * c))
    (R := (L / s) ^ 2) (A := A) (V := V) (D₀ := D₀) le_rfl hs hsL le_rfl
    (by rw [hbox]; exact subset_univ A) r (rs₂ := rs₂) (rs₁ := rs₁) P.law P.block
    (hperm.nodup_iff.mpr (hl ▸ P.nodup))
    (by rw [List.length_append, List.length_map, List.length_map]; omega)
    (fun l₀ hl₀ => by
      have key (p : P.ι → Bool) (hp : ∀ ρ ρ', p ρ = true → p ρ' = true → Disjoint (P.Q ρ) (P.Q ρ') →
          ∀ x y, r ρ x ≠ r ρ' y) (h : l₀ ∈ rs.map (List.filter p)) :
          l₀.length ≤ (L / s) ^ 2 ∧ l₀.Pairwise fun ρ ρ' => ∀ x y, r ρ x ≠ r ρ' y := by
        obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp h
        obtain ⟨h3, h4⟩ := hrsd l₁ hl₁
        exact ⟨(List.length_filter_le _ _).trans h3, (h4.sublist List.filter_sublist).imp_of_mem
          fun h h' hd => hp _ _ (List.mem_filter.mp h).2 (List.mem_filter.mp h').2 hd⟩
      rcases List.mem_append.mp hl₀ with h | h
      · refine key _ (fun ρ ρ' hρ hρ' hd x y e => ?_) h
        rw [hr₂ (by simpa using hρ), hr₂ (by simpa using hρ')] at e
        exact disjoint_left.mp hd x.2 (by rw [show (x : Site L) = y from π.injective e]; exact y.2)
      · refine key _ (fun ρ ρ' hρ hρ' hd x y e => ?_) h
        rw [hr₁ (by simpa using hρ), hr₁ (by simpa using hρ')] at e
        exact disjoint_left.mp hd x.2 (by rw [show (x : Site L) = y from e]; exact y.2))
    (fun ρ hρ x => ⟨by rw [hbox]; exact mem_univ _, by
      have hρ' := hperm.mem_iff.mp hρ
      by_cases h : first ρ
      · rw [hr₁ h]
        exact disjoint_left.mp (h₁ ρ hρ' h) x.2
      · rw [hr₂ h]
        exact (h₂ ρ hρ' h).2 x x.2⟩)
    (fun ρ => by rw [Fintype.card_coe]; exact P.area ρ) P.area_key
    (by rw [hperm.length_eq, ← hl]; exact P.work.trans hT)
    (by rw [hbox]; exact depthOn_univ.mpr hV) (hVS.compl_of_disjoint hSA)
  rw [hbox] at hW
  refine ⟨(permOp π)ᴴ * W, ((depthOn_univ.mpr (hasDepth_permOp π)).conjTranspose.mul hW).mono_depth
    (by omega) |>.hasDepth, ?_⟩
  -- the products over the regions before `V`, after `V`, and over all regions
  let X (κ : Word P.K q) (ρ : P.ι) : Op (Site L) q := embed (P.Q ρ) (P.G ρ κ)
  have e₁ (κ : Word P.K q) : (rs₁.flatten.map fun ρ => extendOp (r ρ) (P.G ρ κ)).prod =
      ((l.filter fun ρ => first ρ).map (X κ)).prod := by
    rw [hfl₁]
    refine congrArg List.prod (List.map_congr_left fun ρ hρ => ?_)
    rw [hr₁ (by simpa using (List.mem_filter.mp hρ).2)]
    exact KernelPhase.extendOp_subtype _ _
  have e₂ (κ : Word P.K q) : (rs₂.flatten.map fun ρ => extendOp (r ρ) (P.G ρ κ)).prod =
      permOp π * ((l.filter fun ρ => ¬ first ρ).map (X κ)).prod * (permOp π)ᴴ := by
    rw [hfl₂, FreeCircuits.conj_list_prod hu.1 hu.2, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun ρ hρ => ?_)
    rw [hr₂ (by simpa using (List.mem_filter.mp hρ).2), ← ExecGeometry.permOp_conj_extendOp,
      KernelPhase.extendOp_subtype]
    rfl
  -- the letters on `Y` after `V`
  have hY (κ : Word P.K q) (hκ : P.p κ ≠ 0) (l₀ : List P.ι) (h₀ : ∀ ρ ∈ l₀, ρ ∈ l) :
      Blank Y (V *ᵥ ((l₀.map (X κ)).prod *ᵥ e)) := by
    obtain ⟨B, hB, hBs⟩ := hP.touched κ hκ
    refine hclean B _ hB ((KnownWord.blank_single Bᶜ).mulVec (SupportedOn.list_prod fun A hA => ?_)
      disjoint_compl_right)
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hA
    exact hBs ρ (by rw [hl]; exact h₀ ρ hρ)
  -- one key
  have key (κ : Word P.K q) (hκ : P.p κ ≠ 0) : (permOp π)ᴴ *ᵥ ((permOp π *
      ((l.filter fun ρ => ¬ first ρ).map (X κ)).prod * (permOp π)ᴴ * V *
        ((l.filter fun ρ => first ρ).map (X κ)).prod) *ᵥ e) = V *ᵥ ((l.map (X κ)).prod *ᵥ e) := by
    have hcomm := prod_filter_mul_prod_filter first (X := X κ) (l := l) (by
      rw [← hl]; exact hP.comm κ hκ)
    have hs₁ : SupportedOn Aᶜ ((l.filter fun ρ => first ρ).map (X κ)).prod :=
      SupportedOn.list_prod fun B hB => by
        obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hB
        obtain ⟨h3, h4⟩ := List.mem_filter.mp hρ
        exact (supportedOn_embed _ _).mono fun y hy =>
          mem_compl.mpr (disjoint_left.mp (h₁ ρ h3 (by simpa using h4)) hy)
    have hs₂ : SupportedOn Sᶜ ((l.filter fun ρ => ¬ first ρ).map (X κ)).prod :=
      SupportedOn.list_prod fun B hB => by
        obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hB
        obtain ⟨h3, h4⟩ := List.mem_filter.mp hρ
        exact (supportedOn_embed _ _).mono fun y hy =>
          mem_compl.mpr (disjoint_left.mp (h₂ ρ h3 (by simpa using h4)).1 hy)
    have h3 := hY κ hκ (l.filter fun ρ => first ρ) fun ρ hρ => (List.mem_filter.mp hρ).1
    have h4 : Blank A (V *ᵥ (((l.filter fun ρ => first ρ).map (X κ)).prod *ᵥ e)) :=
      ((KnownWord.blank_single A).mulVec hs₁ disjoint_compl_left).mulVec hVS hSA
    have h5 := permOp_star_mulVec_blank (π := π) (Y := Y ∪ A)
      (fun y hy => hπ y (fun h => hy (mem_union_left _ h)) fun h => hy (mem_union_right _ h))
      (fun v hv y hy => (mem_union.mp hy).elim (h3 v hv y) (h4 v hv y))
    generalize ((l.filter fun ρ => first ρ).map (X κ)).prod = D₁ at *
    generalize ((l.filter fun ρ => ¬ first ρ).map (X κ)).prod = D₂ at *
    calc _ = ((permOp π)ᴴ * permOp π) *ᵥ (D₂ *ᵥ ((permOp π)ᴴ *ᵥ (V *ᵥ (D₁ *ᵥ e)))) := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = (D₂ * V) *ᵥ (D₁ *ᵥ e) := by rw [hu.1, one_mulVec, h5, mulVec_mulVec]
      _ = V *ᵥ ((D₂ * D₁) *ᵥ e) := by
          rw [← hVS.mul_comm hs₂ disjoint_compl_right]; simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = _ := by rw [hcomm]
  have hAe : letterProj A 0 *ᵥ e = e := KnownWord.letterProj_mulVec_blank (KnownWord.blank_single A)
  have hop : V *ᵥ (P.op *ᵥ e) = ∑ κ, (P.p κ : ℂ) • (V *ᵥ ((l.map (X κ)).prod *ᵥ e)) := by
    rw [RegionProgram.op, hl, sum_mulVec, mulVec_sum]
    exact sum_congr rfl fun κ _ => by rw [smul_mulVec, mulVec_smul]
  calc letterProj Y 0 *ᵥ (((permOp π)ᴴ * W) *ᵥ e)
      = letterProj Y 0 *ᵥ ((permOp π)ᴴ *ᵥ (letterProj A 0 *ᵥ (W *ᵥ (letterProj A 0 *ᵥ e)))) := by
        rw [hAe, ← mulVec_mulVec, letterProj_permOp_star hπA]
    _ = letterProj Y 0 *ᵥ ((permOp π)ᴴ *ᵥ ((letterProj A 0 * W * letterProj A 0) *ᵥ e)) := by
        simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = ∑ κ, (P.p κ : ℂ) • (V *ᵥ ((l.map (X κ)).prod *ᵥ e)) := by
        rw [hWA, ← mulVec_mulVec, hAe, sum_mulVec, mulVec_sum, mulVec_sum]
        refine sum_congr rfl fun κ _ => ?_
        by_cases hκ : P.p κ = 0
        · rw [hκ, Complex.ofReal_zero, zero_smul, zero_smul, zero_mulVec, mulVec_zero, mulVec_zero]
        · rw [smul_mulVec, mulVec_smul, mulVec_smul, e₁, e₂, key κ hκ,
            KnownWord.letterProj_mulVec_blank (hY κ hκ l fun ρ h => h)]
    _ = _ := hop.symm

/-- **A program on a torus without free sites, exactly.** There are absolute constants `α, κ > 0`, and for
every `q` a constant `C`, with the following property. The program `P` may act on all sites. Its regions have
diameter at most `L / 4`, and for every key that occurs their operators commute and act on at most `α L²`
sites. It has at most `κ L²` blank spins. A round has at most `k (L / s)²` regions, where `(L / s)²` squares
of side `s` have room on the torus. Then there are circuits `C₁` of depth `C L` and `W` of depth `C (k c + 1)
(L + 1 + d s)`, and a set `Y` of at least `κ L²` sites, such that the component of `W |0⟩` with the letter
zero on `Y` is `C₁ (P.op |0⟩)`. This is the hypothesis of `exists_update_approx` for the word of zeros.

If `L ≤ 3`, the bounds leave no blank spins and no sites for the operators, so all operators are numbers. -/
theorem exists_parallel_circuits : ∃ α κ : ℝ, 0 < α ∧ 0 < κ ∧ ∀ (q : ℕ) [NeZero q], ∃ C : ℕ,
    ∀ {L : ℕ} [NeZero L] {Z : Finset (Site L)} {c R s d T k : ℕ} (P : RegionProgram L q Z c R s d T),
      0 < s → s ≤ L → R ≤ k * (L / s) ^ 2 → P.Sparse (L / 4) (α * (L : ℝ) ^ 2) →
      (T : ℝ) ≤ κ * (L : ℝ) ^ 2 →
      ∃ (C₁ W : Op (Site L) q) (Y : Finset (Site L)), κ * (L : ℝ) ^ 2 ≤ #Y ∧
        HasDepth (C * L) C₁ ∧ HasDepth (C * ((k * c + 1) * (L + 1 + d * s))) W ∧
        letterProj Y 0 *ᵥ (W *ᵥ Pi.single 0 1) = C₁ *ᵥ (P.op *ᵥ Pi.single 0 1) := by
  classical
  obtain ⟨α₀, κ₀, hα₀, hκ₀, H⟩ := blank_sites
  refine ⟨min (α₀ / 49) (1 / 10), min (κ₀ / 49) (1 / 10), by positivity, by positivity, fun q _ => ?_⟩
  obtain ⟨C₀, H⟩ := H q
  refine ⟨C₀ + 51, fun {L} _ {Z c R s d T k} P hs hsL hR hP hT => ?_⟩
  have hdepth {D₀ : ℕ} (hD₀ : D₀ ≤ C₀ * L) : execDepth (2 * (k * c)) L s d d + D₀ + 3 * L ≤
      (C₀ + 51) * ((k * c + 1) * (L + 1 + d * s)) := by
    have h1 : execDepth (2 * (k * c)) L s d d ≤ (k * c + 1) * (48 * L + 20 * (d * s)) := by
      rw [execDepth]
      calc (12 * (2 * (k * c)) + 48) * L + (2 * (k * c) * d + 2 * d) * (8 * s + 2)
          ≤ (48 * (k * c + 1)) * L + (2 * (k * c + 1) * d) * (10 * s) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
              (Nat.mul_le_mul (le_of_eq (by ring)) (by omega))
        _ = _ := by ring
    have h2 : D₀ + 3 * L ≤ (k * c + 1) * ((C₀ + 3) * L) :=
      (by rw [add_mul]; omega : D₀ + 3 * L ≤ (C₀ + 3) * L).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    calc _ ≤ (k * c + 1) * (48 * L + 20 * (d * s)) + (k * c + 1) * ((C₀ + 3) * L) := by omega
      _ = (k * c + 1) * ((C₀ + 51) * L + 20 * (d * s)) := by ring
      _ ≤ (k * c + 1) * ((C₀ + 51) * L + (C₀ + 51) * (1 + d * s)) := Nat.mul_le_mul_left _
          (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _)
      _ = _ := by ring
  have hα : min (α₀ / 49) (1 / 10) ≤ α₀ / 49 := min_le_left _ _
  have hα' : min (α₀ / 49) (1 / 10) ≤ 1 / 10 := min_le_right _ _
  have hκ : min (κ₀ / 49) (1 / 10) ≤ κ₀ / 49 := min_le_left _ _
  have hκ' : min (κ₀ / 49) (1 / 10) ≤ 1 / 10 := min_le_right _ _
  generalize min (α₀ / 49) (1 / 10) = α at *
  generalize min (κ₀ / 49) (1 / 10) = κ at *
  have hL0 : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  rcases Nat.lt_or_ge L 4 with hL | hL
  · -- a small torus: there are no blank sites, and all operators are numbers
    have h1 : (L : ℝ) ^ 2 ≤ 9 := by
      have : (L : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ hL
      nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    have h2 : T = 0 := by
      have : (T : ℝ) < 1 := by nlinarith
      exact Nat.lt_one_iff.mp (by exact_mod_cast this)
    obtain ⟨W, hW, h⟩ := P.exists_run hs hsL hR hP (S := ∅) (A := ∅) (Y := univ) (V := 1) (D₀ := 0) (π := 1)
      h2.le (DepthOn.one univ 0).hasDepth (SupportedOn.one ∅) (disjoint_empty_right _)
      (fun B ψ hB hψ => by
        have h3 : (#B : ℝ) < 1 := by nlinarith
        have h4 : B = ∅ := card_eq_zero.mp (Nat.lt_one_iff.mp (by exact_mod_cast h3))
        rwa [one_mulVec, ← compl_empty, ← h4]) (fun _ => True) (fun _ _ _ => disjoint_empty_right _)
      (fun _ _ h => absurd trivial h) (fun _ _ => mem_univ _) fun y hy => absurd (mem_univ y) hy
    refine ⟨1, W, univ, ?_, (DepthOn.one univ _).hasDepth,
      ((depthOn_univ.mpr hW).mono_depth (hdepth (Nat.zero_le _))).hasDepth, h⟩
    rw [card_univ, Fintype.card_prod, ZMod.card]
    push_cast
    nlinarith
  · -- two boxes at a large distance
    have hN : L / 4 ≤ L := Nat.div_le_self L 4
    have hLN : (L : ℝ) ^ 2 ≤ 49 * ((L / 4 : ℕ) : ℝ) ^ 2 := by
      have h1 : L ≤ 7 * (L / 4) := by omega
      have h2 : (L : ℝ) ≤ 7 * ((L / 4 : ℕ) : ℝ) := by exact_mod_cast h1
      nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    set B₁ : Finset (Site L) := box (0 : ZMod L) 0 (L / 4) (L / 4) with hB₁
    set B₂ : Finset (Site L) := box ((L / 2 : ℕ) : ZMod L) 0 (L / 4) (L / 4) with hB₂
    have hfar {x y : Site L} (hx : x ∈ B₁) (hy : y ∈ B₂) : L / 4 < Site.dist x y := far_boxes hx hy
    have hB : Disjoint B₁ B₂ := disjoint_left.mpr fun x hx hx' => by
      have := hfar hx hx'
      rw [Site.dist_self] at this
      exact absurd this (Nat.not_lt_zero _)
    -- the circuit that makes room in the first box
    obtain ⟨V, Y, hV, hY, hYc, hclean⟩ := H L 0 0 (L / 4) hN
    have hκY : κ * (L : ℝ) ^ 2 ≤ #Y := by nlinarith
    have hTY : T ≤ #Y := by exact_mod_cast hT.trans hκY
    -- the registers in the second box, and as many blank sites in the first box
    obtain ⟨A, hA, hAT⟩ := exists_subset_card_eq (s := B₂) (n := T)
      (hTY.trans ((card_le_card hY).trans (by rw [hB₂, card_box hN hN, card_box hN hN])))
    obtain ⟨g⟩ : Nonempty (A ↪ Y) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe, Fintype.card_coe, hAT]; exact hTY)
    obtain ⟨π, -, hπ₁, -, hπ₃⟩ := BlankSites.exists_exchange (u := fun x : A => (g x : Site L))
      (v := fun x : A => (x : Site L)) (Function.Injective.sumElim (Subtype.val_injective.comp g.injective)
        Subtype.val_injective fun x y e => disjoint_left.mp hB (hY (g x).2) (e ▸ hA y.2))
    have hπA (y : Site L) (hy : π y ∈ A) : y ∈ Y := by
      have h1 := hπ₁ ⟨π y, hy⟩
      rw [← π.injective h1]
      exact (g _).2
    obtain ⟨W, hW, h⟩ := P.exists_run hs hsL hR hP (S := B₁) hAT.ge hV.hasDepth hV.supportedOn
      (disjoint_of_subset_right hA hB) (fun B ψ hBc hψ => hclean ψ fun w hw => by
        have h1 : #{x ∈ B₁ | w x ≠ 0} ≤ #B := card_le_card fun x hx => by
          by_contra h2
          exact (mem_filter.mp hx).2 (hψ w hw x (mem_compl.mpr h2))
        have h2 : (#{x ∈ B₁ | w x ≠ 0} : ℝ) ≤ #B := by exact_mod_cast h1
        nlinarith) (fun ρ => Disjoint (P.Q ρ) B₂) (π := π)
      (fun ρ _ h => disjoint_of_subset_right hA h) (fun ρ hρ h => by
        obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.mp h
        have h1 : Disjoint (P.Q ρ) B₁ := disjoint_left.mpr fun x hx hx' =>
          absurd (hP.diam ρ hρ x hx y hy) (not_le.mpr (hfar hx' hy'))
        exact ⟨h1, fun x hx hx' => disjoint_left.mp h1 hx (hY (hπA x hx'))⟩) hπA
      (fun y hy hy' => hπ₃ y (fun a e => hy (e ▸ (g a).2)) fun a e => hy' (e ▸ a.2))
    refine ⟨V, W, Y, hκY, (hV.mono_depth ?_).hasDepth,
      ((depthOn_univ.mpr hW).mono_depth (hdepth (Nat.mul_le_mul_left C₀ hN))).hasDepth, h⟩
    exact (Nat.mul_le_mul_left C₀ hN).trans (Nat.mul_le_mul_right L (Nat.le_add_right C₀ 51))

/-- **Preparation of a vector.** Let `P` be a program as in `exists_parallel_circuits`, and let `a (P.op
|0⟩)` be within `δ` of a vector `v` with `‖v‖ ≥ 3/4`, for a number `0 < a ≤ 5/4`. Then a circuit of depth `C
(k c + 1) (L + 1 + d s)` prepares `v / ‖v‖` up to a phase and the error `C e^{-κ L²} + C δ`. The constants
depend only on `q`. -/
theorem exists_parallel_preparation (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ (α κ : ℝ) (C : ℕ), 0 < α ∧ 0 < κ ∧
    ∀ {L : ℕ} [NeZero L] {Z : Finset (Site L)} {c R s d T k : ℕ} (P : RegionProgram L q Z c R s d T)
      (v : Word (Site L) q → ℂ) {a δ : ℝ},
      0 < s → s ≤ L → R ≤ k * (L / s) ^ 2 → P.Sparse (L / 4) (α * (L : ℝ) ^ 2) →
      (T : ℝ) ≤ κ * (L : ℝ) ^ 2 → 0 < a → a ≤ 5 / 4 → 3 / 4 ≤ vnorm v →
      vnorm ((a : ℂ) • (P.op *ᵥ Pi.single 0 1) - v) ≤ δ →
      ∃ (V : Op (Site L) q) (θ : ℂ), HasDepth (C * ((k * c + 1) * (L + 1 + d * s))) V ∧ ‖θ‖ = 1 ∧
        vnorm (V *ᵥ Pi.single 0 1 - θ • ((vnorm v : ℂ)⁻¹ • v)) ≤
          C * Real.exp (-(κ * (L : ℝ) ^ 2)) + C * δ := by
  obtain ⟨α, κ, hα, hκ, H⟩ := exists_parallel_circuits
  obtain ⟨C₁, H₁⟩ := H q
  obtain ⟨C₂, κ₂, hκ₂, H₂⟩ := exists_update_approx q hq
  refine ⟨α, min κ (κ₂ * κ), 10 * C₁ + C₂ + 40, hα, by positivity, ?_⟩
  intro L _ Z c R s d T k P v a δ hs hsL hR hP hT ha ha' hv hδ
  set e : Word (Site L) q → ℂ := Pi.single 0 1 with he
  have he1 : vnorm e = 1 := LocalUpdates.vnorm_single 0
  have hv0 : 0 < vnorm v := by linarith
  have hφ : vnorm ((vnorm v : ℂ)⁻¹ • v) = 1 := by
    rw [vnorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv0.le, inv_mul_cancel₀ hv0.ne']
  have hδ0 : 0 ≤ δ := (vnorm_nonneg _).trans hδ
  have hE := (Real.exp_pos (-(min κ (κ₂ * κ) * (L : ℝ) ^ 2))).le
  have hC : (40 : ℝ) ≤ (10 * C₁ + C₂ + 40 : ℕ) := by exact_mod_cast Nat.le_add_left 40 _
  rcases le_or_gt δ (1 / 20) with h | h
  swap
  · -- the bound is larger than two
    refine ⟨1, 1, (DepthOn.one univ _).hasDepth, norm_one, ?_⟩
    rw [one_mulVec, one_smul]
    refine (vnorm_sub_le _ _).trans ?_
    rw [he1, hφ]
    have h1 := mul_nonneg (by linarith : (0 : ℝ) ≤ (10 * C₁ + C₂ + 40 : ℕ)) hE
    nlinarith
  obtain ⟨V, W, Y, hY, hV, hW, hVW⟩ := H₁ P hs hsL hR hP (hT.trans (by gcongr; exact min_le_left _ _))
  have hVu := (depthOn_univ.mpr hV).unitary
  have hVV : V * Vᴴ = 1 := (Unitary.mem_iff.mp hVu).2
  -- the number `a` is not small, since `P.op` does not increase the norm of the vector
  have h1 : vnorm (P.op *ᵥ e) ≤ 1 := by
    rw [← vnorm_unitary_mulVec hVu, ← hVW]
    refine (vnorm_mulVec_le _ _).trans ?_
    rw [vnorm_unitary_mulVec (depthOn_univ.mpr hW).unitary, he1, mul_one]
    exact (letterProj_isProj Y 0).norm_le_one
  have h2 : 7 / 10 ≤ a := by
    have h3 := vnorm_sub_le ((a : ℂ) • (P.op *ᵥ e)) ((a : ℂ) • (P.op *ᵥ e) - v)
    rw [sub_sub_cancel, vnorm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le] at h3
    nlinarith
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hv0' : (vnorm v : ℂ) ≠ 0 := by exact_mod_cast hv0.ne'
  have h3 : a⁻¹ * δ ≤ 2 * δ := mul_le_mul_of_nonneg_right (by
    rw [inv_le_comm₀ ha two_pos]; linarith) hδ0
  obtain ⟨U, θ, hU, hθ, hUθ⟩ := H₂ L (C₁ * L) (C₁ * ((k * c + 1) * (L + 1 + d * s))) (C₁ * L) Vᴴ V W Y 0
    ((vnorm v : ℂ)⁻¹ • v) ((a : ℂ)⁻¹ * vnorm v) (a⁻¹ * δ) (depthOn_univ.mpr hV).conjTranspose.hasDepth
    hV hW hφ
    (by
      rw [norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha.le,
        Real.norm_of_nonneg hv0.le]
      have h4 : 1 / 2 + a⁻¹ * δ = a⁻¹ * (a / 2 + δ) := by field_simp
      rw [h4]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr ha).le)
    (by
      rw [mulVec_mulVec _ V Vᴴ, hVV, one_mulVec, hVW, mulVec_smul, smul_smul, mul_assoc,
        mul_inv_cancel₀ hv0', mul_one, ← mulVec_smul, ← mulVec_sub, vnorm_unitary_mulVec hVu]
      have h4 : P.op *ᵥ e - (a : ℂ)⁻¹ • v = (a : ℂ)⁻¹ • ((a : ℂ) • (P.op *ᵥ e) - v) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ ha0, one_smul]
      rw [h4, vnorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
      exact mul_le_mul_of_nonneg_left hδ (inv_pos.mpr ha).le)
  refine ⟨U, θ, ((depthOn_univ.mpr hU).mono_depth ?_).hasDepth, hθ, hUθ.trans ?_⟩
  · have h4 : L ≤ (k * c + 1) * (L + 1 + d * s) :=
      (by omega : L ≤ L + 1 + d * s).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    generalize (k * c + 1) * (L + 1 + d * s) = X at *
    nlinarith [Nat.mul_le_mul_left C₁ h4, Nat.mul_le_mul_left C₂ h4]
  · have h4 : Real.exp (-(κ₂ * #Y)) ≤ Real.exp (-(min κ (κ₂ * κ) * (L : ℝ) ^ 2)) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      calc min κ (κ₂ * κ) * (L : ℝ) ^ 2 ≤ κ₂ * κ * (L : ℝ) ^ 2 := by gcongr; exact min_le_right _ _
        _ = κ₂ * (κ * (L : ℝ) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hY hκ₂.le
    have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg C₂ : (0 : ℝ) ≤ C₂)
    have h6 := mul_le_mul_of_nonneg_right (by push_cast; linarith [(Nat.cast_nonneg C₁ : (0 : ℝ) ≤ C₁)] :
      (C₂ : ℝ) ≤ (10 * C₁ + C₂ + 40 : ℕ)) hE
    have h7 := mul_le_mul_of_nonneg_right hC hδ0
    linarith

/-- **A global update.** The state before the update is `F |0⟩`, for a circuit `F` of depth `d₀`, and the
update is the operator `M`, with `‖M F |0⟩‖ ≥ 3/4`. If the operator of a program as in
`exists_parallel_circuits`, times a number `0 < a ≤ 5/4`, is within `δ` of `F† M F`, then a circuit of depth
`d₀ + C (k c + 1) (L + 1 + d s)` prepares the normalized vector `M F |0⟩` up to a phase and the error `C
e^{-κ L²} + C δ`. -/
theorem exists_parallel_update (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ (α κ : ℝ) (C : ℕ), 0 < α ∧ 0 < κ ∧
    ∀ {L : ℕ} [NeZero L] {Z : Finset (Site L)} {c R s d T k d₀ : ℕ} (P : RegionProgram L q Z c R s d T)
      (F M : Op (Site L) q) {a δ : ℝ},
      0 < s → s ≤ L → R ≤ k * (L / s) ^ 2 → P.Sparse (L / 4) (α * (L : ℝ) ^ 2) →
      (T : ℝ) ≤ κ * (L : ℝ) ^ 2 → 0 < a → a ≤ 5 / 4 → HasDepth d₀ F →
      ‖(a : ℂ) • P.op - Fᴴ * M * F‖ ≤ δ → 3 / 4 ≤ vnorm (M *ᵥ (F *ᵥ Pi.single 0 1)) →
      ∃ (V : Op (Site L) q) (θ : ℂ), HasDepth (d₀ + C * ((k * c + 1) * (L + 1 + d * s))) V ∧ ‖θ‖ = 1 ∧
        vnorm (V *ᵥ Pi.single 0 1 - θ • ((vnorm (M *ᵥ (F *ᵥ Pi.single 0 1)) : ℂ)⁻¹ •
          (M *ᵥ (F *ᵥ Pi.single 0 1)))) ≤ C * Real.exp (-(κ * (L : ℝ) ^ 2)) + C * δ := by
  obtain ⟨α, κ, C, hα, hκ, H⟩ := exists_parallel_preparation q hq
  refine ⟨α, κ, C, hα, hκ, ?_⟩
  intro L _ Z c R s d T k d₀ P F M a δ hs hsL hR hP hT ha ha' hF hδ hM
  have hFu := (depthOn_univ.mpr hF).unitary
  have hFF : F * Fᴴ = 1 := (Unitary.mem_iff.mp hFu).2
  have h1 := vnorm_unitary_mulVec (U := Fᴴ) (Unitary.star_mem hFu) (M *ᵥ (F *ᵥ Pi.single 0 1))
  obtain ⟨V, θ, hV, hθ, h⟩ := H P (δ := δ) (Fᴴ *ᵥ (M *ᵥ (F *ᵥ Pi.single 0 1))) hs hsL hR hP hT ha ha'
    (by rwa [h1]) (by
    have h2 : (a : ℂ) • (P.op *ᵥ Pi.single 0 1) - Fᴴ *ᵥ (M *ᵥ (F *ᵥ Pi.single 0 1)) =
        ((a : ℂ) • P.op - Fᴴ * M * F) *ᵥ Pi.single 0 1 := by
      rw [sub_mulVec, smul_mulVec]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [h2]
    refine (vnorm_mulVec_le _ _).trans ?_
    rwa [LocalUpdates.vnorm_single, mul_one])
  refine ⟨F * V, θ, ((depthOn_univ.mpr hF).mul (depthOn_univ.mpr hV)).hasDepth, hθ, ?_⟩
  rwa [h1, ← vnorm_unitary_mulVec hFu, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_mulVec _ F Fᴴ, hFF,
    one_mulVec, mulVec_mulVec] at h

end GibbsDepth
