import GibbsDepth.FastInputs

/-!
# Localized projections for the physical list of a branch

Lemma 38 for a branch with exact circuits, from the ideal list of the branch (`IdealBranch`). The unitary
gates `us` of the physical list have a range `ρ` that is much larger than the length `ℓ`. With this range
alone the rate `log ℓ` of Lemma 38 would be lost.

* `IdealLayers.weakLayers`: Lemma 37 for weak layers in any order, conjugated by unitary gates of range
  `O(ℓ)`. The lengths need not be sorted, since the gates near a region of side `O(N)` have a small total
  size.
* `vnorm_sub_ket_le_of_range`: a smaller projection that still fixes the state is not worse in Lemma 38.
* `RangeRel.rowProj_mulVec`: by the field `range` of `IdealBranch` the kernel of the rows of the physical
  list at the sites `J` is contained in the kernel of the rows of the ideal list at the sites whose ball of
  radius `ρ` lies in `J`.
* `exists_line_physical`: Lemma 38 for all sublists of the weak gates, in the frame of the physical
  unitaries.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open LocalUpdates LocalProjection

namespace FastLocality

/-! ### Weak layers in any order -/

section Unsorted
variable {L q : ℕ} [NeZero L]

/-- The layers `Fs`, conjugated by the gates `vs`. -/
def conjLayers (vs : List (Gate (Site L) q)) (Fs : List (ℕ × List (Gate (Site L) q))) :
    List (ℕ × List (Gate (Site L) q)) := Fs.map fun p => (p.1, p.2.map (Gate.conj vs))

/-- The number of conjugated gates that meet a region. -/
theorem length_filter_conj_le {Fs : List (ℕ × List (Gate (Site L) q))} (hdis : ∀ p ∈ Fs, DisjointLayer p.2)
    {vs : List (Gate (Site L) q)} {R' : ℕ} (hcone : ∀ Z, cone vs Z ⊆ nbhd Z R') (W : Finset (Site L)) :
    ((radiusLayers (conjLayers vs Fs)).flatten.filter fun e => decide (¬ Disjoint e.2.supp W)).length ≤
      Fs.length * #(nbhd W R') := by
  induction Fs with
  | nil => simp [conjLayers, radiusLayers]
  | cons p Fs ih =>
    have h1 := ih fun p' hp' => hdis p' (List.mem_cons_of_mem p hp')
    have e : (radiusLayers (conjLayers vs (p :: Fs))).flatten =
        ((p.2.map (Gate.conj vs)).map fun g => (p.1, g)) ++ (radiusLayers (conjLayers vs Fs)).flatten := by
      rw [conjLayers, List.map_cons, radiusLayers, List.map_cons, List.flatten_cons]
      rfl
    rw [e, List.filter_append, List.length_append, List.length_cons, add_mul, one_mul, add_comm]
    refine Nat.add_le_add h1 ?_
    rw [List.filter_map, List.length_map, List.filter_map, List.length_map]
    refine length_le_card_of_pairwise_disjoint (S := Gate.supp)
      ((hdis p List.mem_cons_self).sublist List.filter_sublist) fun g hg hd => ?_
    have h2 := (List.mem_filter.mp hg).2
    simp only [Function.comp_apply, decide_eq_true_eq] at h2
    exact h2 (disjoint_of_subset_left (hcone _) (disjoint_nbhd_comm.mpr hd))

/-- The ratio of the radius of the cones and the length for the conjugated layers. -/
def idealConst (K K' M : ℕ) : ℕ := (K + 2 * K') * M + 1

/-- **Weak layers in any order.** An entry `(r, l)` of `Fs` is a layer `l` of the length `r`, between `ℓ` and
`N`. Its gates have disjoint supports of diameter at most `K r` and sizes at most `e^{-c r log r}`. The
lengths up to `r` add up to at most `M r`. The gates `vs` are unitary with cones of radius `K' ℓ`. By
`small`, all gates near a region of side `O(N)` have a small total size, also after a loss of half of the
rate. In `PreparationList` the lengths are sorted instead. -/
structure IdealLayers (K K' M ℓ N : ℕ) (c : ℝ) (Fs : List (ℕ × List (Gate (Site L) q)))
    (vs : List (Gate (Site L) q)) : Prop where
  disjoint : ∀ p ∈ Fs, DisjointLayer p.2
  le_len : ∀ p ∈ Fs, ℓ ≤ p.1
  len_le : ∀ p ∈ Fs, p.1 ≤ N
  diam : ∀ p ∈ Fs, ∀ g ∈ p.2, DiamLE g.supp (K * p.1)
  sum_len : ∀ r, ℓ ≤ r → ((Fs.map Prod.fst).filter fun s => decide (s ≤ r)).sum ≤ M * r
  size : ∀ p ∈ Fs, ∀ g ∈ p.2, g.size ≤ Real.exp (-(c * (p.1 * Real.log p.1)))
  unitary : ∀ g ∈ vs, g.IsUnitary
  cone : ∀ Z, cone vs Z ⊆ nbhd Z (K' * ℓ)
  small : ((Fs.length * (2 * (idealConst K K' M * N + K' * ℓ) + 1) ^ 2 : ℕ) : ℝ) *
    Real.exp (-(c / 2 * (ℓ * Real.log ℓ))) ≤ 1

/-- **Lemma 37 for weak layers in any order.** The conjugated layers satisfy the hypotheses of Lemma 37 with
the rate `c / 2`. -/
theorem IdealLayers.weakLayers {ℓ N K K' M : ℕ} {c : ℝ} {Fs : List (ℕ × List (Gate (Site L) q))}
    {vs : List (Gate (Site L) q)} (h : IdealLayers K K' M ℓ N c Fs vs) (hc : 0 ≤ c) (hℓ1 : 1 ≤ ℓ) :
    WeakLayers Site.dist (idealConst K K' M) ℓ (c / 2) Prod.snd Prod.fst
      (radiusLayers (conjLayers vs Fs)) := by
  obtain ⟨hdis, hℓ, hN, hdiam, hsum, hsize, hvs, hcone, hsmall⟩ := h
  have hC : (K + 2 * K') * M ≤ idealConst K K' M := Nat.le_succ _
  set C := idealConst K K' M with hCdef
  have hmem : ∀ e ∈ (radiusLayers (conjLayers vs Fs)).flatten, ∃ p ∈ Fs, e.1 = p.1 ∧ ∃ g ∈ p.2,
      e.2 = Gate.conj vs g := fun e he => by
    obtain ⟨m, hm, he⟩ := List.mem_flatten.mp he
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp he
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    exact ⟨p, hp, rfl, g, hg, rfl⟩
  -- the gates near a region of radius `C N` are few, and half of their rate pays for their number
  have hcount : ∀ (x : Site L) (r r' : ℕ), ℓ ≤ r → r' ≤ N → ∀ m : List (ℕ × Gate (Site L) q),
      m.Sublist ((radiusLayers (conjLayers vs Fs)).flatten.filter fun e =>
        decide (¬ Disjoint e.2.supp (distBall Site.dist x (C * r')))) →
      (∀ e ∈ m, r ≤ e.1) → (m.map fun e => e.2.size).sum ≤ Real.exp (-(c / 2 * (r * Real.log r))) := by
    intro x r r' hr hr' m hm hmr
    set y := Real.exp (-(c / 2 * (r * Real.log r))) with hy
    have hy0 : 0 < y := Real.exp_pos _
    have hyℓ : y ≤ Real.exp (-(c / 2 * (ℓ * Real.log ℓ))) := exp_size_anti (by linarith) hℓ1 hr
    have h1 : ∀ e ∈ m, e.2.size ≤ y * y := fun e he => by
      obtain ⟨p, hp, h2, g, hg, h3⟩ := hmem e (List.mem_filter.mp (hm.subset he)).1
      rw [h3, Gate.size_conj_of_isUnitary hvs]
      refine (hsize p hp g hg).trans ((exp_size_anti hc (hℓ1.trans hr) (h2 ▸ hmr e he)).trans_eq ?_)
      rw [hy, ← Real.exp_add]; congr 1; ring
    have h2 := List.sum_le_card_nsmul (m.map fun e => e.2.size) (y * y) fun s hs => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
      exact h1 e he
    rw [List.length_map, nsmul_eq_mul] at h2
    have h3 : m.length ≤ Fs.length * (2 * (C * N + K' * ℓ) + 1) ^ 2 := by
      refine hm.length_le.trans ((length_filter_conj_le hdis hcone _).trans (Nat.mul_le_mul_left _ ?_))
      rw [distBall_site_eq_nbhd, nbhd_nbhd]
      refine (card_nbhd_singleton_le x _).trans (Nat.pow_le_pow_left ?_ 2)
      have := Nat.mul_le_mul_left C hr'
      omega
    calc _ ≤ (m.length : ℝ) * (y * y) := h2
      _ ≤ ((Fs.length * (2 * (C * N + K' * ℓ) + 1) ^ 2 : ℕ) : ℝ) * (y * y) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h3) (by positivity)
      _ = ((Fs.length * (2 * (C * N + K' * ℓ) + 1) ^ 2 : ℕ) : ℝ) * y * y := by ring
      _ ≤ 1 * y := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hyℓ (Nat.cast_nonneg _)).trans hsmall) hy0.le
      _ = y := one_mul y
  have hsub : ∀ (P Q : ℕ × Gate (Site L) q → Prop) [DecidablePred P] [DecidablePred Q]
      (l : List (ℕ × Gate (Site L) q)), (l.filter fun e => decide (P e ∧ Q e)).Sublist
        (l.filter fun e => decide (Q e)) := fun P Q _ _ l =>
    List.monotone_filter_right _ fun e he => decide_eq_true (of_decide_eq_true he).2
  refine ⟨fun m hm => ?_, fun e he => ?_, fun r hr x e he y hy => ?_, fun r hr x => ?_,
    WeakLayers.behind_of_total fun e he x => ?_⟩
  · -- the gates of a layer commute
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    exact List.pairwise_map.mpr (List.pairwise_map.mpr ((hdis p hp).imp fun hd =>
      Gate.commute_conj (Gate.commute hd) vs))
  · obtain ⟨p, hp, h1, -⟩ := hmem e he
    exact h1 ▸ hℓ p hp
  · -- the cones
    have h1 : List.Forall₂ (fun l d => ∀ e ∈ l, ∀ x ∈ e.2.supp, ∀ y ∈ e.2.supp, Site.dist x y ≤ d)
        ((radiusLayers (conjLayers vs Fs)).map (List.filter fun e => decide (e.1 ≤ r)))
        (Fs.map fun p => if p.1 ≤ r then (K + 2 * K') * p.1 else 0) := by
      rw [radiusLayers, conjLayers, List.map_map, List.map_map, List.forall₂_map_left_iff,
        List.forall₂_map_right_iff, List.forall₂_same]
      intro p hp e he
      obtain ⟨he1, he2⟩ := List.mem_filter.mp he
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp he1
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
      rw [if_pos (by simpa using he2)]
      intro x hx y hy
      obtain ⟨z, hz, h2⟩ := mem_nbhd.mp (hcone _ hx)
      obtain ⟨z', hz', h3⟩ := mem_nbhd.mp (hcone _ hy)
      have h4 := hdiam p hp g hg z hz z' hz'
      have h5 := Site.dist_triangle x z y
      have h6 := Site.dist_triangle z z' y
      have h7 : K' * ℓ ≤ K' * p.1 := Nat.mul_le_mul_left K' (hℓ p hp)
      rw [Site.dist_comm x z] at h5
      calc Site.dist x y ≤ K' * p.1 + (K * p.1 + K' * p.1) := by omega
        _ = _ := by ring
    obtain ⟨z, hz, h3⟩ := exists_dist_le_of_layerReached Site.isDist (List.rel_reverse h1) he hy
    rw [mem_singleton] at hz
    subst hz
    rw [List.sum_reverse, sum_radii_eq] at h3
    refine mem_distBall.mpr (h3.trans ?_)
    calc (K + 2 * K') * ((Fs.map Prod.fst).filter fun s => decide (s ≤ r)).sum ≤ (K + 2 * K') * (M * r) :=
          Nat.mul_le_mul_left _ (hsum r hr)
      _ = (K + 2 * K') * M * r := by ring
      _ ≤ C * r := Nat.mul_le_mul_right r hC
  · -- the sizes
    rcases le_or_gt r N with hrN | hrN
    · refine hcount x r r hr hrN _ (hsub (fun e => e.1 = r) (fun e => ¬ Disjoint e.2.supp _) _) fun e he => ?_
      exact (of_decide_eq_true (List.mem_filter.mp he).2).1.ge
    · rw [List.filter_eq_nil_iff.mpr fun e he => ?_]
      · exact (Real.exp_pos _).le
      · obtain ⟨p, hp, h1, -⟩ := hmem e he
        have := hN p hp
        simp only [decide_eq_true_eq, not_and]
        intro h2
        omega
  · -- the gates that act later
    obtain ⟨p, hp, h1, -⟩ := hmem e he
    refine (hcount x ℓ e.1 le_rfl (h1 ▸ hN p hp) _ (hsub (fun e' => e'.1 < e.1)
      (fun e' => ¬ Disjoint e'.2.supp _) _) fun e' he' => ?_).trans ?_
    · obtain ⟨p', hp', h2, -⟩ := hmem e' (List.mem_filter.mp he').1
      exact h2 ▸ hℓ p' hp'
    · refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast hℓ1)))))

end Unsorted

/-! ### Comparison of kernel projections -/

/-- **A smaller projection is not worse.** Let `P` and `P'` be projections such that the range of `P` is
contained in the range of `P'`, and let `ψ` be in the range of `P`. Then
`‖(P - |ψ⟩⟨ψ|) v‖ ≤ ‖(P' - |ψ⟩⟨ψ|) v‖` for all `v`. -/
theorem vnorm_sub_ket_le_of_range {n : Type*} [Fintype n] [DecidableEq n] {P P' : Matrix n n ℂ}
    (hP : IsProj P) (hP' : IsProj P') (hsub : ∀ v, P *ᵥ v = v → P' *ᵥ v = v) {ψ : n → ℂ}
    (hψ : P *ᵥ ψ = ψ) (v : n → ℂ) :
    vnorm ((P - ket ψ) *ᵥ v) ≤ vnorm ((P' - ket ψ) *ᵥ v) := by
  have h1 : P' * P = P := by
    ext i j
    have h2 := congrFun (hsub (P *ᵥ Pi.single j 1) (by rw [mulVec_mulVec, hP.sq])) i
    rwa [mulVec_mulVec, mulVec_single_one, mulVec_single_one, col_apply, col_apply] at h2
  have h2 : P * P' = P := by
    have h3 := congrArg conjTranspose h1
    rwa [conjTranspose_mul, hP.adj, hP'.adj] at h3
  have e : (P - ket ψ) *ᵥ v = P *ᵥ ((P' - ket ψ) *ᵥ v) := by
    rw [sub_mulVec, sub_mulVec, mulVec_sub, mulVec_mulVec, h2, ket_mulVec, mulVec_smul, hψ]
  rw [e]
  exact (vnorm_mulVec_le _ _).trans (mul_le_of_le_one_left (vnorm_nonneg _) hP.norm_le_one)

section Range
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {w : Word V q} {J : Finset V} {v : Word V q → ℂ}
  {l l' : List (Gate V q)}

theorem wrongLetter_mulVec_eq_zero_iff : (∀ i ∈ J, wrongLetter w i *ᵥ v = 0) ↔ RightOn w J v := by
  refine ⟨fun h u hu i hi => ?_, fun h i hi => funext fun u => ?_⟩
  · by_contra hne
    have h1 := congrFun (h i hi) u
    rw [wrongLetter, mulVec_diagonal, if_neg hne, one_mul] at h1
    exact hu h1
  · rw [wrongLetter, mulVec_diagonal, Pi.zero_apply]
    split_ifs with h1
    · rw [zero_mul]
    · rw [one_mul]
      by_contra h2
      exact h1 (h u h2 i hi)

/-- The range of the kernel projection: the preimage under the product of the list has the right letters. -/
theorem rowProj_mulVec_eq_self_iff_rightOn :
    rowProj (gateRow l w) J *ᵥ v = v ↔ RightOn w J (ginv l *ᵥ v) := by
  rw [rowProj_gateRow_mulVec_eq_self_iff, wrongLetter_mulVec_eq_zero_iff]

/-- The rows depend only on the product of the list. -/
theorem gateRow_congr (h : gprod l = gprod l') : gateRow l w = gateRow l' w := by
  funext i
  rw [gateRow, gateRow, h, ginv_congr h]

omit [DecidableEq V] in
theorem rightOn_single (w : Word V q) (J : Finset V) (a : ℂ) : RightOn w J (a • Pi.single w 1) := by
  intro u hu y _
  have h1 : u = w := by
    by_contra h2
    exact hu (by rw [Pi.smul_apply, Pi.single_eq_of_ne h2, smul_zero])
  rw [h1]

omit [DecidableEq V] in
/-- A vector with the right letters everywhere is a multiple of the word. -/
theorem eq_smul_single_of_rightOn (h : RightOn w univ v) : v = v w • (Pi.single w 1 : Word V q → ℂ) := by
  funext u
  by_cases h1 : v u = 0
  · by_cases h2 : u = w
    · subst h2; simp
    · rw [h1, Pi.smul_apply, Pi.single_eq_of_ne h2, smul_zero]
  · have h2 : u = w := funext fun y => h u h1 y (mem_univ y)
    subst h2; simp

/-- The unit vector of a list has the right letters after the product is undone. -/
theorem rowProj_mulVec_gateVec (w : Word V q) (l : List (Gate V q)) (J : Finset V) :
    rowProj (gateRow l w) J *ᵥ gateVec w l = gateVec w l := by
  obtain ⟨a, ha⟩ := exists_gateVec_eq_smul w l
  rw [rowProj_mulVec_eq_self_iff_rightOn, ha, mulVec_smul, mulVec_mulVec, ginv_mul_gprod, one_mulVec]
  exact rightOn_single w J a

/-- The unitary gates at the input can be moved to the output. -/
theorem gprod_append_eq_frame (us l : List (Gate V q)) :
    gprod (l ++ us) = gprod (us ++ l.map (Gate.conj us)) := by
  rw [gprod_append, gprod_append, gprod_map_conj]
  simp only [Matrix.mul_assoc, gprod_mul_ginv_mul]

theorem gateVec_frame {us : List (Gate V q)} (hus : ∀ g ∈ us, g.IsUnitary) (w : Word V q)
    (l : List (Gate V q)) : gateVec w (l ++ us) = gprod us *ᵥ gateVec w (l.map (Gate.conj us)) := by
  rw [gateVec, gprod_append_eq_frame, gprod_append, ← mulVec_mulVec, normalize,
    vnorm_unitary_mulVec (gprod_mem_unitary hus), ← mulVec_smul]
  rfl

/-- Lemma 38 in the frame of the unitary gates is Lemma 38 in physical coordinates. -/
theorem vnorm_line_frame {us : List (Gate V q)} (hus : ∀ g ∈ us, g.IsUnitary) (w : Word V q)
    (l : List (Gate V q)) (J : Finset V) (A : Op V q) :
    vnorm ((rowProj (gateRow (l.map (Gate.conj us)) w) J - ket (gateVec w (l.map (Gate.conj us)))) *ᵥ
        (A *ᵥ gateVec w (l.map (Gate.conj us)))) =
      vnorm ((rowProj (gateRow (l ++ us) w) J - ket (gateVec w (l ++ us))) *ᵥ
        ((gprod us * A * ginv us) *ᵥ gateVec w (l ++ us))) := by
  have h1 := vnorm_rowProj_frame (l := l.map (Gate.conj us)) hus w J (gprod us * A * ginv us)
    (gateVec w (l.map (Gate.conj us)))
  have e : ginv us * (gprod us * A * ginv us) * gprod us = A := by
    simp only [Matrix.mul_assoc, ginv_mul_gprod_mul, ginv_mul_gprod, Matrix.mul_one]
  rw [e, ← gateVec_frame hus, ← gateRow_congr (w := w) (gprod_append_eq_frame us l)] at h1
  exact h1.symm

end Range

/-! ### Lemma 38 for the physical list -/

section Physical
variable {L q : ℕ} [NeZero L]

/-- The relation between the physical unitaries `us` and the ideal list `ds`, `vs`: the field `range` of
`IdealBranch`. -/
def RangeRel (ρ : ℕ) (w : Word (Site L) q) (us vs ds : List (Gate (Site L) q)) : Prop :=
  ∀ (J : Finset (Site L)) (v : Word (Site L) q → ℂ), RightOn w J v →
    ∃ v' : Word (Site L) q → ℂ, RightOn w (univ.filter fun y => nbhd {y} ρ ⊆ J) v' ∧
      gprod us *ᵥ v = gprod ds *ᵥ (gprod vs *ᵥ v')

variable {ρ : ℕ} {w : Word (Site L) q} {us vs ds m : List (Gate (Site L) q)}

/-- **The kernels of the physical and of the ideal rows.** -/
theorem RangeRel.rowProj_mulVec (h : RangeRel ρ w us vs ds) {J : Finset (Site L)} {v : Word (Site L) q → ℂ}
    (hv : rowProj (gateRow (m ++ us) w) J *ᵥ v = v) :
    rowProj (gateRow (m ++ ds ++ vs) w) (univ.filter fun y => nbhd {y} ρ ⊆ J) *ᵥ v = v := by
  rw [rowProj_mulVec_eq_self_iff_rightOn] at hv ⊢
  obtain ⟨v', hv', h1⟩ := h J _ hv
  have h2 : v = gprod (m ++ ds ++ vs) *ᵥ v' := by
    calc v = gprod (m ++ us) *ᵥ (ginv (m ++ us) *ᵥ v) := by rw [mulVec_mulVec, gprod_mul_ginv, one_mulVec]
      _ = gprod m *ᵥ (gprod ds *ᵥ (gprod vs *ᵥ v')) := by
          rw [← h1, gprod_append m us, ← mulVec_mulVec]
      _ = _ := by rw [gprod_append, gprod_append, ← mulVec_mulVec, ← mulVec_mulVec]
  rwa [h2, mulVec_mulVec, ginv_mul_gprod, one_mulVec]

/-- The state of the physical list is the state of the ideal list. -/
theorem RangeRel.exists_gateVec_eq (h : RangeRel ρ w us vs ds) (m : List (Gate (Site L) q)) :
    ∃ a : ℂ, gateVec w (m ++ us) = a • (gprod (m ++ ds ++ vs) *ᵥ Pi.single w 1) := by
  have h1 : (univ.filter fun y : Site L => nbhd {y} ρ ⊆ univ) = univ := by simp
  obtain ⟨v', hv', h2⟩ := h univ (Pi.single w 1) (by simpa using rightOn_single w univ 1)
  rw [h1] at hv'
  obtain ⟨a, ha⟩ := exists_gateVec_eq_smul w (m ++ us)
  refine ⟨a * v' w, ?_⟩
  rw [ha, gprod_append, ← mulVec_mulVec, h2, eq_smul_single_of_rightOn hv', gprod_append, gprod_append,
    ← mulVec_mulVec, ← mulVec_mulVec]
  simp only [mulVec_smul, smul_smul, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]

/-- **Lemma 38 for the physical list.** The constants `K`, `K'`, `M`, `c` determine a length `ℓ₀` and a rate
`c₂ > 0`. Let `Fs`, `vs` be ideal layers, and let `ds` be defects such that the product of the physical
unitaries `us` is related to `ds` and `vs` by `RangeRel`. Let `m` be a list of gates such that `m ++ ds` is a
sublist of the gates of `Fs`. Conjugate `m` by the physical unitaries, and keep the rows at the sites `J`. If
`A` is a contraction on `X`, and if all sites whose ball of radius `ρ` is not contained in `J` have distance
at least `r` from a neighborhood of `X`, then the kernel projection acts on `A ψ` like the projection onto
the line of `ψ`, up to an error `O(e^{-c₂ r log ℓ})`. -/
theorem exists_line_physical (K K' M : ℕ) {c : ℝ} (hc : 0 < c) : ∃ (ℓ₀ : ℕ) (c₂ : ℝ), 1 ≤ ℓ₀ ∧ 0 < c₂ ∧
    ∀ {L q ℓ N ρ R' : ℕ} [NeZero L] {Fs : List (ℕ × List (Gate (Site L) q))}
      {us vs ds : List (Gate (Site L) q)} {w : Word (Site L) q}, ℓ₀ ≤ ℓ →
      IdealLayers K K' M ℓ N c Fs vs → (∀ g ∈ us, g.IsUnitary) → (∀ Z, cone us.reverse Z ⊆ nbhd Z R') →
      RangeRel ρ w us vs ds → ∀ {m : List (Gate (Site L) q)},
      (m ++ ds).Sublist (Fs.map Prod.snd).flatten → ∀ (J X : Finset (Site L)) {A : Op (Site L) q} {r : ℕ},
      SupportedOn X A → ‖A‖ ≤ 1 →
      (∀ i, ¬ nbhd {i} ρ ⊆ J → ∀ x ∈ nbhd X (R' + K' * ℓ), r ≤ Site.dist x i) →
      vnorm ((rowProj (gateRow (m.map (Gate.conj us)) w) J - ket (gateVec w (m.map (Gate.conj us)))) *ᵥ
        (A *ᵥ gateVec w (m.map (Gate.conj us)))) ≤
          (2 + 64 * #(nbhd X (R' + K' * ℓ))) * Real.exp (-(c₂ * (r * Real.log ℓ))) := by
  have hC : 1 ≤ idealConst K K' M := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨ℓ₀, h1, h2⟩ := exists_line_projection_frame (idealConst K K' M) 4 2 hC (half_pos hc)
  refine ⟨ℓ₀, c / 2 / (1600 * idealConst K K' M), h1, by positivity, ?_⟩
  intro L q ℓ N ρ R' _ Fs us vs ds w hℓ h hus hcone hrel m hm J X A r hA hA1 hr
  -- the sublist of the ideal layers
  have e1 : ((radiusLayers (conjLayers vs Fs)).flatten.map Prod.snd) =
      (Fs.map Prod.snd).flatten.map (Gate.conj vs) := by
    rw [radiusLayers, map_snd_flatten_radiusLayers, conjLayers, List.map_map, List.map_flatten, List.map_map]
    rfl
  obtain ⟨l', hl', e2⟩ := List.sublist_map_iff.mp (e1 ▸ hm.map (Gate.conj vs))
  obtain ⟨ls, hls, rfl⟩ := exists_forall₂_sublist hl'
  have hW := (h.weakLayers hc.le (h1.trans hℓ)).sublist hls
  have e3 : gprod (vs ++ ls.flatten.map Prod.snd) = gprod (m ++ ds ++ vs) := by
    rw [← e2, ← gprod_append_eq_frame]
  -- the operator in physical coordinates
  have hA' : SupportedOn (cone us.reverse X) (gprod us * A * ginv us) := supportedOn_conj_reverse us hA
  have hA1' : ‖gprod us * A * ginv us‖ ≤ 1 := by rwa [norm_conj_reverse_of_isUnitary hus]
  have hsub : cone vs (cone us.reverse X) ⊆ nbhd X (R' + K' * ℓ) := by
    refine (h.cone _).trans ((nbhd_mono (hcone X) le_rfl).trans ?_)
    rw [nbhd_nbhd]
  obtain ⟨a, ha⟩ := hrel.exists_gateVec_eq m
  rw [vnorm_line_frame hus]
  refine (vnorm_sub_ket_le_of_range (rowProj_isProj _ _) (rowProj_isProj _ _)
    (fun v hv => hrel.rowProj_mulVec hv) (rowProj_mulVec_gateVec w _ J) _).trans ?_
  rw [← gateRow_congr (w := w) e3]
  refine (h2 (l := r) hℓ Site.isDist card_distBall_site_le hW h.unitary w (vnorm_gateVec w _)
    ⟨a, by rw [ha, e3]⟩ _ _ hA' hA1' fun i hi x hx => ?_).trans ?_
  · refine hr i (fun h3 => hi (mem_filter.mpr ⟨mem_univ i, h3⟩)) x (hsub hx)
  · refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h3 : (#(cone vs (cone us.reverse X)) : ℝ) ≤ #(nbhd X (R' + K' * ℓ)) := by
      exact_mod_cast card_le_card hsub
    push_cast
    linarith

/-- **The support of the kernel projection** of a list of layers of total diameter `R`, conjugated by unitary
gates of range `R'`. -/
theorem supportedOn_rowProj_conj {ls : List (List (Gate (Site L) q))} {R R' : ℕ}
    (hls : TotalDiamLE Gate.supp ls R) (hcone : ∀ Z, cone us Z ⊆ nbhd Z R')
    (hcone' : ∀ Z, cone us.reverse Z ⊆ nbhd Z R') (hm : m.Sublist ls.flatten) (J : Finset (Site L)) :
    SupportedOn (nbhd J (R' + R + R')) (rowProj (gateRow (m.map (Gate.conj us)) w) J) := by
  refine supportedOn_rowProj fun i hi => ?_
  have e : gateRow (m.map (Gate.conj us)) w i =
      ginv us * (gprod m * (gprod us * wrongLetter w i * ginv us) * ginv m) * gprod us := by
    have h1 : ginv (m.map (Gate.conj us)) = ginv us * ginv m * gprod us := by
      have h2 := ginv_mul_gprod (m.map (Gate.conj us))
      rw [gprod_map_conj] at h2
      have h3 : ginv us * ginv m * gprod us * (ginv us * gprod m * gprod us) = 1 := by
        simp only [Matrix.mul_assoc, gprod_mul_ginv_mul, ginv_mul_gprod_mul, ginv_mul_gprod]
      have h4 := mul_eq_one_comm.mp h2
      calc ginv (m.map (Gate.conj us)) = 1 * ginv (m.map (Gate.conj us)) := (Matrix.one_mul _).symm
        _ = ginv us * ginv m * gprod us * ((ginv us * gprod m * gprod us) * ginv (m.map (Gate.conj us))) := by
            rw [← h3, Matrix.mul_assoc]
        _ = _ := by rw [h4, Matrix.mul_one]
    rw [gateRow, gprod_map_conj, h1]
    simp only [Matrix.mul_assoc]
  rw [e]
  refine (supportedOn_conj us (supportedOn_conj_reverse m (supportedOn_conj_reverse us
    (supportedOn_wrongLetter w i)))).mono ?_
  have h1 : cone m.reverse (cone us.reverse {i}) ⊆ nbhd (cone us.reverse {i}) R :=
    (cone_sublist hm.reverse).trans (hls.cone_reverse_subset _)
  calc cone us (cone m.reverse (cone us.reverse {i})) ⊆ nbhd (nbhd (nbhd {i} R') R) R' :=
        (hcone _).trans (nbhd_mono (h1.trans (nbhd_mono (hcone' _) le_rfl)) le_rfl)
    _ = nbhd {i} (R' + R + R') := by rw [nbhd_nbhd, nbhd_nbhd, add_assoc]
    _ ⊆ _ := nbhd_mono (singleton_subset_iff.mpr hi) le_rfl

end Physical

end FastLocality

end GibbsDepth
