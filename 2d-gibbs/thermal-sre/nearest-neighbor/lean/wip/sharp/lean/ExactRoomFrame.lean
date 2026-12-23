import GibbsDepth.ExactRepair

/-!
# Geometry for making room with exact data

Tools for `ExactRoom.lean` (part H2 of the change of scale with circuits).

* `ExactRoom.noisy_resolution_explicit`: Lemma 25 (`MakingRoom.noisy_resolution`) for an explicitly given resolution,
  with explicit noise gates `V K_x V⁻¹`.
* `ExactRoom.frame_explicit`: Section 17.4 (`MakingRoom.exists_frame`) for a branch that is already split into weak
  layers and a unitary frame; the frame of the output is the given one, and every weak gate is an explicit conjugate.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open MakingRoom

namespace ExactRoom

section Resolution
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q]

/-- **Lemma 25 with explicit noise gates.** `MakingRoom.noisy_resolution` for a resolution given explicitly; the input
words and the sets of maximally mixed spins are kept, and the noise gates are `V K_x V⁻¹` with explicit one-site
gates `K_x` of size at most `9 t`. -/
theorem noisy_resolution_explicit {k₁ y ρ : ℕ} {K η δ t : ℝ} {lV : List (Gate (Site L) q)}
    {κ : Type} [Fintype κ] {c : κ → ℝ} {G : κ → List (List (Gate (Site L) q))} {w : κ → Word (Site L) q}
    {R : κ → Finset (Site L)} (hV : LocalCost ρ K lV) (hc : ∀ z, 0 ≤ c z) (hG : ∀ z, IsBranch k₁ y η (G z))
    (hsum : gprod lV * (gprod lV)ᴴ = ∑ z, (c z : ℂ) •
      (gprod (G z).flatten * inputDens (w z) (R z) * (gprod (G z).flatten)ᴴ))
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 6) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hsmall : (stabilityConst q / t ^ 2) ^ ((2 * (k₁ * y + ρ) + 1) ^ 2) *
      (2 * Real.exp (4 * ((((2 * (k₁ * y + ρ) + 1) ^ 2 : ℕ) : ℝ) * K +
        ((k₁ * (2 * (k₁ * y) + 1) ^ 2 : ℕ) : ℝ) * max η 0)) * (δ / (1 - δ))) ≤
        1 / (1000 * ((max 2 ((4 * (k₁ * y + ρ) + 1) ^ 2) : ℕ) : ℝ))) :
    ∃ (wt : κ → (Site L → NoiseIndex q) → ℝ) (n₀ : (Site L → NoiseIndex q) → Site L → Gate (Site L) q),
      (∀ z u, 0 < wt z u) ∧ (∀ u x, (n₀ u x).supp = {x}) ∧ (∀ u x, (n₀ u x).size ≤ 9 * t) ∧
      gprod lV * (gprod lV)ᴴ = ∑ z, ∑ u, ((c z * wt z u : ℝ) : ℂ) •
        ((gprod ((univ : Finset (Site L)).toList.map fun x => Gate.push lV (n₀ u x)) * gprod (G z).flatten) *
          productOp (noisyDens δ (w z) (R z)) *
          (gprod ((univ : Finset (Site L)).toList.map fun x => Gate.push lV (n₀ u x)) *
            gprod (G z).flatten)ᴴ) := by
  obtain ⟨-, -, hK0, -⟩ := LocalCost.exists_cost hV
  set ρ₂ := k₁ * y + ρ with hρ₂
  -- the branch products seen from the input of `V`
  set ℓ : κ → List (Gate (Site L) q) := fun z => lV.reverse.map Gate.symm ++ (G z).flatten with hℓ
  have hℓ1 : ∀ z, gprod (ℓ z) = ginv lV * gprod (G z).flatten := fun z => by
    rw [hℓ, gprod_append, ← ginv_eq_gprod]
  have hsum' : ∑ z, (c z : ℂ) • (gprod (ℓ z) * inputDens (w z) (R z) * (gprod (ℓ z))ᴴ) = 1 := by
    have h1 : ginv lV * (gprod lV * (gprod lV)ᴴ) * (ginv lV)ᴴ = 1 := by
      rw [← Matrix.mul_assoc, ginv_mul_gprod, Matrix.one_mul, ← conjTranspose_mul, ginv_mul_gprod,
        conjTranspose_one]
    rw [hsum, Matrix.mul_sum, Matrix.sum_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hℓ1, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hrev : ∀ z, (ℓ z).reverse = (G z).flatten.reverse ++ lV.map Gate.symm := fun z => by
    rw [hℓ, List.reverse_append, List.map_reverse, List.reverse_reverse]
  have hcone0 : ∀ z x, cone (G z).flatten.reverse {x} ⊆ nbhd {x} (k₁ * y) := fun z x =>
    (hG z).1.cone_reverse_subset_nbhd {x}
  have hcone1 : ∀ z x, cone lV (cone (G z).flatten.reverse {x}) ⊆ nbhd {x} ρ₂ := fun z x => by
    refine (hV.cone_subset _).trans ?_
    rw [hρ₂, ← nbhd_nbhd]
    exact nbhd_mono (hcone0 z x) le_rfl
  have hcone : ∀ z x, cone (ℓ z).reverse {x} ⊆ nbhd {x} ρ₂ := fun z x => by
    rw [hrev, cone_append, cone_map_of_supp_eq Gate.symm (fun _ => rfl)]
    exact hcone1 z x
  -- the factors of `R_z` in the cone of a site and off the site
  set Gx : κ → Site L → Op (Site L) q := fun z x => gprod (hit (ℓ z).reverse {x}).reverse with hGx
  set G'x : κ → Site L → Op (Site L) q := fun z x => ginv (hit (ℓ z).reverse {x}).reverse
    with hG'x
  set Fx : κ → Site L → Op (Site L) q := fun z x => G'x z x * gprod (ℓ z) with hFx
  have hsupp : ∀ z x, ∀ g ∈ (hit (ℓ z).reverse {x}).reverse, g.supp ⊆ nbhd {x} ρ₂ :=
    fun z x g hg => (supp_subset_cone (List.mem_reverse.mp hg)).trans (hcone z x)
  have hF : ∀ z x, SupportedOn {x}ᶜ (Fx z x) := fun z x => by
    obtain ⟨m, -, hm, -, he⟩ := gprod_eq_hit_reverse_mul (ℓ z) {x}
    have e : Fx z x = gprod m := by
      simp only [hFx, hG'x]
      rw [he, ginv_mul_gprod_mul]
    rw [e]
    exact supportedOn_gprod fun g hg => subset_compl_iff_disjoint_right.mpr (hm g hg)
  -- the cost of the gates in the cone
  have hS : ∀ z x, ((hit (ℓ z).reverse {x}).map optCost).sum ≤
      (((2 * ρ₂ + 1) ^ 2 : ℕ) : ℝ) * K + ((k₁ * (2 * (k₁ * y) + 1) ^ 2 : ℕ) : ℝ) * max η 0 := by
    intro z x
    rw [hrev, hit_append, hit_map_of_supp_eq Gate.symm (fun _ => rfl), List.map_append,
      List.sum_append, List.map_map]
    have e : (optCost ∘ Gate.symm : Gate (Site L) q → ℝ) = optCost := funext optCost_symm
    rw [e, add_comm]
    refine add_le_add ?_ ?_
    · refine (LocalCost.sum_hit_le hV (hcone1 z x)).trans ?_
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_nbhd_singleton_le x ρ₂)) hK0
    · have h1 : ∀ g ∈ hit (G z).flatten.reverse {x}, optCost g ≤ max η 0 := fun g hg => by
        have hg' := List.mem_reverse.mp (mem_of_mem_hit hg)
        exact optCost_le (Gate.costLE_of_isUnitary_or_size_le (((hG z).2 g hg').imp_right
          fun h => h.trans (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)
      have h2 := List.sum_le_card_nsmul _ _ fun a ha => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
        exact h1 g hg
      rw [List.length_map, nsmul_eq_mul] at h2
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (le_max_right _ _))
      have h3 := (hG z).1.reverse.length_hit_le {x}
      rw [← List.reverse_flatten, card_singleton, one_mul] at h3
      exact_mod_cast h3
  obtain ⟨wt, hwt, heq⟩ := noise_restored (cone := fun _ x => nbhd {x} ρ₂) (G := Gx) (G' := G'x)
    (F := Fx) ht0 (by linarith) hδ0 hδ1 hsum'
    (fun z x => mem_nbhd_singleton.mpr (by rw [Site.dist_self]; exact Nat.zero_le _))
    (fun z x => supportedOn_gprod (hsupp z x))
    (fun z x => supportedOn_ginv (hsupp z x))
    (fun z x => ginv_mul_gprod _) hF
    (fun z x => by simp only [hFx, hG'x, hGx]; rw [gprod_mul_ginv_mul])
    (fun z x => by
      have h1 := norm_gprod_le_exp (fun g (_ : g ∈ (hit (ℓ z).reverse {x}).reverse) =>
        costLE_optCost g)
      have h2 := norm_ginv_le_exp (fun g (_ : g ∈ (hit (ℓ z).reverse {x}).reverse) =>
        costLE_optCost g)
      rw [List.map_reverse, List.sum_reverse] at h1 h2
      have h3 := Real.exp_le_exp.mpr (hS z x)
      have h4 : ‖Gx z x‖ ^ 2 * ‖G'x z x‖ ^ 2 ≤ Real.exp ((hit (ℓ z).reverse {x}).map optCost).sum ^ 2 *
          Real.exp ((hit (ℓ z).reverse {x}).map optCost).sum ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) h2 2)
          (by positivity) (by positivity)
      refine h4.trans ?_
      rw [← pow_add, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have h5 := hS z x
      push_cast at h5 ⊢
      linarith)
    (fun z x => card_nbhd_singleton_le x ρ₂) (le_max_left _ _)
    (fun z x => by
      refine le_trans (card_le_card fun x' hx' => ?_) ((card_nbhd_singleton_le x (ρ₂ + ρ₂)).trans
        (le_trans (by ring_nf; exact le_rfl) (le_max_right _ _)))
      rw [mem_filter] at hx'
      have h1 := hx'.2
      rw [disjoint_nbhd_nbhd, disjoint_singleton_left, not_not, mem_nbhd_singleton] at h1
      rw [mem_nbhd_singleton, Site.dist_comm]
      exact h1)
    hsmall
  -- the noise gates
  have hn := fun z : Site L → NoiseIndex q => exists_noiseGates ht0.le ht1 z
  choose n₀ hn₀s hn₀size hn₀prod using hn
  refine ⟨wt, n₀, hwt, hn₀s, hn₀size, ?_⟩
  have key : ∀ z (u : Site L → NoiseIndex q), gprod lV * (noiseAll t u * (gprod (ℓ z) *
      inputNoise δ (inputDens (w z) (R z)) * (gprod (ℓ z))ᴴ) * (noiseAll t u)ᴴ) * (gprod lV)ᴴ =
      (gprod ((univ : Finset (Site L)).toList.map fun x => Gate.push lV (n₀ u x)) *
        gprod (G z).flatten) * productOp (noisyDens δ (w z) (R z)) *
      (gprod ((univ : Finset (Site L)).toList.map fun x => Gate.push lV (n₀ u x)) *
        gprod (G z).flatten)ᴴ := fun z u => by
    have e : ((univ : Finset (Site L)).toList.map fun x => Gate.push lV (n₀ u x)) =
        ((univ : Finset (Site L)).toList.map (n₀ u)).map (Gate.push lV) := by
      rw [List.map_map]; rfl
    rw [e, gprod_map_push, ← hn₀prod, hℓ1, inputNoise_inputDens]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have h1 : gprod lV * (gprod lV)ᴴ = gprod lV * 1 * (gprod lV)ᴴ := by rw [Matrix.mul_one]
  rw [h1, ← heq, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, key]


end Resolution

section Frame
variable {L : ℕ} [NeZero L] {q : ℕ}

/-- **Section 17.4 with the frame given.** `MakingRoom.exists_frame` for a branch `gprod ws * gprod us` that is already
split into weak layers `ws` and unitary layers `us`: the frame of the output is `us` itself, and every weak gate is the
conjugate by `us` of a thermal gate, of a noise gate or of a gate of `ws`. -/
theorem frame_explicit {k₁ y ρ p ℓs : ℕ} {η : ℝ} {ws us : List (List (Gate (Site L) q))}
    (hus : Layered k₁ y us) (husu : ∀ g ∈ us.flatten, g.IsUnitary) (hwsl : ws.length ≤ k₁)
    (hws : ∀ w ∈ ws, (w.Pairwise fun g h => Commute g.op h.op) ∧
      (∀ g ∈ w, g.size ≤ η ∧ DiamLE g.supp (y + 2 * (k₁ * y))) ∧
      ∀ x, (w.filter fun g => x ∈ g.supp).length ≤ (2 * (k₁ * y) + 1) ^ 2)
    {n : Site L → Gate (Site L) q} (hn : ∀ x, (n x).supp ⊆ nbhd {x} ρ)
    (hnc : ∀ x x', x ≠ x' → Commute (n x).op (n x').op)
    {D : ℕ → List (List (Gate (Site L) q))} {dT degT lenT : ℕ → ℕ}
    (hDlay : ∀ j < p, ∀ m ∈ D j, DisjointLayer m)
    (hDdiam : ∀ j < p, ∀ g ∈ (D j).flatten, DiamLE g.supp (dT j))
    (hDdeg : ∀ j < p, ∀ g ∈ (D j).flatten,
      (D j).flatten.countP (fun g' => ¬ Disjoint g'.supp (nbhd g.supp (2 * (k₁ * y)))) ≤ degT j) :
    ∃ lss : List (List (WGate L q)),
      thermalProd p D * (gprod ((univ : Finset (Site L)).toList.map n) * (gprod ws.flatten * gprod us.flatten)) =
        gprod us.flatten * wprod lss.flatten ∧
      (∀ e ∈ lss.flatten, e.center = centerOf e.gate.supp ∧
        ((∃ j < p, ∃ g ∈ (D j).flatten, e.gate = Gate.conj us.flatten g ∧ e.len = lenT j) ∨
          (∃ x, e.gate = Gate.conj us.flatten (n x) ∧ e.len = ℓs) ∨
          (∃ g ∈ ws.flatten, e.gate = Gate.conj us.flatten g ∧ e.len = ℓs))) ∧
      (∀ A : Finset (Site L), (lss.flatten.filter fun e => ¬ Disjoint e.gate.supp A).length ≤
        ∑ j ∈ range p, (D j).flatten.countP (fun g => ¬ Disjoint g.supp (nbhd A (k₁ * y))) +
          #(nbhd A (ρ + k₁ * y)) + k₁ * (#(nbhd A (k₁ * y)) * (2 * (k₁ * y) + 1) ^ 2)) ∧
      ∀ w : ℕ, TotalDiamLE wsupp (lss.map (List.filter fun e => e.len ≤ w))
        (∑ j ∈ range p, (D j).length * ((degT j + 1) *
            if lenT j ≤ w then dT j + 2 * (k₁ * y) else 0) +
          ((2 * (2 * (ρ + k₁ * y)) + 1) ^ 2 + 1) * (2 * (ρ + k₁ * y)) +
          k₁ * (((2 * (y + 2 * (k₁ * y) + 2 * (k₁ * y)) + 1) ^ 2 * (2 * (k₁ * y) + 1) ^ 2 + 1) *
            (y + 2 * (k₁ * y) + 2 * (k₁ * y)))) := by
  set U := us.flatten with hU
  set r := k₁ * y with hr
  set ρ' := ρ + r with hρ'
  have hUc : ∀ Z, cone U Z ⊆ nbhd Z r := hus.cone_subset_nbhd
  have hnU : ∀ x, cone U (n x).supp ⊆ nbhd {x} ρ' := fun x => by
    refine (hUc _).trans ?_
    rw [hρ', ← nbhd_nbhd]
    exact nbhd_mono (hn x) le_rfl
  -- the blocks
  set blkT : ℕ → List (Gate (Site L) q) → Block L q := fun j m =>
    ⟨m.map (Gate.conj U), lenT j, degT j, dT j + 2 * r⟩ with hblkT
  set bT : List (Block L q) := (List.range p).reverse.flatMap fun j => (D j).map (blkT j) with hbT
  set bN : Block L q := ⟨(univ : Finset (Site L)).toList.map (fun x => Gate.conj U (n x)), ℓs,
    (2 * (2 * ρ') + 1) ^ 2, 2 * ρ'⟩ with hbN
  set blkW : List (Gate (Site L) q) → Block L q := fun w => ⟨w.map (Gate.conj U), ℓs,
    (2 * (y + 2 * r + 2 * r) + 1) ^ 2 * (2 * r + 1) ^ 2, y + 2 * r + 2 * r⟩ with hblkW
  set bW : List (Block L q) := ws.map blkW with hbW
  have hgoodT : ∀ j < p, ∀ m ∈ D j, (blkT j m).Good := fun j hj m hm => by
    refine ⟨List.pairwise_map.mpr ((hDlay j hj m hm).imp fun hd => Gate.commute_conj
      (Gate.commute hd) U), fun g' hg' => ?_, fun g' hg' => ?_⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
      simp only [hblkT]
      rw [List.countP_map]
      refine (List.countP_mono_left fun g'' _ h => ?_).trans
        (((List.sublist_flatten_of_mem hm).countP_le).trans (hDdeg j hj g
          (List.mem_flatten.mpr ⟨m, hm, hg⟩)))
      simp only [Function.comp_apply, Gate.conj_supp, decide_eq_true_eq] at h ⊢
      exact not_disjoint_of_cone hUc h
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
      exact GateCalculus.diamLE_mono ((hDdiam j hj g (List.mem_flatten.mpr ⟨m, hm, hg⟩)).nbhd r)
        (hUc g.supp) le_rfl
  have hgoodN : bN.Good := by
    refine ⟨List.pairwise_map.mpr ((nodup_toList univ).imp fun hne => Gate.commute_conj
      (hnc _ _ hne) U), fun g' hg' => ?_, fun g' hg' => ?_⟩
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hg'
      simp only [hbN]
      rw [List.countP_map]
      have e := LocalStability.countP_toList (univ : Finset (Site L))
        (fun x' => ¬ Disjoint (Gate.conj U (n x)).supp (Gate.conj U (n x')).supp)
      refine (le_of_eq e).trans ((card_le_card fun x' hx' => ?_).trans
        (card_nbhd_singleton_le x (2 * ρ')))
      have h1 := (mem_filter.mp hx').2
      simp only [Gate.conj_supp] at h1
      have h2 : ¬ Disjoint (nbhd {x} ρ') (nbhd {x'} ρ') := fun hd =>
        h1 (disjoint_of_subset_left (hnU x) (disjoint_of_subset_right (hnU x') hd))
      rw [disjoint_nbhd_nbhd, disjoint_singleton_left, not_not, mem_nbhd_singleton,
        ← two_mul] at h2
      rw [mem_nbhd_singleton, Site.dist_comm]
      exact h2
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hg'
      exact GateCalculus.diamLE_mono (diamLE_nbhd_singleton x ρ') (hnU x) le_rfl
  have hgoodW : ∀ w ∈ ws, (blkW w).Good := fun w hw => by
    obtain ⟨hw1, hw2, hw3⟩ := hws w hw
    refine ⟨List.pairwise_map.mpr (hw1.imp fun hc => Gate.commute_conj hc U), fun g' hg' => ?_,
      fun g' hg' => ?_⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
      simp only [hblkW]
      rw [List.countP_map]
      refine (List.countP_mono_left (q := fun g'' => ¬ Disjoint g''.supp (nbhd g.supp (2 * r)))
        fun g'' _ h => ?_).trans ?_
      · simp only [Function.comp_apply, Gate.conj_supp, decide_eq_true_eq] at h ⊢
        exact not_disjoint_of_cone hUc h
      · rw [List.countP_eq_length_filter]
        refine (length_filter_not_disjoint_le (S := Gate.supp) hw3 _).trans
          (Nat.mul_le_mul_right _ ?_)
        exact card_nbhd_le_of_diamLE (hw2 g hg).2 _
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
      exact GateCalculus.diamLE_mono (((hw2 g hg).2).nbhd r) (hUc g.supp) le_rfl
  have hgood : ∀ b ∈ bT ++ [bN] ++ bW, b.Good := fun b hb => by
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨j, hj, hb⟩ := List.mem_flatMap.mp hb
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hb
        exact hgoodT j (List.mem_range.mp (List.mem_reverse.mp hj)) m hm
      · rw [List.mem_singleton.mp hb]; exact hgoodN
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
      exact hgoodW w hw
  obtain ⟨lss, h1, h2, h3, h4⟩ := exists_relayer (bT ++ [bN] ++ bW) hgood
  set Tl := (List.range p).reverse.flatMap fun j => (D j).flatten with hTl
  set nl := (univ : Finset (Site L)).toList.map n with hnl
  have hflat : (bT ++ [bN] ++ bW).flatMap Block.gates = (Tl ++ nl ++ ws.flatten).map (Gate.conj U) := by
    simp only [List.flatMap_append, List.map_append, hbT, hTl, hbW, hnl, hbN, List.flatMap_map,
      hblkT, hblkW, List.map_flatMap, List.flatMap_singleton, List.map_map, List.map_flatten,
      List.flatMap_assoc]
    simp only [List.flatMap_def]
    rfl
  refine ⟨lss, ?_, fun e he => ?_, fun A => ?_, fun w => ?_⟩
  · -- the product
    have hT : thermalProd p D = gprod Tl := by
      rw [thermalProd, hTl, List.flatMap_def, gprod_flatten, List.map_map]
      rfl
    rw [wprod, h2, hflat, gprod_map_conj, hT, gprod_append, gprod_append]
    simp only [← Matrix.mul_assoc, gprod_mul_ginv, Matrix.one_mul]
  · -- the origin of each weak gate
    obtain ⟨b, hb, hgb, hlen, hcen⟩ := h1 e he
    refine ⟨hcen, ?_⟩
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨j, hj, hb⟩ := List.mem_flatMap.mp hb
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hb
        obtain ⟨g, hg, hge⟩ := List.mem_map.mp hgb
        have hj' := List.mem_range.mp (List.mem_reverse.mp hj)
        exact Or.inl ⟨j, hj', g, List.mem_flatten.mpr ⟨m, hm, hg⟩, hge.symm, hlen⟩
      · rw [List.mem_singleton.mp hb] at hgb hlen
        obtain ⟨x, -, hx⟩ := List.mem_map.mp hgb
        exact Or.inr (Or.inl ⟨x, hx.symm, hlen⟩)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
      obtain ⟨g, hg, hge⟩ := List.mem_map.mp hgb
      exact Or.inr (Or.inr ⟨g, List.mem_flatten.mpr ⟨w, hw, hg⟩, hge.symm, hlen⟩)
  · -- counting
    have e1 : (lss.flatten.filter fun e => ¬ Disjoint e.gate.supp A).length =
        ((Tl ++ nl ++ ws.flatten).map (Gate.conj U)).countP fun g => ¬ Disjoint g.supp A := by
      rw [← List.countP_eq_length_filter, ← hflat, ← h3.countP_eq, List.countP_map]
      rfl
    rw [e1, List.countP_map, List.countP_append, List.countP_append]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · refine (List.countP_mono_left (q := fun g => ¬ Disjoint g.supp (nbhd A r))
        fun g _ h => ?_).trans (le_of_eq ?_)
      · simp only [Function.comp_apply, Gate.conj_supp, decide_eq_true_eq] at h ⊢
        exact not_disjoint_of_cone' hUc h
      · rw [hTl, List.countP_flatMap, List.map_reverse, List.sum_reverse,
          ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
        rfl
    · rw [hnl, List.countP_map]
      have e := LocalStability.countP_toList (univ : Finset (Site L))
        (fun x => ¬ Disjoint (Gate.conj U (n x)).supp A)
      refine (le_of_eq e).trans (card_le_card fun x hx => ?_)
      have h5 := (mem_filter.mp hx).2
      simp only [Gate.conj_supp] at h5
      have h6 : ¬ Disjoint (nbhd {x} ρ') A := fun hd => h5 (disjoint_of_subset_left (hnU x) hd)
      rw [disjoint_nbhd_comm, disjoint_singleton_left, not_not] at h6
      exact h6
    · rw [List.countP_flatten]
      have h5 : ∀ c ∈ ws.map (List.countP ((fun g => decide ¬ Disjoint g.supp A) ∘ Gate.conj U)),
          c ≤ #(nbhd A r) * (2 * r + 1) ^ 2 := fun c hc => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
        refine (List.countP_mono_left (q := fun g => ¬ Disjoint g.supp (nbhd A r))
          fun g _ h => ?_).trans ?_
        · simp only [Function.comp_apply, Gate.conj_supp, decide_eq_true_eq] at h ⊢
          exact not_disjoint_of_cone' hUc h
        · rw [List.countP_eq_length_filter]
          exact length_filter_not_disjoint_le (S := Gate.supp) (hws w hw).2.2 _
      refine (List.sum_le_card_nsmul _ _ h5).trans ?_
      rw [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hwsl
  · -- cones
    refine (h4 w).mono ?_
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append]
    refine add_le_add (add_le_add (le_of_eq ?_) ?_) ?_
    · rw [hbT, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
        List.map_reverse, List.sum_reverse, ← List.sum_toFinset _ List.nodup_range,
        List.toFinset_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Function.comp_apply, List.map_map]
      have e : ((fun b : Block L q => (b.deg + 1) * if b.len ≤ w then b.diam else 0) ∘ blkT j) =
          fun _ => (degT j + 1) * if lenT j ≤ w then dT j + 2 * r else 0 := rfl
      rw [e, List.map_const', List.sum_replicate, smul_eq_mul]
    · simp only [List.map_singleton, List.sum_singleton, hbN]
      exact Nat.mul_le_mul_left _ (by split_ifs <;> simp)
    · rw [hbW, List.map_map]
      refine (List.sum_le_card_nsmul _ ((((2 * (y + 2 * r + 2 * r) + 1) ^ 2 * (2 * r + 1) ^ 2 + 1) *
        (y + 2 * r + 2 * r))) fun c hc => ?_).trans ?_
      · obtain ⟨w', -, rfl⟩ := List.mem_map.mp hc
        exact Nat.mul_le_mul_left _ (by simp only [hblkW]; split_ifs <;> simp)
      · rw [List.length_map, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hwsl


end Frame

end ExactRoom

end GibbsDepth
