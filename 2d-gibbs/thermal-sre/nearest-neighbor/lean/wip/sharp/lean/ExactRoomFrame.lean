import GibbsDepth.ExactRepair
import GibbsDepth.MakingRoom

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

/-! ### Lists of local weak changes, counted by anchors -/

section Local
variable {L : ℕ} [NeZero L] {q : ℕ}

/-- A list of weak changes near the gates of an anchor list `A`: the diameters are at most `d`, the sizes at most `a`,
and a set `W` meets at most `M` of them for every gate of `A` that meets the `r`-neighborhood of `W`. -/
structure LocalList (A : List (Gate (Site L) q)) (r d M : ℕ) (a : ℝ) (m : List (Gate (Site L) q)) : Prop where
  diam : ∀ g ∈ m, DiamLE g.supp d
  count : ∀ W, m.countP (fun g => ¬ Disjoint W g.supp) ≤ M * A.countP (fun g => ¬ Disjoint (nbhd W r) g.supp)
  size : ∀ g ∈ m, g.size ≤ a

namespace LocalList
variable {A A' m m₁ m₂ l : List (Gate (Site L) q)} {r r' d d' M M' M₁ M₂ : ℕ} {a a' : ℝ}

theorem mono (h : LocalList A r d M a m) (hr : r ≤ r') (hd : d ≤ d') (hM : M ≤ M') (ha : a ≤ a') :
    LocalList A r' d' M' a' m where
  diam g hg := (h.diam g hg).mono hd
  count W := (h.count W).trans (Nat.mul_le_mul hM (List.countP_mono_left fun g _ hg => by
    simp only [decide_eq_true_eq] at hg ⊢
    exact fun hd' => hg (disjoint_of_subset_left (nbhd_mono Subset.rfl hr) hd')))
  size g hg := (h.size g hg).trans ha

theorem anchor (h : LocalList A r d M a m) (hA : A.Sublist A') : LocalList A' r d M a m where
  diam := h.diam
  count W := (h.count W).trans (Nat.mul_le_mul_left _ hA.countP_le)
  size := h.size

theorem append (h₁ : LocalList A r d M₁ a m₁) (h₂ : LocalList A r d M₂ a m₂) :
    LocalList A r d (M₁ + M₂) a (m₁ ++ m₂) where
  diam g hg := (List.mem_append.mp hg).elim (h₁.diam g) (h₂.diam g)
  count W := by
    rw [List.countP_append, add_mul]
    exact Nat.add_le_add (h₁.count W) (h₂.count W)
  size g hg := (List.mem_append.mp hg).elim (h₁.size g) (h₂.size g)

theorem symm_reverse (h : LocalList A r d M a m) : LocalList A r d M a (m.reverse.map Gate.symm) where
  diam g hg := by
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact h.diam g₀ (List.mem_reverse.mp hg₀)
  count W := by
    rw [List.countP_map, List.countP_reverse]
    exact h.count W
  size g hg := by
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    rw [Gate.size_symm]
    exact h.size g₀ (List.mem_reverse.mp hg₀)

/-- **Conjugation through a common amplitude.** -/
theorem push {r₂ N₂ : ℕ} {K₂ : ℝ} (h : LocalList A r d M a m) (hl : CommonAmplitude r₂ N₂ K₂ l) (hK : 0 ≤ K₂)
    (ha : 0 ≤ a) : LocalList A (r₂ + r) (d + 2 * r₂) M
      (a * Real.exp (2 * (((2 * (d + r₂) + 1) ^ 2 * N₂ : ℕ) * K₂))) (m.map (Gate.push l)) where
  diam g hg := by
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact GateCalculus.diamLE_mono ((h.diam g₀ hg₀).nbhd r₂) (hl.cone_reverse_subset _) (by omega)
  count W := by
    rw [List.countP_map]
    refine (List.countP_mono_left (q := fun g => ¬ Disjoint (nbhd W r₂) g.supp) fun g _ hg => ?_).trans
      ((h.count _).trans (le_of_eq ?_))
    · simp only [Function.comp_apply, decide_eq_true_eq, Gate.push_supp] at hg ⊢
      intro hd'
      refine hg (disjoint_of_subset_right (hl.cone_reverse_subset _) ?_)
      exact disjoint_nbhd_comm.mpr hd'.symm |>.symm
    · rw [nbhd_nbhd]
  size g hg := by
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    obtain ⟨x, hx⟩ := DataRepair.exists_ball (h.diam g₀ hg₀)
    exact (hl.size_push_le hK hx).trans (mul_le_mul_of_nonneg_right (h.size g₀ hg₀) (Real.exp_pos _).le)

/-- The count at a site. -/
theorem countP_site_le (h : LocalList A r d M a m) {N : ℕ} (hA : ∀ x, A.countP (fun g => x ∈ g.supp) ≤ N)
    (x : Site L) : m.countP (fun g => x ∈ g.supp) ≤ M * ((2 * r + 1) ^ 2 * N) := by
  have h1 : m.countP (fun g => x ∈ g.supp) = m.countP (fun g => ¬ Disjoint {x} g.supp) :=
    List.countP_congr fun g _ => by simp [disjoint_singleton_left]
  rw [h1]
  refine (h.count {x}).trans (Nat.mul_le_mul_left _ ?_)
  have h2 := DataRepair.countP_meet_le (S := Gate.supp) hA (nbhd {x} r)
  refine (le_of_eq (List.countP_congr fun g _ => ?_)).trans (h2.trans (Nat.mul_le_mul_right _
    (card_nbhd_singleton_le x r)))
  simp only [decide_eq_true_eq]
  exact ⟨fun h' h'' => h' h''.symm, fun h' h'' => h' h''.symm⟩

/-- A local list is a weak product. -/
theorem weakProduct (h : LocalList A r d M a m) {N : ℕ} (hA : ∀ x, A.countP (fun g => x ∈ g.supp) ≤ N) :
    WeakProduct d (M * ((2 * r + 1) ^ 2 * N)) a m :=
  ⟨h.diam, h.countP_site_le hA, h.size⟩

end LocalList

/-- **The ratios of a list and its approximation** are local, anchored at the gates of the list. -/
theorem localList_ratioList {ι : Type*} {G G' : ι → Gate (Site L) q} {l : List ι} {ρ N d : ℕ} {K ε : ℝ}
    (h : CommonAmplitude ρ N K (l.map G)) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hs : ∀ i ∈ l, (G' i).supp = (G i).supp)
    (hd : ∀ i ∈ l, DiamLE (G i).supp d) (hsz : ∀ i ∈ l, ((G i).symm.mul (G' i)).size ≤ ε) :
    LocalList (l.map G) ρ (d + 2 * ρ) 1 (ε * Real.exp (2 * (((2 * (d + ρ) + 1) ^ 2 * N : ℕ) * K)))
      (DataRepair.ratioList G G' l) := by
  have hE : ∀ i ∈ l, ((G i).symm.mul (G' i)).supp = (G i).supp := fun i hi => by
    change (G i).supp ∪ (G' i).supp = _
    rw [hs i hi, union_self]
  have hcone : ∀ l₁ i l₂, l = l₁ ++ i :: l₂ → CommonAmplitude ρ N K (l₂.map G) := fun l₁ i l₂ e =>
    h.sublist (by rw [e]; exact ((List.sublist_cons_self i l₂).trans
      (List.sublist_append_right l₁ _)).map G)
  have hmem : ∀ l₁ i l₂, l = l₁ ++ i :: l₂ → i ∈ l := fun l₁ i l₂ e => by rw [e]; simp
  refine ⟨fun g hg => ?_, fun W => ?_, fun g hg => ?_⟩
  · obtain ⟨l₁, i, l₂, e, rfl⟩ := DataRepair.mem_ratioList.mp hg
    rw [Gate.conj_supp, hE i (hmem _ _ _ e)]
    exact GateCalculus.diamLE_mono ((hd i (hmem _ _ _ e)).nbhd ρ) ((hcone _ _ _ e).cone_subset _) (by omega)
  · rw [one_mul, List.countP_map]
    refine DataRepair.countP_ratioList_le fun l₁ i l₂ e hg => ?_
    simp only [Function.comp_apply, decide_eq_true_eq] at hg ⊢
    rw [Gate.conj_supp, hE i (hmem _ _ _ e)] at hg
    intro hd'
    refine hg (disjoint_of_subset_right ((hcone _ _ _ e).cone_subset _) ?_)
    exact (disjoint_nbhd_comm.mpr hd'.symm).symm
  · obtain ⟨l₁, i, l₂, e, rfl⟩ := DataRepair.mem_ratioList.mp hg
    have hi := hmem _ _ _ e
    obtain ⟨x, hx⟩ := DataRepair.exists_ball (hd i hi)
    rw [← hE i hi] at hx
    exact ((hcone _ _ _ e).size_conj_le hK hx).trans
      (mul_le_mul_of_nonneg_right (hsz i hi) (Real.exp_pos _).le)

end Local

/-! ### One branch with the repair layers -/

section Branch
variable {L : ℕ} [NeZero L] {q : ℕ}

theorem count_le_extra {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {Cc X k₁ y ρ p : ℕ} (hX1 : 1 ≤ X) (hp : p ≤ X)
    (hky : k₁ * y ≤ X) (hρ : ρ + k₁ * y ≤ X) (hk2 : k₁ * (2 * (k₁ * y) + 1) ^ 2 ≤ X)
    {NH : ℕ} (hcnt : (C₀ + 2 + NH) * ((2000 * Cc ^ 2 + 3 : ℕ) : ℝ) ^ 2 ≤ X) {f : ℕ → ℕ}
    (hf : ∀ j < p, (f j : ℝ) ≤ C₀ * (1 + ((1000 * Cc ^ 2 * X + 2 * (k₁ * y) : ℕ) : ℝ)) ^ 2)
    {A1 A2 A3 N : ℕ} (hA1 : A1 ≤ (2 * (1000 * Cc ^ 2 * X + (ρ + k₁ * y)) + 1) ^ 2)
    (hA2 : A2 ≤ (2 * (1000 * Cc ^ 2 * X + k₁ * y) + 1) ^ 2) (hA3 : A3 ≤ NH * (2 * (1000 * Cc ^ 2 * X) + 1) ^ 2)
    (hN : N ≤ ∑ j ∈ range p, f j + A1 + k₁ * (A2 * (2 * (k₁ * y) + 1) ^ 2) + A3) : N ≤ X ^ 4 := by
  set K2 : ℕ := 2000 * Cc ^ 2 + 3 with hK2
  have hc1 : 1000 * Cc ^ 2 + 3 ≤ K2 := by rw [hK2]; nlinarith only [Nat.zero_le (Cc ^ 2)]
  have hb1 : 1 + (1000 * Cc ^ 2 * X + 2 * (k₁ * y)) ≤ K2 * X := by
    calc 1 + (1000 * Cc ^ 2 * X + 2 * (k₁ * y)) ≤ X + (1000 * Cc ^ 2 * X + 2 * X) :=
          Nat.add_le_add hX1 (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hky) _)
      _ = (1000 * Cc ^ 2 + 3) * X := by ring
      _ ≤ K2 * X := Nat.mul_le_mul_right _ hc1
  have hb2 : 2 * (1000 * Cc ^ 2 * X + (ρ + k₁ * y)) + 1 ≤ K2 * X := by
    calc 2 * (1000 * Cc ^ 2 * X + (ρ + k₁ * y)) + 1 ≤ 2 * (1000 * Cc ^ 2 * X + X) + X :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add_left hρ _)) hX1
      _ = (2000 * Cc ^ 2 + 3) * X := by ring
  have hb3 : 2 * (1000 * Cc ^ 2 * X + k₁ * y) + 1 ≤ K2 * X := by
    calc 2 * (1000 * Cc ^ 2 * X + k₁ * y) + 1 ≤ 2 * (1000 * Cc ^ 2 * X + X) + X :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add_left hky _)) hX1
      _ = (2000 * Cc ^ 2 + 3) * X := by ring
  have hX1' : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hK0 : (0 : ℝ) ≤ K2 := Nat.cast_nonneg _
  -- the three groups of gates
  have h1 : ((∑ j ∈ range p, f j : ℕ) : ℝ) ≤ X * (C₀ * ((K2 : ℝ) * X) ^ 2) := by
    rw [Nat.cast_sum]
    have h2 : ∀ j ∈ range p, (f j : ℝ) ≤ C₀ * ((K2 : ℝ) * X) ^ 2 := fun j hj => by
      refine (hf j (mem_range.mp hj)).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      have : (((1 + (1000 * Cc ^ 2 * X + 2 * (k₁ * y))) : ℕ) : ℝ) ≤ ((K2 * X : ℕ) : ℝ) :=
        Nat.cast_le.mpr hb1
      push_cast at this ⊢
      exact pow_le_pow_left₀ (by positivity) this 2
    refine (sum_le_card_nsmul _ _ _ h2).trans ?_
    rw [card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)
  have h3 : (A1 : ℝ) ≤ ((K2 : ℝ) * X) ^ 2 := by
    have : A1 ≤ (K2 * X) ^ 2 := hA1.trans (Nat.pow_le_pow_left hb2 2)
    exact_mod_cast this
  have h4 : ((k₁ * (A2 * (2 * (k₁ * y) + 1) ^ 2) : ℕ) : ℝ) ≤ X * ((K2 : ℝ) * X) ^ 2 := by
    have : k₁ * (A2 * (2 * (k₁ * y) + 1) ^ 2) ≤ X * (K2 * X) ^ 2 := by
      calc k₁ * (A2 * (2 * (k₁ * y) + 1) ^ 2) = (k₁ * (2 * (k₁ * y) + 1) ^ 2) * A2 := by ring
        _ ≤ X * (K2 * X) ^ 2 := Nat.mul_le_mul hk2 (hA2.trans (Nat.pow_le_pow_left hb3 2))
    exact_mod_cast this
  have hb4 : 2 * (1000 * Cc ^ 2 * X) + 1 ≤ K2 * X := by
    calc 2 * (1000 * Cc ^ 2 * X) + 1 ≤ 2 * (1000 * Cc ^ 2 * X) + X := Nat.add_le_add_left hX1 _
      _ = (2000 * Cc ^ 2 + 1) * X := by ring
      _ ≤ K2 * X := Nat.mul_le_mul_right _ (by omega)
  have hA3' : (A3 : ℝ) ≤ NH * ((K2 : ℝ) * X) ^ 2 := by
    have : A3 ≤ NH * (K2 * X) ^ 2 := hA3.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb4 2))
    exact_mod_cast this
  have h5 : (N : ℝ) ≤ X * (C₀ * ((K2 : ℝ) * X) ^ 2) + ((K2 : ℝ) * X) ^ 2 + X * ((K2 : ℝ) * X) ^ 2 +
      NH * ((K2 : ℝ) * X) ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).mpr hN
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at this
    linarith
  have h6 : ((K2 : ℝ) * X) ^ 2 ≤ X * ((K2 : ℝ) * X) ^ 2 :=
    le_mul_of_one_le_left (by positivity) hX1'
  have h6' : (NH : ℝ) * ((K2 : ℝ) * X) ^ 2 ≤ X * (NH * ((K2 : ℝ) * X) ^ 2) :=
    le_mul_of_one_le_left (by positivity) hX1'
  have h7 : (C₀ + 2 + NH) * (K2 : ℝ) ^ 2 * (X : ℝ) ^ 3 ≤ (X : ℝ) * (X : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_right hcnt (by positivity)
  have h8 : (N : ℝ) ≤ (X : ℝ) ^ 4 := by nlinarith only [h5, h6, h6', h7]
  exact_mod_cast h8

set_option maxHeartbeats 1000000 in
/-- **Section 17.4 for one branch, with the frame given and the repair layers in front.** `MakingRoom.branch_weakForm`
for the branch `gprod ws * gprod us`, with the layers `Hs` of the repair on the left. The output frame is `us`. Every
weak gate is the conjugate by `us` of a repair gate (length `X`), of a thermal gate (length `lenT j`), of a noise gate
or of a weak gate of the branch (length `⌊X^{1/8}/2⌋`). -/
theorem branch_weakForm_explicit {C₀ c₀ : ℝ} {M : ℕ} (hC₀ : 1 ≤ C₀) (hc₀ : 0 < c₀) (hM : 2 ≤ M)
    {k₁ y ρ s p X NH CH dH : ℕ} {η : ℝ} {ws us Hs : List (List (Gate (Site L) q))}
    (hus : Layered k₁ y us) (husu : ∀ g ∈ us.flatten, g.IsUnitary) (hwsl : ws.length ≤ k₁)
    (hws : ∀ w ∈ ws, (w.Pairwise fun g h => Commute g.op h.op) ∧
      (∀ g ∈ w, g.size ≤ η ∧ DiamLE g.supp (y + 2 * (k₁ * y))) ∧
      ∀ x, (w.filter fun g => x ∈ g.supp).length ≤ (2 * (k₁ * y) + 1) ^ 2)
    {n : Site L → Gate (Site L) q} (hn : ∀ x, (n x).supp ⊆ nbhd {x} ρ)
    (hnc : ∀ x x', x ≠ x' → Commute (n x).op (n x').op)
    (hns : ∀ x, (n x).size ≤ (X : ℝ) ^ (-100 : ℝ))
    {D : ℕ → List (List (Gate (Site L) q))} (hD : ThermalLayers C₀ c₀ M s p D)
    (hs1 : 1 ≤ s) (hpX : M ^ (p - 1) * s ≤ X) (hη : η ≤ (X : ℝ) ^ (-110 : ℝ))
    (hsX : Real.exp (-c₀ * (s * Real.log s)) ≤ (X : ℝ) ^ (-110 : ℝ))
    (hY4 : 4 ≤ (X : ℝ) ^ (1 / 8 : ℝ)) (hY8 : (4 * C₀) ^ 2 ≤ (X : ℝ) ^ (1 / 8 : ℝ))
    (hτ : 4 * C₀ * (((k₁ + 1) * y : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ))
    (hsh : ((3 + 2 * (k₁ * y) : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) / 4)
    (hnz : ((2 * (ρ + k₁ * y) + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) / 2)
    (hbr : ((2 * (y + 2 * (k₁ * y) + 2 * (k₁ * y)) + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) / 2)
    (hcone : ((((k₁ + 1) * y) * (256 * ((⌈C₀⌉₊ * (1 + ⌈C₀⌉₊ * ((k₁ + 1) * y) + 2 * (2 * (k₁ * y))) ^ 2
        + 1) * (⌈C₀⌉₊ * ((k₁ + 1) * y) + 2 * (k₁ * y)))) +
        ((2 * (2 * (ρ + k₁ * y)) + 1) ^ 2 + 1) * (2 * (ρ + k₁ * y)) +
        k₁ * (((2 * (y + 2 * (k₁ * y) + 2 * (k₁ * y)) + 1) ^ 2 * (2 * (k₁ * y) + 1) ^ 2 + 1) *
          (y + 2 * (k₁ * y) + 2 * (k₁ * y))) : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ))
    (hcnt : (C₀ + 2 + NH) * ((2000 * ⌈bigC C₀ + (NH + 1) * CH⌉₊ ^ 2 + 3 : ℕ) : ℝ) ^ 2 ≤ X)
    (hcnt2 : k₁ * (2 * (k₁ * y) + 1) ^ 2 ≤ X)
    (hHl : Hs.length ≤ NH)
    (hHsep : ∀ m ∈ Hs, m.Pairwise fun g h => Disjoint (nbhd g.supp (k₁ * y)) (nbhd h.supp (k₁ * y)))
    (hHd : ∀ g ∈ Hs.flatten, DiamLE g.supp dH) (hdH : dH + 2 * (k₁ * y) ≤ CH * X)
    (hHs : ∀ g ∈ Hs.flatten, g.size ≤ Real.exp (-smallc C₀ c₀ * X * Real.log X)) :
    ∃ l : List (WGate L q),
      gprod Hs.flatten * (thermalProd p D * (gprod ((univ : Finset (Site L)).toList.map n) *
        (gprod ws.flatten * gprod us.flatten))) = gprod us.flatten * wprod l ∧
      PreWeakForm (bigC C₀ + (NH + 1) * CH) (smallc C₀ c₀) X l ∧
      ∀ e ∈ l, (∃ g ∈ Hs.flatten, e.gate = Gate.conj us.flatten g ∧ e.len = X) ∨
        (∃ j < p, ∃ g ∈ (D j).flatten, e.gate = Gate.conj us.flatten g ∧ e.len =
          if (X : ℝ) ^ (1 / 8 : ℝ) < 4 * C₀ * ((M ^ j * s : ℕ) : ℝ) then
            max (M ^ j * s) ⌈(X : ℝ) ^ (1 / 8 : ℝ)⌉₊ else ⌊(X : ℝ) ^ (1 / 8 : ℝ) / 2⌋₊) ∨
        (∃ x, e.gate = Gate.conj us.flatten (n x) ∧ e.len = ⌊(X : ℝ) ^ (1 / 8 : ℝ) / 2⌋₊) ∨
        (∃ g ∈ ws.flatten, e.gate = Gate.conj us.flatten g ∧ e.len = ⌊(X : ℝ) ^ (1 / 8 : ℝ) / 2⌋₊) := by
  have hX1 : 1 ≤ X := le_trans (Nat.one_le_iff_ne_zero.mpr
    (mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))) hpX
  have hX1' : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hX110 : (X : ℝ) ^ (-110 : ℝ) ≤ (X : ℝ) ^ (-100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX1' (by norm_num)
  obtain ⟨hC1, hC2⟩ := one_le_bigC_aux hC₀
  -- the lengths, diameters and overlaps at the thermal stages
  obtain ⟨lenT, hlenT⟩ : ∃ f : ℕ → ℕ, ∀ j, f j =
      if (X : ℝ) ^ (1 / 8 : ℝ) < 4 * C₀ * ((M ^ j * s : ℕ) : ℝ) then
        max (M ^ j * s) ⌈(X : ℝ) ^ (1 / 8 : ℝ)⌉₊ else ⌊(X : ℝ) ^ (1 / 8 : ℝ) / 2⌋₊ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨dT, hdT⟩ : ∃ f : ℕ → ℕ, ∀ j, f j = ⌈C₀ * ((M ^ j * s : ℕ) : ℝ)⌉₊ := ⟨_, fun _ => rfl⟩
  obtain ⟨degT, hdegT⟩ : ∃ f : ℕ → ℕ, ∀ j, f j =
      ⌊C₀ * (1 + ((dT j + 2 * (2 * (k₁ * y)) : ℕ) : ℝ) / ((M ^ j * s : ℕ) : ℝ)) ^ 2⌋₊ :=
    ⟨_, fun _ => rfl⟩
  have hDdiam : ∀ j < p, ∀ g ∈ (D j).flatten, DiamLE g.supp (dT j) := fun j hj g hg => by
    rw [hdT]; exact (hD.layered j hj).diamLE hg
  have hDdeg : ∀ j < p, ∀ g ∈ (D j).flatten,
      (D j).flatten.countP (fun g' => ¬ Disjoint g'.supp (nbhd g.supp (2 * (k₁ * y)))) ≤ degT j :=
    fun j hj g hg => by
      rw [hdegT, List.countP_eq_length_filter]
      exact Nat.le_floor (hD.count j hj _ _ ((hDdiam j hj g hg).nbhd _))
  obtain ⟨lss, hprod, horigE, hcnt', hcone'⟩ :=
    frame_explicit (ℓs := ⌊(X : ℝ) ^ (1 / 8 : ℝ) / 2⌋₊) (lenT := lenT) hus husu hwsl hws hn hnc
      (fun j hj m hm => ((hD.layered j hj).2 m hm).1) hDdiam hDdeg
  set U := us.flatten with hU
  have hUc : ∀ Z, cone U Z ⊆ nbhd Z (k₁ * y) := hus.cone_subset_nbhd
  have horig : ∀ e ∈ lss.flatten, e.center = centerOf e.gate.supp ∧
      ((∃ j < p, ∃ g ∈ (D j).flatten, IsFramed (k₁ * y) e.gate g ∧ e.gate.size = g.size ∧
          e.gate.supp ⊆ nbhd g.supp (k₁ * y) ∧ e.len = lenT j) ∨
        (∃ x, e.gate.size = (n x).size ∧ e.gate.supp ⊆ nbhd {x} (ρ + k₁ * y) ∧
          e.len = ⌊(X : ℝ) ^ (1 / 8 : ℝ) / 2⌋₊) ∨
        (e.gate.size ≤ η ∧ DiamLE e.gate.supp (y + 2 * (k₁ * y) + 2 * (k₁ * y)) ∧
          e.len = ⌊(X : ℝ) ^ (1 / 8 : ℝ) / 2⌋₊)) := fun e he => by
    obtain ⟨hcen, h⟩ := horigE e he
    refine ⟨hcen, ?_⟩
    rcases h with ⟨j, hj, g, hg, he', hlen⟩ | ⟨x, he', hlen⟩ | ⟨g, hg, he', hlen⟩
    · refine Or.inl ⟨j, hj, g, hg, ⟨U, husu, hUc, by rw [he']; rfl, by rw [he']; rfl⟩, ?_, ?_, hlen⟩
      · rw [he']; exact Gate.size_conj_of_isUnitary husu g
      · rw [he']; exact hUc g.supp
    · refine Or.inr (Or.inl ⟨x, ?_, ?_, hlen⟩)
      · rw [he']; exact Gate.size_conj_of_isUnitary husu _
      · rw [he']
        refine (hUc _).trans ?_
        rw [← nbhd_nbhd]
        exact nbhd_mono (hn x) le_rfl
    · obtain ⟨w, hw, hgw⟩ := List.mem_flatten.mp hg
      have hw2 := ((hws w hw).2.1 g hgw)
      refine Or.inr (Or.inr ⟨?_, ?_, hlen⟩)
      · rw [he', Gate.size_conj_of_isUnitary husu g]; exact hw2.1
      · rw [he']; exact GateCalculus.diamLE_mono (hw2.2.nbhd _) (hUc g.supp) le_rfl
  have hr : ∀ j < p, 1 ≤ M ^ j * s ∧ M ^ j * s ≤ X := fun j hj => by
    refine ⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by omega)) (by omega)),
      le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))) hpX⟩
  have hsizeT : ∀ j < p, ∀ g ∈ (D j).flatten, g.size ≤ (X : ℝ) ^ (-100 : ℝ) := fun j hj g hg => by
    refine ((hD.size j hj g hg).trans ?_).trans (hsX.trans hX110)
    refine Real.exp_le_exp.mpr ?_
    have h0 : s ≤ M ^ j * s := Nat.le_mul_of_pos_left s (pow_pos (by omega) j)
    have h1 : (s : ℝ) * Real.log s ≤ ((M ^ j * s : ℕ) : ℝ) * Real.log ((M ^ j * s : ℕ) : ℝ) :=
      rlogr_mono (by exact_mod_cast hs1) (by exact_mod_cast h0)
    nlinarith only [h1, hc₀]
  -- the bounds for each gate
  have key : ∀ e ∈ lss.flatten, GateOK (bigC C₀) (smallc C₀ c₀) X M s p k₁ y D e := by
    intro e he
    obtain ⟨hcen, horig'⟩ := horig e he
    rcases horig' with ⟨j, hj, g, hg, hfr, hsz, hsupp, hlen⟩ | ⟨x, hsz, hsupp, hlen⟩ |
      ⟨hsz, hdiam, hlen⟩
    · rw [hlenT] at hlen
      exact gateOK_thermal hC₀ hc₀ hX1 hY4 hY8 hτ hsh hj hg hfr hsz hsupp hcen hlen (hr j hj).1
        (hr j hj).2 (by rw [← hdT]; exact hDdiam j hj g hg) (hD.size j hj g hg) (hsizeT j hj g hg)
    · refine gateOK_short (by linarith) hX1 hY4 hlen hcen
        (GateCalculus.diamLE_mono (diamLE_nbhd_singleton x _) hsupp le_rfl) ?_ ?_
        (by rw [hsz]; exact hns x)
      · push_cast at hnz ⊢; linarith only [hnz]
      · have h2 : (#e.gate.supp : ℝ) ≤ ((2 * (ρ + k₁ * y) + 1) ^ 2 : ℕ) := by
          exact_mod_cast (card_le_card hsupp).trans (card_nbhd_singleton_le x _)
        push_cast at h2 hnz
        have h4 : 0 ≤ 2 * ((ρ : ℝ) + k₁ * y) + 1 := by positivity
        have h5 : (0 : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) := by positivity
        nlinarith only [h2, h4, hnz, h5]
    · refine gateOK_short (by linarith) hX1 hY4 hlen hcen hdiam ?_ ?_ (hsz.trans (hη.trans hX110))
      · push_cast at hbr ⊢
        have h4 : 0 ≤ (y : ℝ) + 2 * (k₁ * y) + 2 * (k₁ * y) := by positivity
        linarith only [hbr, h4]
      · have h2 : (#e.gate.supp : ℝ) ≤ ((2 * (y + 2 * (k₁ * y) + 2 * (k₁ * y)) + 1) ^ 2 : ℕ) := by
          exact_mod_cast card_le_of_diamLE hdiam
        push_cast at h2 hbr
        have h4 : 0 ≤ 2 * ((y : ℝ) + 2 * (k₁ * y) + 2 * (k₁ * y)) + 1 := by positivity
        have h5 : (0 : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) := by positivity
        nlinarith only [h2, h4, hbr, h5]
  have hY0 : (0 : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) := by positivity
  obtain ⟨-, -, hYX, -, -⟩ := rpow_eighth_facts hX1
  set C' := bigC C₀ + (NH + 1) * CH with hC'
  have hCH0 : (0 : ℝ) ≤ ((NH + 1) * CH : ℕ) := Nat.cast_nonneg _
  have hCC' : bigC C₀ ≤ C' := by
    rw [hC']; have : (0 : ℝ) ≤ ((NH : ℝ) + 1) * CH := by positivity
    linarith
  have hC'1 : (1 : ℝ) ≤ C' := by linarith
  -- the repair gates
  set Hlayers : List (List (WGate L q)) := Hs.map (List.map fun g => mkW X (Gate.conj U g)) with hHlayers
  have hHmem : ∀ e ∈ Hlayers.flatten, ∃ g ∈ Hs.flatten, e = mkW X (Gate.conj U g) := fun e he => by
    obtain ⟨m, hm, hem⟩ := List.mem_flatten.mp he
    obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hem
    exact ⟨g, List.mem_flatten.mpr ⟨m₀, hm₀, hg⟩, rfl⟩
  have hHdiam : ∀ g ∈ Hs.flatten, DiamLE (Gate.conj U g).supp (CH * X) := fun g hg =>
    GateCalculus.diamLE_mono ((hHd g hg).nbhd _) (hUc g.supp) (by omega)
  have hHlay : ∀ m ∈ Hs, (m.map (Gate.conj U)).Pairwise fun g h => Disjoint g.supp h.supp := fun m hm =>
    List.pairwise_map.mpr ((hHsep m hm).imp fun hd =>
      disjoint_of_subset_left (hUc _) (disjoint_of_subset_right (hUc _) hd))
  have hHgate : Hlayers.flatten.map WGate.gate = Hs.flatten.map (Gate.conj U) := by
    rw [hHlayers, ← List.map_flatten, List.map_map]
    rfl
  have hXY : (X : ℝ) ^ (1 / 8 : ℝ) ≤ X := hYX
  refine ⟨Hlayers.flatten ++ lss.flatten, ?_, ⟨fun e he => ?_, fun e he => ?_, fun e he x hx => ?_,
    fun e he h => ?_, fun e he h => ?_, ?_, ?_, ?_⟩, fun e he => ?_⟩
  · -- the product
    rw [hprod]
    simp only [wprod, List.map_append, gprod_append]
    rw [hHgate, gprod_map_conj]
    simp only [← Matrix.mul_assoc, gprod_mul_ginv, Matrix.one_mul]
  · -- positive lengths
    rcases List.mem_append.mp he with he | he
    · obtain ⟨g, -, rfl⟩ := hHmem e he; exact hX1
    · exact (key e he).1
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨g, -, rfl⟩ := hHmem e he
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) hC'1
    · exact (key e he).2.1.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hC'1)
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨g, hg, rfl⟩ := hHmem e he
      have h1 : (Site.dist (centerOf (Gate.conj U g).supp) x : ℝ) ≤ (CH * X : ℕ) := by
        exact_mod_cast dist_centerOf_le (hHdiam g hg) hx
      change (Site.dist (centerOf (Gate.conj U g).supp) x : ℝ) ≤ C' * X
      push_cast at h1
      have h2 : (CH : ℝ) ≤ C' := by
        rw [hC']
        have : (CH : ℝ) ≤ ((NH : ℝ) + 1) * CH := le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
        push_cast at hCH0 ⊢
        linarith [hCC', one_le_bigC_aux hC₀]
      nlinarith
    · have h1 := (key e he).2.2.1 x hx
      have h2 : (0 : ℝ) ≤ e.len := Nat.cast_nonneg _
      nlinarith
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨g, -, rfl⟩ := hHmem e he
      exact absurd h (not_lt.mpr hXY)
    · exact (key e he).2.2.2.1 h
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨g, hg, rfl⟩ := hHmem e he
      change (Gate.conj U g).size ≤ _
      rw [Gate.size_conj_of_isUnitary husu g]
      exact hHs g hg
    · exact (key e he).2.2.2.2.1 h
  rotate_right
  · -- the origin of the gates
    rcases List.mem_append.mp he with he | he
    · obtain ⟨g, hg, rfl⟩ := hHmem e he
      exact Or.inl ⟨g, hg, rfl, rfl⟩
    · obtain ⟨-, h⟩ := horigE e he
      rcases h with ⟨j, hj, g, hg, he', hlen⟩ | ⟨x, he', hlen⟩ | ⟨g, hg, he', hlen⟩
      · exact Or.inr (Or.inl ⟨j, hj, g, hg, he', by rw [hlen, hlenT]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨x, he', hlen⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨g, hg, he', hlen⟩))
  rotate_right
  · -- counting
    intro A hA
    have hky : k₁ * y ≤ X := by
      have : ((k₁ * y : ℕ) : ℝ) ≤ X := by push_cast at hsh ⊢; linarith only [hsh, hYX]
      exact_mod_cast this
    have hρ : ρ + k₁ * y ≤ X := by
      have : ((ρ + k₁ * y : ℕ) : ℝ) ≤ X := by
        push_cast at hnz ⊢
        have : (0 : ℝ) ≤ ρ + k₁ * y := by positivity
        linarith only [hnz, hYX, this]
      exact_mod_cast this
    have hHcount : (Hlayers.flatten.filter fun e : WGate L q => decide (¬ Disjoint e.gate.supp A)).length ≤
        NH * (2 * (1000 * ⌈C'⌉₊ ^ 2 * X) + 1) ^ 2 := by
      have h1 : (Hlayers.flatten.filter fun e : WGate L q => decide (¬ Disjoint e.gate.supp A)).length =
          ((Hs.map (List.map (Gate.conj U))).flatten.filter fun g => decide (¬ Disjoint g.supp A)).length := by
        rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
        have e2 : (Hs.map (List.map (Gate.conj U))).flatten = Hlayers.flatten.map WGate.gate := by
          rw [hHgate, List.map_flatten]
        rw [e2, List.countP_map]
        rfl
      rw [h1]
      refine (LengthSteps.length_filter_meet_le (fun m hm => ?_) A).trans (Nat.mul_le_mul ?_ ?_)
      · obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
        exact hHlay m₀ hm₀
      · rw [List.length_map]; exact hHl
      · exact card_le_of_diamLE hA
    rw [List.filter_append, List.length_append]
    refine count_le_extra (f := fun j => (D j).flatten.countP (fun g => ¬ Disjoint g.supp (nbhd A (k₁ * y))))
      hC₀ hX1 (le_of_pow_mul_le hM hs1 hpX) hky hρ hcnt2 hcnt (fun j hj => ?_)
      (card_nbhd_le_of_diamLE hA _) (card_nbhd_le_of_diamLE hA _) hHcount ?_
    · have h1 := hD.count j hj (nbhd A (k₁ * y)) _ (hA.nbhd (k₁ * y))
      show (((D j).flatten.countP fun g => decide (¬ Disjoint g.supp (nbhd A (k₁ * y))) : ℕ) : ℝ) ≤ _
      rw [List.countP_eq_length_filter]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      have hr1 : (1 : ℝ) ≤ ((M ^ j * s : ℕ) : ℝ) := by exact_mod_cast (hr j hj).1
      have h2 : ((1000 * ⌈C'⌉₊ ^ 2 * X + 2 * (k₁ * y) : ℕ) : ℝ) / ((M ^ j * s : ℕ) : ℝ) ≤
          ((1000 * ⌈C'⌉₊ ^ 2 * X + 2 * (k₁ * y) : ℕ) : ℝ) := div_le_self (Nat.cast_nonneg _) hr1
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    · have := hcnt' A
      dsimp only
      omega
  all_goals
    -- the cones of sublists
    intro w hw l' hl' hlw Z
    have hsub : l'.Sublist ((Hlayers ++ lss).map (List.filter fun e => decide (e.len ≤ w))).flatten := by
      rw [← List.filter_flatten, List.flatten_append]
      have h1 := hl'.filter (fun e => decide (e.len ≤ w))
      rwa [List.filter_eq_self.mpr (fun e he => by simpa using hlw e he)] at h1
    have hR : ((∑ j ∈ range p, (D j).length * ((degT j + 1) *
            if lenT j ≤ w then dT j + 2 * (k₁ * y) else 0) +
          ((2 * (2 * (ρ + k₁ * y)) + 1) ^ 2 + 1) * (2 * (ρ + k₁ * y)) +
          k₁ * (((2 * (y + 2 * (k₁ * y) + 2 * (k₁ * y)) + 1) ^ 2 * (2 * (k₁ * y) + 1) ^ 2 + 1) *
            (y + 2 * (k₁ * y) + 2 * (k₁ * y))) : ℕ) : ℝ) ≤
        bigC C₀ * max ((X : ℝ) ^ (1 / 8 : ℝ)) w := by
      have hth := thermal_cone_sum_le (len := fun j => (D j).length) (w := w) hC₀ hM hs1 hY0
        (fun j hj => (hD.layered j hj).1) hlenT hdT hdegT
      have hc := hcone
      rw [Nat.cast_add, Nat.cast_add] at hc ⊢
      have hm : (X : ℝ) ^ (1 / 8 : ℝ) ≤ max ((X : ℝ) ^ (1 / 8 : ℝ)) w := le_max_left _ _
      have hm0 : 0 ≤ max ((X : ℝ) ^ (1 / 8 : ℝ)) w := hY0.trans hm
      rw [bigC]
      nlinarith only [hth, hc, hm, hm0, hC₀]
    have hHT : TotalDiamLE wsupp (Hlayers.map (List.filter fun e => decide (e.len ≤ w)))
        (NH * if X ≤ w then CH * X else 0) := by
      refine TotalDiamLE.of_le (by rw [List.length_map, hHlayers, List.length_map]; exact hHl) fun m hm => ?_
      obtain ⟨m₁, hm₁, rfl⟩ := List.mem_map.mp hm
      obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm₁
      refine ⟨?_, fun e he => ?_⟩
      · have hp : m₀.Pairwise (fun a b => Disjoint (Gate.conj U a).supp (Gate.conj U b).supp) :=
          (List.pairwise_map (f := Gate.conj U) (R := fun g h => Disjoint g.supp h.supp)).mp (hHlay m₀ hm₀)
        have hp' : (m₀.map fun g => mkW X (Gate.conj U g)).Pairwise fun i j => Disjoint (wsupp i) (wsupp j) :=
          List.pairwise_map.mpr hp
        exact hp'.sublist List.filter_sublist
      · obtain ⟨he1, he2⟩ := List.mem_filter.mp he
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he1
        have hXw : X ≤ w := by simpa [mkW] using he2
        rw [if_pos hXw]
        exact hHdiam g (List.mem_flatten.mpr ⟨m₀, hm₀, hg⟩)
    have hall := hHT.append (hcone' w)
    rw [← List.map_append] at hall
    have hR' : (((NH * if X ≤ w then CH * X else 0) +
        (∑ j ∈ range p, (D j).length * ((degT j + 1) *
            if lenT j ≤ w then dT j + 2 * (k₁ * y) else 0) +
          ((2 * (2 * (ρ + k₁ * y)) + 1) ^ 2 + 1) * (2 * (ρ + k₁ * y)) +
          k₁ * (((2 * (y + 2 * (k₁ * y) + 2 * (k₁ * y)) + 1) ^ 2 * (2 * (k₁ * y) + 1) ^ 2 + 1) *
            (y + 2 * (k₁ * y) + 2 * (k₁ * y)))) : ℕ) : ℝ) ≤ C' * max ((X : ℝ) ^ (1 / 8 : ℝ)) w := by
      rw [Nat.cast_add]
      have h1 : ((NH * if X ≤ w then CH * X else 0 : ℕ) : ℝ) ≤ (NH * CH : ℕ) * max ((X : ℝ) ^ (1 / 8 : ℝ)) w := by
        split_ifs with hXw
        · have : (X : ℝ) ≤ w := by exact_mod_cast hXw
          push_cast
          have : (X : ℝ) ≤ max ((X : ℝ) ^ (1 / 8 : ℝ)) w := this.trans (le_max_right _ _)
          have h0 : (0 : ℝ) ≤ (NH : ℝ) * CH := by positivity
          nlinarith
        · simp only [mul_zero, Nat.cast_zero]
          have : (0 : ℝ) ≤ max ((X : ℝ) ^ (1 / 8 : ℝ)) w := hY0.trans (le_max_left _ _)
          positivity
      have h2 : ((NH * CH : ℕ) : ℝ) + bigC C₀ ≤ C' := by
        rw [hC']; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) CH]
      have hm0 : (0 : ℝ) ≤ max ((X : ℝ) ^ (1 / 8 : ℝ)) w := hY0.trans (le_max_left _ _)
      nlinarith
    first
    | refine (hall.cone_map_subset_of_sublist (G := WGate.gate) (fun _ _ => Subset.rfl)
        hsub Z).trans fun x hx => ?_
      obtain ⟨z, hz, hd⟩ := mem_nbhd.mp hx
      exact Transport.mem_near.mpr ⟨z, hz, (Nat.cast_le.mpr hd).trans hR'⟩
    | refine (hall.cone_map_reverse_subset_of_sublist (G := WGate.gate)
        (fun _ _ => Subset.rfl) hsub Z).trans fun x hx => ?_
      obtain ⟨z, hz, hd⟩ := mem_nbhd.mp hx
      exact Transport.mem_near.mpr ⟨z, hz, (Nat.cast_le.mpr hd).trans hR'⟩

end Branch

end ExactRoom

end GibbsDepth
