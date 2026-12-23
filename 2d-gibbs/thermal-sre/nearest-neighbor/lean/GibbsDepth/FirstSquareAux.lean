import GibbsDepth.LineLocality
import GibbsDepth.OrderOnSpins
import GibbsDepth.RegularAmplitude

/-!
# Tools for the trial with one first square (Section 15.2)

The results are in `FirstSquare.lean`. This file contains the part that does not use the geometry of a ring.

* **The exact cut**, `exists_exact_cut`. The terms that cross the boundary of a region are removed from a
  Hamiltonian. Up to a unitary on the left and a tiny relative error, this multiplies the Gibbs root by one
  gate on the right, `restoreGate`. The Hamiltonian may contain an operator `X` of arbitrary norm far from
  the boundary, and the gate does not depend on `X`. The flow at a crossing term uses the ordinary terms in a
  ball of radius `l`. The error `e^{-c l log l}` beats the cost of all gates together, because `l` is a fixed
  fraction of the size of the region. So no lists of gates with local costs are needed.
* **Traces.** `abs_trace_cut_le` is the partition function after the cut, Eq. (372). `trace_cut` writes it as
  the expectation of the outside weight `cutWeight`, Eq. (371). `cutWeight_order` bounds the weights.
* **The pressure of a weight**, `exists_weight_term`: Proposition 9 for a positive operator near the boundary,
  written as the Gram matrix of a gate by `exists_root_gate`. Its expectation in `e^{-K}` is the partition
  function of `K + B`, where `B` is local and does not depend on the far terms of `K`, Eq. (375).
* **Quiet evolutions**, `norm_conj_evo_le` and `quietCut_ordinary`: the hypotheses of Proposition 9 for an
  ordinary Hamiltonian and a gate of large total cost at distance more than `l`.
* **The failure**, `exists_failure_gate`: the weight `Q₀ - S / 2` of Eq. (374). `trial_balance` adds up the
  weights.
* **The parameters**, `exists_numbers`: for `log r ≥ C₀ (1 + b)` and `l ≥ r / 10⁶` the time `T = r^{1/3}`
  satisfies all conditions, and all errors are at most `e^{-r^{1/4}} / 8`.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace GibbsDepth
namespace FirstSquare
open RegularAmplitude Schedule Insertion LinkedOperations OrderOnSpins OrderFromPressure
open Reg (IsDensity)

/-! ### The exact cut with a far operator -/

section Cut
variable {L q ρ₀ : ℕ} [NeZero L] {b : ℝ}

/-- The data of the flow that restores the terms in `C`. The atoms are the ordinary terms `Z ∈ F` and one
operator `X` on a set `Y` of far sites, which has the label `none`. The generator at `Z` uses the terms in the
ball of radius `l` around `Z`. -/
def farPatch (H : Interaction L q ρ₀ b) (F C : Finset (Finset (Site L))) (Y : Finset (Site L))
    {X : Op (Site L) q} (hX : X.IsHermitian) (sX : SupportedOn Y X) (l : ℕ) :
    Patchwork (Site L) q (Option (Finset (Site L))) where
  S o := o.elim Y id
  root := insert none ((F \ C).map Function.Embedding.some)
  order := C.toList.map some
  nodup := (C.nodup_toList).map (Option.some_injective _)
  notMem_root a ha h := by
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp ha
    rcases mem_insert.mp h with h | h
    · exact Option.some_ne_none Z h
    · obtain ⟨Z', hZ', e⟩ := mem_map.mp h
      rw [Function.Embedding.some_apply, Option.some_inj] at e
      exact (mem_sdiff.mp hZ').2 (e ▸ mem_toList.mp hZ)
  k :=
    { toFun := fun o => o.elim X H.term
      herm := fun o => by cases o with
        | none => exact hX
        | some Z => exact H.hermitian Z
      supp := fun o => by cases o with
        | none => exact sX
        | some Z => exact H.support Z }
  Ω o := o.elim univ fun Z => thicken Z l
  subset a ha := by
    obtain ⟨Z, -, rfl⟩ := List.mem_map.mp ha
    exact subset_thicken Z l

variable {H : Interaction L q ρ₀ b} {F C : Finset (Finset (Site L))} {Y : Finset (Site L)}
  {X : Op (Site L) q} {hX : X.IsHermitian} {sX : SupportedOn Y X} {l : ℕ}

/-- The ordinary terms that are present when `Z` is restored. -/
def earlier (F C : Finset (Finset (Site L))) (Z : Finset (Site L)) : Finset (Finset (Site L)) :=
  F \ C ∪ (C.toList.takeWhile fun Z' => decide (Z' ≠ Z)).toFinset

omit [NeZero L] in
theorem earlier_subset (hC : C ⊆ F) (Z : Finset (Site L)) : earlier F C Z ⊆ F :=
  union_subset sdiff_subset fun _ h =>
    hC (mem_toList.mp ((List.takeWhile_sublist _).subset (List.mem_toFinset.mp h)))

omit [NeZero L] in
theorem notMem_earlier {Z : Finset (Site L)} (hZ : Z ∈ C) : Z ∉ earlier F C Z := fun h => by
  rcases mem_union.mp h with h | h
  · exact (mem_sdiff.mp h).2 hZ
  · have h₁ := List.all_takeWhile (p := fun Z' => decide (Z' ≠ Z)) (l := C.toList)
    simpa using List.all_eq_true.mp h₁ Z (List.mem_toFinset.mp h)

theorem before_farPatch (Z : Finset (Site L)) : (farPatch H F C Y hX sX l).before (some Z) =
    insert none ((earlier F C Z).map Function.Embedding.some) := by
  have e : ((C.toList.map some).takeWhile fun c => decide (c ≠ some Z)).toFinset =
      ((C.toList.takeWhile fun Z' => decide (Z' ≠ Z)).toFinset).map Function.Embedding.some := by
    rw [List.takeWhile_map]
    ext o
    simp [Function.comp_def]
  rw [Schedule.before]
  change insert none ((F \ C).map Function.Embedding.some) ∪
    ((C.toList.map some).takeWhile fun c => decide (c ≠ some Z)).toFinset = _
  rw [e, earlier, map_union, insert_union]

theorem Hex_farPatch (Z : Finset (Site L)) : (farPatch H F C Y hX sX l).Hex (some Z) =
    ∑ Z' ∈ earlier F C Z, H.term Z' + X := by
  rw [Patchwork.Hex, before_farPatch, sum_insert (by simp), sum_map, add_comm]
  rfl

theorem Hres_farPatch {Z : Finset (Site L)} (hY : ¬ Y ⊆ thicken Z l) :
    (farPatch H F C Y hX sX l).Hres (some Z) = ∑ Z' ∈ earlier F C Z with Z' ⊆ thicken Z l, H.term Z' := by
  rw [Patchwork.Hres, before_farPatch, filter_insert, if_neg (by exact hY), filter_map, sum_map]
  rfl

theorem K_farPatch (hC : C ⊆ F) : (farPatch H F C Y hX sX l).K = ∑ Z ∈ F, H.term Z + X := by
  have e : (farPatch H F C Y hX sX l).atoms = insert none (F.map Function.Embedding.some) := by
    rw [Schedule.atoms, Schedule.anchors]
    change insert none ((F \ C).map Function.Embedding.some) ∪ (C.toList.map some).toFinset = _
    have e₁ : (C.toList.map some).toFinset = C.map Function.Embedding.some := by ext o; simp
    rw [e₁, insert_union, ← map_union, sdiff_union_of_subset hC]
  rw [Patchwork.K, Ops.K, e, sum_insert (by simp), sum_map, add_comm]
  rfl

theorem K₀_farPatch : (farPatch H F C Y hX sX l).K₀ = ∑ Z ∈ F \ C, H.term Z + X := by
  rw [Patchwork.K₀, Ops.K₀]
  change ∑ a ∈ insert none ((F \ C).map Function.Embedding.some), (farPatch H F C Y hX sX l).k a = _
  rw [sum_insert (by simp), sum_map, add_comm]
  rfl

theorem sum_anchors_farPatch : ∑ a ∈ (farPatch H F C Y hX sX l).anchors, ‖(farPatch H F C Y hX sX l).k a‖ =
    ∑ Z ∈ C, ‖H.term Z‖ := by
  rw [← Schedule.sum_order]
  change ((C.toList.map some).map fun a => ‖(farPatch H F C Y hX sX l).k a‖).sum = _
  rw [List.map_map, ← sum_map_toList]
  rfl

/-- Without a far operator the restricted Hamiltonians are the same. -/
theorem Hres_farPatch_zero (Z : Finset (Site L)) :
    (farPatch H F C univ isHermitian_zero (supportedOn_zero univ) l).Hres (some Z) =
      ∑ Z' ∈ earlier F C Z with Z' ⊆ thicken Z l, H.term Z' := by
  by_cases h : (univ : Finset (Site L)) ⊆ thicken Z l
  · rw [Patchwork.Hres, before_farPatch, filter_insert, if_pos (by exact h), sum_insert (by simp), filter_map,
      sum_map]
    exact zero_add _
  · exact Hres_farPatch h

variable (H F C l)

/-- **The gate at the cut**: the ordered product of the flows that restore the terms in `C`, where every flow
uses only the ordinary terms in a ball of radius `l`. -/
def restoreGate : Gate (Site L) q :=
  Gate.group (C.biUnion fun Z => thicken Z l)
    ((farPatch H F C univ isHermitian_zero (supportedOn_zero univ) l).order.map
      ((farPatch H F C univ isHermitian_zero (supportedOn_zero univ) l).gate rapid_F)) fun g hg => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    refine (Patchwork.gate_supp_subset _ rapid_F ha).trans ?_
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp ha
    exact subset_biUnion_of_mem (fun Z => thicken Z l) (mem_toList.mp hZ)

theorem restoreGate_supp : (restoreGate H F C l).supp = C.biUnion fun Z => thicken Z l := rfl

variable {H F C l}

/-- The gate is the right factor of the flow for every far operator. -/
theorem Vamp_farPatch (hY : ∀ Z ∈ C, ¬ Y ⊆ thicken Z l) :
    (farPatch H F C Y hX sX l).Vamp = (restoreGate H F C l).op := by
  have e : (restoreGate H F C l).op =
      (farPatch H F C univ isHermitian_zero (supportedOn_zero univ) l).Vamp := (Patchwork.Vamp_eq _).symm
  rw [e, Patchwork.Vamp, Patchwork.Vamp, Patchwork.steps, Patchwork.steps]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp ha
  rw [Hres_farPatch (hY Z (mem_toList.mp hZ)), Hres_farPatch_zero]
  rfl

/-- The logarithmic cost of the gate. -/
theorem restoreGate_costLE {Λ : ℝ} (hΛ : flowConst * ∑ Z ∈ C, ‖H.term Z‖ ≤ Λ) :
    (restoreGate H F C l).CostLE Λ := by
  have h₁ := (farPatch H F C univ isHermitian_zero (supportedOn_zero univ) l).norm_Vamp_le
  have h₂ := (farPatch H F C univ isHermitian_zero (supportedOn_zero univ) l).norm_Vinv_le
  rw [sum_anchors_farPatch] at h₁ h₂
  have e₁ : (restoreGate H F C l).op =
      (farPatch H F C univ isHermitian_zero (supportedOn_zero univ) l).Vamp := (Patchwork.Vamp_eq _).symm
  have e₂ : (restoreGate H F C l).inv =
      (farPatch H F C univ isHermitian_zero (supportedOn_zero univ) l).Vinv := (Patchwork.Vinv_eq _).symm
  rw [Gate.CostLE, e₁, e₂]
  exact ⟨h₁.trans (Real.exp_le_exp.mpr hΛ), h₂.trans (Real.exp_le_exp.mpr hΛ)⟩

/-- **The evolution of a restored term.** The terms outside of the ball of radius `l`, and the far operator of
arbitrary norm, change the evolution only by a factorially small amount. -/
theorem norm_evoDiff_farPatch_le (hC : C ⊆ F) {W : Finset (Site L)} {T : ℝ}
    (hs : LineScale (lineConst ρ₀) b T 0 l #W) (hW : ∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ W) (hYne : Y.Nonempty)
    {Z : Finset (Site L)} (hY : ∀ x ∈ Z, ∀ y ∈ Y, 3 * l < Site.dist x y) (w : ℝ) {t : ℝ} (ht : |t| ≤ T) :
    ‖(farPatch H F C Y hX sX l).evoDiff (some Z) w t‖ ≤
      ‖H.term Z‖ * Real.exp (-(lineRate ρ₀ * l * Real.log l)) := by
  have hYZ : ¬ Y ⊆ thicken Z l := fun h => by
    obtain ⟨y, hy⟩ := hYne
    obtain ⟨z, hz, h₁⟩ := mem_thicken.mp (h hy)
    have h₂ := hY z hz y hy
    rw [Site.dist_comm] at h₂
    omega
  let P : CoreHam L q ρ₀ b Unit :=
    { H := H, F := earlier F C Z, core := fun _ => Y, big := fun _ => X
      herm := fun _ => hX, supp := fun _ => sX }
  have hcore : P.cores = Y := by rw [CoreHam.cores, univ_unique, singleton_biUnion]
  have hcut : P.IsCut (lineConst ρ₀) T Z l (thicken Z l) :=
    P.isCut_thicken _ T hs.range_le fun x hx y hy => hY x hx y (hcore ▸ hy)
  have hh := P.norm_evo_total_sub_le (A := (w : ℂ) • H.term Z) (Y := H.term Z)
    (fun Z' hZ' h => hW Z' (earlier_subset hC Z hZ') h) hs hcut
    (by rw [IsHermitian, conjTranspose_smul, (H.hermitian Z).eq, Complex.star_def, Complex.conj_ofReal])
    ((H.support Z).smul _) (H.support Z) ht
  have e₁ : P.total = (farPatch H F C Y hX sX l).Hex (some Z) := by
    rw [Hex_farPatch, CoreHam.total, univ_unique, sum_singleton]
  have e₂ : P.ham (thicken Z l) = (farPatch H F C Y hX sX l).Hres (some Z) := by
    rw [Hres_farPatch hYZ, P.ham_eq_ordinary fun _ => hYZ]
  rw [e₁, e₂] at hh
  exact hh

/-- The error of the exact cut. -/
def cutErr (Λ T η : ℝ) : ℝ :=
  Real.exp (Λ * (Real.exp (2 * Λ) * η + 2 * Real.exp (2 * Λ - 1 / 5 * Real.exp T))) - 1

/-- **The exact cut with a far operator** (Section 15.2, before Eq. (372)). The terms in `C` are removed from
the Hamiltonian. Up to a unitary on the left this is the multiplication with one gate `restoreGate` on the
right, with a factorially small relative error. The gate does not depend on the far operator `X`, and the
norm of `X` does not enter. -/
theorem exists_exact_cut (hC : C ⊆ F) {W : Finset (Site L)} {T : ℝ}
    (hs : LineScale (lineConst ρ₀) b T 0 l #W) (hW : ∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ W) (hYne : Y.Nonempty)
    (hY : ∀ Z ∈ C, ∀ x ∈ Z, ∀ y ∈ Y, 3 * l < Site.dist x y) {Λ : ℝ}
    (hΛ : flowConst * ∑ Z ∈ C, ‖H.term Z‖ ≤ Λ) (hX : X.IsHermitian) (sX : SupportedOn Y X) :
    ∃ U E : Op (Site L) q, U ∈ unitary (Op (Site L) q) ∧ gibbsRoot (∑ Z ∈ F, H.term Z + X) =
      U * (gibbsRoot (∑ Z ∈ F \ C, H.term Z + X) * (restoreGate H F C l).op) * E ∧
        ‖E - 1‖ ≤ cutErr Λ T (Real.exp (-(lineRate ρ₀ * l * Real.log l))) := by
  set P := farPatch H F C Y hX sX l with hP
  set η := Real.exp (-(lineRate ρ₀ * l * Real.log l)) with hη
  have hYZ : ∀ Z ∈ C, ¬ Y ⊆ thicken Z l := fun Z hZ h => by
    obtain ⟨y, hy⟩ := hYne
    obtain ⟨z, hz, h₁⟩ := mem_thicken.mp (h hy)
    have h₂ := hY Z hZ z hz y hy
    rw [Site.dist_comm] at h₂
    omega
  have hT : 0 ≤ T := by linarith [hs.time_ge]
  set s := ∑ Z ∈ C, ‖H.term Z‖ with hsdef
  have hs0 : 0 ≤ s := sum_nonneg fun _ _ => norm_nonneg _
  have hfs : 0 ≤ flowConst * s := mul_nonneg flowConst_nonneg hs0
  have key := (P.norm_right_error_le (X := 1) (Xi := 1) (Matrix.mul_one 1) (T := T)
    (η := Real.exp (2 * Λ) * η) hT fun a ha w hw t ht => by
      obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp ha
      have h₁ := norm_evoDiff_farPatch_le (hX := hX) (sX := sX) hC hs hW hYne (hY Z (mem_toList.mp hZ)) w ht
      obtain ⟨n₁, n₂⟩ := P.norm_tail_le rapid_F ha hw
      rw [sum_anchors_farPatch] at n₁ n₂
      rw [Patchwork.pull, Matrix.one_mul, Matrix.mul_one]
      calc _ ≤ ‖ginv (P.tail rapid_F (some Z) w)‖ * ‖P.evoDiff (some Z) w t‖ *
            ‖gprod (P.tail rapid_F (some Z) w)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ Real.exp Λ * (‖H.term Z‖ * η) * Real.exp Λ :=
            mul_le_mul (mul_le_mul (n₂.trans (Real.exp_le_exp.mpr hΛ)) h₁ (norm_nonneg _) (Real.exp_pos _).le)
              (n₁.trans (Real.exp_le_exp.mpr hΛ)) (norm_nonneg _) (by positivity)
        _ = Real.exp (2 * Λ) * η * ‖H.term Z‖ := by rw [two_mul, Real.exp_add]; ring).2
  rw [Matrix.one_mul, Matrix.mul_one] at key
  have n1 : ‖(1 : Op (Site L) q)‖ ≤ 1 := norm_one_matrix_le
  have hc : ‖(1 : Op (Site L) q)‖ * ‖(1 : Op (Site L) q)‖ ≤ 1 := by
    have := norm_nonneg (1 : Op (Site L) q)
    nlinarith
  refine ⟨P.Zᴴ * P.Uampᴴ, P.Einv, mul_mem (Unitary.star_mem P.Z_mem_unitary) (Unitary.star_mem
    P.Uamp_mem_unitary), ?_, key.trans ?_⟩
  · have h₁ := P.amp_eq
    have h₂ : P.Zᴴ * P.Z = 1 := P.Z_mem_unitary.1
    have e₁ : P.K = ∑ Z ∈ F, H.term Z + X := K_farPatch hC
    have e₂ : P.S₀ = gibbsRoot (∑ Z ∈ F \ C, H.term Z + X) := congrArg gibbsRoot K₀_farPatch
    rw [Patchwork.amp, e₁, e₂, Vamp_farPatch hYZ] at h₁
    have h₃ := P.E_mul_Einv
    calc gibbsRoot (∑ Z ∈ F, H.term Z + X)
        = (P.Zᴴ * P.Z) * gibbsRoot (∑ Z ∈ F, H.term Z + X) * (P.E * P.Einv) := by
          rw [h₂, h₃, Matrix.one_mul, Matrix.mul_one]
      _ = P.Zᴴ * (P.Z * gibbsRoot (∑ Z ∈ F, H.term Z + X) * P.E) * P.Einv := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← h₁]; simp only [Matrix.mul_assoc]
  · refine (Patchwork.errBound_mono (by rw [sum_anchors_farPatch]; exact hs0) hc).trans ?_
    rw [Patchwork.errBound, sum_anchors_farPatch, cutErr]
    refine sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1
    have h₁ : Real.exp (2 * flowConst * s - 1 / 5 * Real.exp T) ≤ Real.exp (2 * Λ - 1 / 5 * Real.exp T) :=
      Real.exp_le_exp.mpr (by linarith)
    calc flowConst * (Real.exp (2 * Λ) * η + 2 * 1 * Real.exp (2 * flowConst * s - 1 / 5 * Real.exp T)) * s
        = flowConst * s * (Real.exp (2 * Λ) * η + 2 * Real.exp (2 * flowConst * s - 1 / 5 * Real.exp T)) := by
          ring
      _ ≤ Λ * (Real.exp (2 * Λ) * η + 2 * Real.exp (2 * Λ - 1 / 5 * Real.exp T)) := by gcongr; linarith

end Cut

/-! ### Traces after a cut -/

section Traces
variable {n : Type*} [Fintype n] [DecidableEq n] {K K' U G E P : Matrix n n ℂ} {e : ℝ}

/-- The partition function after an exact cut. -/
theorem abs_trace_cut_le (hK : K.IsHermitian) (hK' : K'.IsHermitian) (hU : U ∈ unitary (Matrix n n ℂ))
    (h : gibbsRoot K = U * (gibbsRoot K' * G) * E) (he : ‖E - 1‖ ≤ e) (he1 : e ≤ 1) :
    |(trace (NormedSpace.exp (-K))).re - (trace (NormedSpace.exp (-K') * (G * Gᴴ))).re| ≤
      3 * e * (trace (NormedSpace.exp (-K') * (G * Gᴴ))).re := by
  set A := gibbsRoot K' * G with hA
  have hg := Restoration.gibbsRoot_isHermitian hK'
  have e₁ : trace (NormedSpace.exp (-K') * (G * Gᴴ)) = trace (Aᴴ * A) := by
    rw [hA, conjTranspose_mul, hg, ← Restoration.gibbsRoot_mul_self, ← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hUU : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
  have e₂ : trace (NormedSpace.exp (-K)) = trace (E * Eᴴ * (Aᴴ * A)) := by
    have h₁ : NormedSpace.exp (-K) = Eᴴ * (Aᴴ * A) * E := by
      calc NormedSpace.exp (-K) = (gibbsRoot K)ᴴ * gibbsRoot K := by
            rw [Restoration.gibbsRoot_isHermitian hK, Restoration.gibbsRoot_mul_self]
        _ = Eᴴ * (Aᴴ * ((Uᴴ * U) * A)) * E := by
            rw [h, conjTranspose_mul, conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUU, Matrix.one_mul]
    rw [h₁, trace_mul_comm, ← Matrix.mul_assoc]
  have hP := posSemidef_conjTranspose_mul_self A
  have e₃ : trace (E * Eᴴ * (Aᴴ * A)) - trace (Aᴴ * A) = trace ((E * Eᴴ - 1) * (Aᴴ * A)) := by
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub]
  have hE : ‖E * Eᴴ - 1‖ ≤ 3 * e := by
    have e₄ : E * Eᴴ - 1 = (E - 1) * (E - 1)ᴴ + (E - 1) + (E - 1)ᴴ := by
      rw [conjTranspose_sub, conjTranspose_one]; noncomm_ring
    have h0 := norm_nonneg (E - 1)
    calc ‖E * Eᴴ - 1‖ ≤ ‖E - 1‖ * ‖(E - 1)ᴴ‖ + ‖E - 1‖ + ‖(E - 1)ᴴ‖ := by
          rw [e₄]
          exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_mul_le _ _) le_rfl)) le_rfl)
      _ ≤ 3 * e := by rw [l2_opNorm_conjTranspose]; nlinarith
  rw [e₂, e₁, ← Complex.sub_re, e₃]
  refine (Complex.abs_re_le_norm _).trans ((norm_trace_mul_le_opNorm_mul_trNorm _ _).trans ?_)
  rw [trNorm_of_posSemidef hP]
  exact mul_le_mul_of_nonneg_right hE (Complex.nonneg_iff.mp hP.trace_nonneg).1

end Traces

/-- Real multiples of the identity are Hermitian. -/
theorem isHermitian_real_smul_one {n : Type*} [DecidableEq n] (c : ℝ) :
    ((c : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]

section Spins
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {N Z Y : Finset V} {G : Gate V q}
  {Kin Kout Q K : Op V q} {Λ ε₀ T : ℝ}

omit [NeZero q] in
theorem gibbsRoot_gram (hK : K.IsHermitian) : (gibbsRoot K)ᴴ * gibbsRoot K = NormedSpace.exp (-K) := by
  rw [Restoration.gibbsRoot_isHermitian hK, Restoration.gibbsRoot_mul_self]

/-- The normalization of the weight of a Gibbs root is a partition function on the inside. -/
theorem cutNorm_gibbsRoot (hK : Kin.IsHermitian) (hN : SupportedOn N Kin) :
    0 < cutNorm N (gibbsRoot Kin) := by
  haveI : Nonempty (N → Fin q) := ⟨fun _ => 0⟩
  rw [cutNorm, gibbsRoot_gram hK, restrict_exp hN.neg, map_neg]
  exact (Complex.lt_def.mp (posSemidef_exp (restrict_hermitian N hK).neg).trace_pos).1

/-- **The trace over the inside.** The Hamiltonian is the sum of an operator on the inside `N` and an operator
on the outside. -/
theorem trace_cut (hin : Kin.IsHermitian) (hN : SupportedOn N Kin) (hout : SupportedOn Nᶜ Kout) :
    (trace (NormedSpace.exp (-(Kin + Kout)) * (G.op * G.opᴴ))).re =
      ((q : ℝ) ^ #N)⁻¹ * cutNorm N (gibbsRoot Kin) *
        (trace (NormedSpace.exp (-Kout) * cutWeight N G (gibbsRoot Kin))).re := by
  have hc : Commute (-Kout) (-Kin) := (hout.neg.commute hN.neg disjoint_compl_left)
  have hq : (q : ℂ) ^ #N ≠ 0 := pow_ne_zero' _
  have ht := (cutNorm_gibbsRoot hin hN).ne'
  have e₁ : NormedSpace.exp (-(Kin + Kout)) = NormedSpace.exp (-Kout) * NormedSpace.exp (-Kin) := by
    rw [← Matrix.exp_add_of_commute _ _ hc, neg_add, add_comm]
  have hS : SupportedOn Nᶜ (NormedSpace.exp (-Kout)) := hout.neg.exp
  have e₂ : trace (NormedSpace.exp (-Kout) * (NormedSpace.exp (-Kin) * (G.op * G.opᴴ))) =
      trace (NormedSpace.exp (-Kout) * expect N (NormedSpace.exp (-Kin) * (G.op * G.opᴴ))) := by
    rw [← trace_expect N, expect_mul_left hS]
  have e₃ : NormedSpace.exp (-Kout) * cutWeight N G (gibbsRoot Kin) =
      (((cutNorm N (gibbsRoot Kin))⁻¹ * (q : ℝ) ^ #N : ℝ) : ℂ) •
        (NormedSpace.exp (-Kout) * expect N (NormedSpace.exp (-Kin) * (G.op * G.opᴴ))) := by
    rw [cutWeight, gibbsRoot_gram hin, Transport.ptrace_apply, smul_smul, Matrix.mul_smul]
    push_cast
    rfl
  rw [e₁, Matrix.mul_assoc, e₂, e₃, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hq' : (q : ℝ) ^ #N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  field_simp

omit [NeZero q] in
/-- The Gram matrix of a gate is between `e^{-2Λ}` and `e^{2Λ}` in order. -/
theorem gram_order (hG : G.CostLE Λ) : ((Real.exp (-(2 * Λ)) : ℝ) : ℂ) • (1 : Op V q) ≤ G.op * G.opᴴ ∧
    G.op * G.opᴴ ≤ ((Real.exp (2 * Λ) : ℝ) : ℂ) • (1 : Op V q) := by
  have hh := isHermitian_mul_conjTranspose_self G.op
  have hq : ∀ v, quad (G.op * G.opᴴ) v = vnorm (G.opᴴ *ᵥ v) ^ 2 := fun v => by
    have h := quad_gram G.opᴴ v
    rwa [conjTranspose_conjTranspose] at h
  have hsq : ∀ {a c : ℝ}, 0 ≤ a → 0 ≤ c → a ≤ Real.exp Λ * c → a ^ 2 ≤ Real.exp (2 * Λ) * c ^ 2 :=
    fun ha hc h => by
      calc _ ≤ (Real.exp Λ * _) ^ 2 := pow_le_pow_left₀ ha h 2
        _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; norm_num
  constructor
  · rw [Matrix.le_iff]
    refine posSemidef_of_quad (hh.sub (isHermitian_real_smul_one _)) fun v => ?_
    rw [quad_sub, quad_real_smul, quad_one, hq, sub_nonneg, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    refine hsq (vnorm_nonneg _) (vnorm_nonneg _) ?_
    have h₁ : G.invᴴ *ᵥ (G.opᴴ *ᵥ v) = v := by
      rw [mulVec_mulVec, ← conjTranspose_mul, G.op_inv, conjTranspose_one, one_mulVec]
    calc vnorm v = vnorm (G.invᴴ *ᵥ (G.opᴴ *ᵥ v)) := by rw [h₁]
      _ ≤ ‖G.invᴴ‖ * vnorm (G.opᴴ *ᵥ v) := vnorm_mulVec_le _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [l2_opNorm_conjTranspose]; exact hG.2) (vnorm_nonneg _)
  · rw [Matrix.le_iff]
    refine posSemidef_of_quad ((isHermitian_real_smul_one _).sub hh) fun v => ?_
    rw [quad_sub, quad_real_smul, quad_one, hq, sub_nonneg]
    refine hsq (vnorm_nonneg _) (vnorm_nonneg _) ((vnorm_mulVec_le _ _).trans ?_)
    exact mul_le_mul_of_nonneg_right (by rw [l2_opNorm_conjTranspose]; exact hG.1) (vnorm_nonneg _)

/-- The weights are between `e^{-2Λ}` and `e^{2Λ}` in order. -/
theorem cutWeight_order (hK : Kin.IsHermitian) (hN : SupportedOn N Kin) (hG : G.CostLE Λ) :
    ((Real.exp (-(2 * Λ)) : ℝ) : ℂ) • (1 : Op V q) ≤ cutWeight N G (gibbsRoot Kin) ∧
      cutWeight N G (gibbsRoot Kin) ≤ ((Real.exp (2 * Λ) : ℝ) : ℂ) • (1 : Op V q) := by
  set M := gibbsRoot Kin with hM
  set t := cutNorm N M with ht
  have ht0 : 0 < t := cutNorm_gibbsRoot hK hN
  have sM : SupportedOn N M := supportedOn_gibbsRoot hN
  have hone : ((t⁻¹ : ℝ) : ℂ) • Transport.ptrace N (Mᴴ * M) = 1 := by
    rw [ptrace_eq_cutNorm sM, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht0.ne', Complex.ofReal_one,
      one_smul]
  -- the weight is a positive map
  have key : ∀ P : Op V q, P.PosSemidef →
      (((t⁻¹ : ℝ) : ℂ) • Transport.ptrace N (Mᴴ * M * P)).PosSemidef := fun P hP => by
    rw [Matrix.mul_assoc, Transport.ptrace_mul_comm sM.conjTranspose, Transport.ptrace_apply]
    have h₁ := expect_posSemidef N (hP.mul_mul_conjTranspose_same M)
    have h₂ : ((q : ℂ) ^ #N) = (((q : ℝ) ^ #N : ℝ) : ℂ) := by push_cast; rfl
    rw [h₂]
    exact posSemidef_smul_nonneg (posSemidef_smul_nonneg h₁ (by positivity)) (inv_nonneg.mpr ht0.le)
  have hlin : ∀ c : ℝ, ((t⁻¹ : ℝ) : ℂ) • Transport.ptrace N (Mᴴ * M * ((c : ℂ) • 1)) = (c : ℂ) • 1 := by
    intro c
    rw [Matrix.mul_smul, Matrix.mul_one, map_smul, smul_comm, hone]
  obtain ⟨g₁, g₂⟩ := gram_order hG
  constructor
  · have h := key _ (Matrix.le_iff.mp g₁)
    rw [Matrix.mul_sub, map_sub, smul_sub, hlin] at h
    exact Matrix.le_iff.mpr h
  · have h := key _ (Matrix.le_iff.mp g₂)
    rw [Matrix.mul_sub, map_sub, smul_sub, hlin] at h
    exact Matrix.le_iff.mpr h

/-- **The root of a weight as a gate.** -/
theorem exists_root_gate (hQ : Q.IsHermitian) (sQ : SupportedOn Z Q)
    (l : ((Real.exp (-(2 * Λ)) : ℝ) : ℂ) • (1 : Op V q) ≤ Q)
    (u : Q ≤ ((Real.exp (2 * Λ) : ℝ) : ℂ) • (1 : Op V q)) :
    ∃ g : Gate V q, g.supp = Z ∧ g.op * g.opᴴ = Q ∧ g.CostLE Λ := by
  set A := restrict Z Q with hA
  have hAh : A.IsHermitian := restrict_hermitian Z hQ
  have hres : ∀ c : ℝ, restrict Z ((c : ℂ) • (1 : Op V q)) = (c : ℂ) • 1 := fun c => by
    rw [map_smul, restrict_one]
  have b₁ : ∀ i, Real.exp (-(2 * Λ)) ≤ hAh.eigenvalues i := fun i => by
    have h := quad_nonneg (restrict_posSemidef Z (Matrix.le_iff.mp l)) (eigvec hAh i)
    rw [map_sub, hres, quad_sub, quad_real_smul, quad_one, vnorm_eigvec, ← hA, quad_eigvec] at h
    linarith
  have b₂ : ∀ i, hAh.eigenvalues i ≤ Real.exp (2 * Λ) := fun i => by
    have h := quad_nonneg (restrict_posSemidef Z (Matrix.le_iff.mp u)) (eigvec hAh i)
    rw [map_sub, hres, quad_sub, quad_real_smul, quad_one, vnorm_eigvec, ← hA, quad_eigvec] at h
    linarith
  have b₀ : ∀ i, 0 < hAh.eigenvalues i := fun i => (Real.exp_pos _).trans_le (b₁ i)
  have hexp : ∀ x : ℝ, √(Real.exp (2 * x)) = Real.exp x := fun x => by
    rw [← Real.exp_half]; congr 1; ring
  set R := hermFn hAh Real.sqrt with hR
  set Ri := hermFn hAh fun x => (√x)⁻¹ with hRi
  have hRR : R * R = A := by
    rw [hR, hermFn_mul]
    conv_rhs => rw [← hermFn_eq_spectral hAh]
    exact hermFn_congr_eig hAh fun i => Real.mul_self_sqrt (b₀ i).le
  have hRh : Rᴴ = R := hermFn_isHermitian hAh _
  have hRRi : R * Ri = 1 := by
    rw [hR, hRi, hermFn_mul]
    exact hermFn_eq_one_of_forall hAh fun i => mul_inv_cancel₀ (Real.sqrt_pos.mpr (b₀ i)).ne'
  refine ⟨Gate.ofMulEqOne Z (embed Z R) (embed Z Ri) (supportedOn_embed Z R)
    (by rw [← map_mul, hRRi, map_one]), rfl, ?_, ?_, ?_⟩
  · change embed Z R * (embed Z R)ᴴ = Q
    rw [← embed_conjTranspose, hRh, ← map_mul, hRR, embed_restrict sQ]
  · refine (norm_embed_le R).trans (norm_hermFn_le hAh (Real.exp_pos _).le fun i => ?_)
    rw [abs_of_nonneg (Real.sqrt_nonneg _), ← hexp Λ]
    exact Real.sqrt_le_sqrt (b₂ i)
  · refine (norm_embed_le Ri).trans (norm_hermFn_le hAh (Real.exp_pos _).le fun i => ?_)
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have h₁ : Real.exp (-Λ) ≤ √(hAh.eigenvalues i) := by
      rw [← hexp (-Λ)]
      refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) (b₁ i))
      congr 1; ring
    calc (√(hAh.eigenvalues i))⁻¹ ≤ (Real.exp (-Λ))⁻¹ := inv_anti₀ (Real.exp_pos _) h₁
      _ = Real.exp Λ := by rw [← Real.exp_neg, neg_neg]

/-! ### The pressure of a weight on the outside -/

omit [NeZero q] in
/-- For a gate on the region `N` the test of any density is the Gram matrix of the gate. -/
theorem insideTest_of_subset (hG : G.supp ⊆ N)
    {ζ : Matrix ((Nᶜ : Finset V) → Fin q) ((Nᶜ : Finset V) → Fin q) ℂ} (hζ : IsDensity ζ) :
    insideTest (cutMat N G.op) ζ = restrict N (G.op * G.opᴴ) := by
  have h₁ : SupportedOn N (G.op * G.opᴴ) := (G.supp_op.mono hG).mul (G.supp_op.mono hG).conjTranspose
  rw [insideTest, ← cutMat_adj, ← cutMat_mul, cutMat_inn h₁, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul]
  ext i j
  have h₂ := hζ.tr
  rw [trace] at h₂
  simp only [matPtrace1, kroneckerMap_apply]
  rw [← Finset.sum_mul]
  change (∑ x, diag ζ x) * _ = _
  rw [h₂, one_mul]

/-- **Proposition 9 for a weight on a region `N`** (Eq. (375)). The weight is the Gram matrix of a gate `G` on
`N`, for instance the root of a positive operator. There is one Hermitian operator `B` near the support of the
gate such that `Tr e^{-K₁} G G†` is the partition function of `K₁ + B`, up to a small relative error, for all
Hamiltonians `K₁` that differ from `K` far away from the gate. -/
theorem exists_weight_term (h : QuietCut N Y G K Λ ε₀ T) (hG : G.supp ⊆ N) :
    ∃ B : Op V q, B.IsHermitian ∧ SupportedOn (N \ Y) B ∧ ‖B‖ ≤ 2 * Λ ∧
      ∀ K₁ : Op V q, K₁.IsHermitian → SupportedOn N K₁ →
        (∀ s, |s| ≤ T → ‖G.inv * evo K s (K₁ - K) * G.op - evo K s (K₁ - K)‖ ≤ ε₀) →
          |Real.log (trace (NormedSpace.exp (-K₁) * (G.op * G.opᴴ))).re - Reg.pressure (K₁ + B)| ≤
            2 * cutMoveErr ε₀ Λ T := by
  haveI : Nonempty ((Nᶜ : Finset V) → Fin q) := ⟨fun _ => 0⟩
  haveI : Nonempty (N → Fin q) := ⟨fun _ => 0⟩
  set ζ : Matrix ((Nᶜ : Finset V) → Fin q) ((Nᶜ : Finset V) → Fin q) ℂ :=
    Reg.gibbsState 0 with hζdef
  have hζ : IsDensity ζ := Reg.isDensity_gibbsState isHermitian_zero
  set Bl := localCorrection N Y G K ζ with hBl
  have hBh : Bl.IsHermitian := localCorrection_isHermitian Y G h.herm hζ
  have hBs : SupportedOn (N \ Y) Bl := supportedOn_localCorrection N Y G K ζ
  refine ⟨-Bl, hBh.neg, hBs.neg, by rw [norm_neg]; exact norm_localCorrection_le h hζ, ?_⟩
  intro K₁ hK₁ sK₁ hq
  have hU := isUnit_cutMat_op N G
  set k := restrict N K₁ with hk
  have hkh : k.IsHermitian := restrict_hermitian N hK₁
  set corr := pressureCorrection (cutMat N G.op) k ζ with hcorr
  have hch : corr.IsHermitian := pressureCorrection_isHermitian hU hζ hkh
  -- the exact correction
  have sG : SupportedOn N (G.op * G.opᴴ) := (G.supp_op.mono hG).mul (G.supp_op.mono hG).conjTranspose
  obtain ⟨A, R, -, hR, hRR, -, -, hL⟩ := exists_boundaryTest hU hζ
  have hLT := hL k hkh
  have e₁ : NormedSpace.exp (-(k - corr)) = gibbsRoot k * restrict N (G.op * G.opᴴ) * gibbsRoot k := by
    have h₁ : -(k - corr) = testLog (cutMat N G.op) k ζ := by rw [hcorr, pressureCorrection]; abel
    rw [h₁, hLT.rel, hRR, insideTest_of_subset hG hζ]
  have e₂ : trace (NormedSpace.exp (-(k - corr))) =
      trace (restrict N (NormedSpace.exp (-K₁) * (G.op * G.opᴴ))) := by
    rw [e₁, restrict_mul sK₁.neg.exp, restrict_exp sK₁.neg, map_neg, ← Restoration.gibbsRoot_mul_self,
      trace_mul_comm, ← Matrix.mul_assoc]
  have hc₀ : (Fintype.card V : ℝ) - #N = #(Nᶜ : Finset V) := by
    rw [card_compl, Nat.cast_sub (card_le_univ N)]
  have hq0 : (0 : ℝ) < (q : ℝ) ^ #(Nᶜ : Finset V) := pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) _
  have e₃ : Real.log (trace (NormedSpace.exp (-K₁) * (G.op * G.opᴴ))).re =
      Reg.pressure (k - corr) + ((Fintype.card V : ℝ) - #N) * Real.log q := by
    have h₁ : trace (NormedSpace.exp (-K₁) * (G.op * G.opᴴ)) =
        (((q : ℝ) ^ #(Nᶜ : Finset V) : ℝ) : ℂ) *
          trace (restrict N (NormedSpace.exp (-K₁) * (G.op * G.opᴴ))) := by
      conv_lhs => rw [← embed_restrict (sK₁.neg.exp.mul sG)]
      rw [trace_embed]
      push_cast
      rfl
    have h₂ : 0 < (trace (NormedSpace.exp (-(k - corr)))).re :=
      (Complex.lt_def.mp (posSemidef_exp (hkh.sub hch).neg).trace_pos).1
    rw [h₁, Complex.re_ofReal_mul, ← e₂, Real.log_mul hq0.ne' h₂.ne', Real.log_pow, hc₀, Reg.pressure]
    ring
  have e₄ : Reg.pressure (K₁ + -Bl) =
      Reg.pressure (k - restrict N Bl) + ((Fintype.card V : ℝ) - #N) * Real.log q := by
    rw [← sub_eq_add_neg, Reg.pressure_eq_restrict (hK₁.sub hBh) (sK₁.sub (hBs.mono sdiff_subset)), map_sub]
  have h₁ := norm_correction_sub_local_le' h hK₁ sK₁ hq hζ
  have h₂ := Reg.abs_pressure_sub_le (hkh.sub hch) (hkh.sub (restrict_hermitian N hBh))
  have h₃ : k - corr - (k - restrict N Bl) = -(corr - restrict N Bl) := by abel
  rw [h₃, norm_neg] at h₂
  rw [e₃, e₄, add_sub_add_right_eq_sub]
  exact h₂.trans h₁

end Spins

/-! ### Quiet evolutions -/

section Quiet

/-- A similarity by a gate hardly moves an operator that is close to an operator away from the gate. -/
theorem norm_conj_sub_le {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {G : Gate V q} {Λ e : ℝ}
    (hG : G.CostLE Λ) (hΛ : 0 ≤ Λ) {A A' : Op V q} {E : Finset V} (hA' : SupportedOn E A')
    (hd : Disjoint G.supp E) (h : ‖A - A'‖ ≤ e) :
    ‖G.inv * A * G.op - A‖ ≤ 2 * Real.exp (2 * Λ) * e := by
  have h₁ : G.inv * A' * G.op = A' := by
    rw [Matrix.mul_assoc, hA'.mul_comm G.supp_op hd.symm, ← Matrix.mul_assoc, G.inv_op, Matrix.one_mul]
  have h₂ : G.inv * A * G.op - A = G.inv * (A - A') * G.op - (A - A') := by
    rw [Matrix.mul_sub, Matrix.sub_mul, h₁]; abel
  have h₃ : 1 ≤ Real.exp (2 * Λ) := Real.one_le_exp (by linarith)
  have h₄ : 0 ≤ e := (norm_nonneg _).trans h
  rw [h₂]
  calc _ ≤ ‖G.inv‖ * ‖A - A'‖ * ‖G.op‖ + ‖A - A'‖ := (norm_sub_le _ _).trans (add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) le_rfl)
    _ ≤ Real.exp Λ * e * Real.exp Λ + e := by
        gcongr
        · exact hG.2
        · exact hG.1
    _ = Real.exp (2 * Λ) * e + e := by rw [two_mul, Real.exp_add]; ring
    _ ≤ _ := by nlinarith

variable {L q ρ₀ : ℕ} [NeZero L] {b : ℝ} {H : Interaction L q ρ₀ b} {F : Finset (Finset (Site L))}
  {W S₀ N Y : Finset (Site L)} {T Λ ε₀ : ℝ} {l : ℕ} {G : Gate (Site L) q} {A : Op (Site L) q}

/-- **Quiet evolutions** under an ordinary Hamiltonian. The operator `A` acts at distance more than `l` from
the gate. It can have a large support and a large norm. -/
theorem norm_conj_evo_le (hs : LineScale (lineConst ρ₀) b T 0 l #W)
    (hW : ∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ W) (hA : SupportedOn S₀ A) (hG : G.CostLE Λ) (hΛ : 0 ≤ Λ)
    (hd : Disjoint G.supp (thicken S₀ l)) {t : ℝ} (ht : |t| ≤ T) :
    ‖G.inv * evo (∑ Z ∈ F, H.term Z) t A * G.op - evo (∑ Z ∈ F, H.term Z) t A‖ ≤
      2 * Real.exp (2 * Λ) * (‖A‖ * Real.exp (-(lineRate ρ₀ * l * Real.log l))) := by
  let P : CoreHam L q ρ₀ b Empty :=
    { H := H, F := F, core := Empty.elim, big := Empty.elim
      herm := fun i => i.elim, supp := fun i => i.elim }
  have hcore : P.cores = ∅ := by rw [CoreHam.cores, univ_eq_empty, biUnion_empty]
  have hcut : P.IsCut (lineConst ρ₀) T S₀ l (thicken S₀ l) :=
    P.isCut_thicken _ T hs.range_le fun x _ y hy => absurd (hcore ▸ hy) (notMem_empty y)
  have h := P.norm_evo_total_sub_le (A := 0) hW hs hcut isHermitian_zero (supportedOn_zero _) hA ht
  have e₁ : P.total = ∑ Z ∈ F, H.term Z := by
    rw [CoreHam.total, univ_eq_empty, sum_empty, add_zero]
  rw [add_zero, add_zero, e₁] at h
  exact norm_conj_sub_le hG hΛ (WeightedEvolution.supportedOn_evo (P.supportedOn_ham _)
    (hA.mono (subset_thicken S₀ l)) t) hd h

/-- **The hypotheses of Proposition 9 for an ordinary Hamiltonian** on a region `N` and a gate that is far
from `Y`. The set `S₀` contains all terms that meet `Y`. -/
theorem quietCut_ordinary (hs : LineScale (lineConst ρ₀) b T 0 l #W)
    (hW : ∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ W) (hYN : Y ⊆ N) (hFN : ∀ Z ∈ F, Z ⊆ N) (hG : G.CostLE Λ)
    (hYS : Y ⊆ S₀) (hS₀ : ∀ Z ∈ F, H.term Z ≠ 0 → ¬ Disjoint Z Y → Z ⊆ S₀)
    (hd : Disjoint G.supp (thicken S₀ l)) (hΛ : 0 ≤ Λ) (hΛT : 4 * Λ ≤ Real.cosh T) (hsmall : ε₀ * T ≤ 1 / 2)
    (hε : 2 * Real.exp (2 * Λ) *
      (2 * ‖∑ Z ∈ F, H.term Z‖ * Real.exp (-(lineRate ρ₀ * l * Real.log l))) ≤ ε₀) :
    QuietCut N Y G (∑ Z ∈ F, H.term Z) Λ ε₀ T where
  subset := hYN
  away := hd.mono_right (hYS.trans (subset_thicken S₀ l))
  herm := EvoAux.isHermitian_sum fun Z _ => H.hermitian Z
  supp := SupportedOn.sum fun Z hZ => (H.support Z).mono (hFN Z hZ)
  cost := hG
  time := hs.time_ge
  tail := hΛT
  small := hsmall
  quiet w t ht := by
    set K := ∑ Z ∈ F, H.term Z with hK
    have h₁ : SupportedOn S₀ ((weyl w)ᴴ * K * weyl w - K) := by
      rw [hK, QuietCut.conj_sum_sub (E := F) (h := H.term) (Sp := id) (fun Z _ => H.support Z)
        (weyl_mem_unitary w) (supportedOn_weyl w)]
      refine SupportedOn.sum fun Z hZ => ?_
      obtain ⟨hZ₁, hZ₂⟩ := mem_filter.mp hZ
      by_cases h0 : H.term Z = 0
      · rw [h0, Matrix.mul_zero, Matrix.zero_mul, sub_zero]; exact supportedOn_zero _
      · exact ((supportedOn_weyl_conj (H.support Z) w).sub (H.support Z)).mono (hS₀ Z hZ₁ h0 hZ₂)
    have h₂ : ‖(weyl w)ᴴ * K * weyl w - K‖ ≤ 2 * ‖K‖ := by
      have h₃ : ‖(weyl w)ᴴ * K * weyl w‖ = ‖K‖ := by
        rw [CStarRing.norm_mul_mem_unitary _ (weyl_mem_unitary w)]
        exact CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (weyl_mem_unitary w))
      linarith [norm_sub_le ((weyl w)ᴴ * K * weyl w) K]
    refine (norm_conj_evo_le hs hW h₁ hG hΛ hd ht).trans (le_trans ?_ hε)
    gcongr

end Quiet

/-! ### Half of the successes and the failure -/

section Failure
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {N : Finset V} {G : Gate V q}
  {K₀ Kout : Op V q} {Λ : ℝ}

/-- The exponential of the pressure is the partition function. -/
theorem exp_pressure {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) : Real.exp (Reg.pressure K) = (trace (NormedSpace.exp (-K))).re :=
  Real.exp_log (Complex.lt_def.mp (posSemidef_exp hK.neg).trace_pos).1

/-- **The failure weight** `Q_f = Q₀ - S / 2` of Eq. (374) is the Gram matrix of a gate on the outside part of
the zone of the cut. -/
theorem exists_failure_gate (hK : K₀.IsHermitian) (hN : SupportedOn N K₀) (hG : G.CostLE Λ) {S : Op V q}
    (hS : RelOrder (1 / 4) S (cutWeight N G (gibbsRoot K₀))) (sS : SupportedOn (G.supp \ N) S) :
    ∃ g : Gate V q, g.supp = G.supp \ N ∧
      g.op * g.opᴴ = cutWeight N G (gibbsRoot K₀) - ((1 / 2 : ℝ) : ℂ) • S ∧ g.CostLE (Λ + 1) := by
  set Q₀ := cutWeight N G (gibbsRoot K₀) with hQ₀
  obtain ⟨o₁, o₂⟩ := cutWeight_order (G := G) hK hN hG
  rw [← hQ₀] at o₁ o₂
  have hQh : Q₀.PosDef := cutWeight_posDef (supportedOn_gibbsRoot hN) (isUnit_gibbsRoot K₀)
  have sQ : SupportedOn (G.supp \ N) Q₀ := supportedOn_cutWeight (supportedOn_gibbsRoot hN) G.supp_op
  have hexp : (8 / 3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  refine exists_root_gate (hQh.1.sub ?_) (sQ.sub (sS.smul _)) ?_ ?_
  · rw [IsHermitian, conjTranspose_smul, hS.posDef.1.eq, Complex.star_def, Complex.conj_ofReal]
  · -- the lower bound
    have h₁ : ((3 / 8 : ℝ) : ℂ) • Q₀ ≤ Q₀ - ((1 / 2 : ℝ) : ℂ) • S := by
      have h₂ := smul_mono_right (r := 1 / 2) hS.le_order' (by norm_num)
      rw [smul_smul, ← Complex.ofReal_mul] at h₂
      calc ((3 / 8 : ℝ) : ℂ) • Q₀ = Q₀ - (((1 / 2) * (1 + 1 / 4) : ℝ) : ℂ) • Q₀ := by
            conv_rhs => lhs; rw [← one_smul ℂ Q₀]
            rw [← sub_smul]
            congr 1
            push_cast
            norm_num
        _ ≤ _ := sub_le_sub_left h₂ _
    refine le_trans ?_ h₁
    have h₂ := smul_mono_right (r := 3 / 8) o₁ (by norm_num)
    rw [smul_smul, ← Complex.ofReal_mul] at h₂
    refine le_trans (smul_mono_left PosSemidef.one ?_) h₂
    have h₃ : Real.exp (-(2 * (Λ + 1))) = Real.exp (-(2 * Λ)) * (Real.exp 2)⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    have h₄ : (Real.exp 2)⁻¹ ≤ 3 / 8 := by
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    rw [h₃, mul_comm]
    exact mul_le_mul_of_nonneg_right h₄ (Real.exp_pos _).le
  · -- the upper bound
    refine le_trans (sub_le_self _ (Matrix.nonneg_iff_posSemidef.mpr
      (posSemidef_smul_nonneg hS.posDef.posSemidef (by norm_num)))) (o₂.trans ?_)
    exact smul_mono_left PosSemidef.one (Real.exp_le_exp.mpr (by linarith))

end Failure

/-- **The balance of one trial**, for the numbers `w` of the weights and the partition functions `Z`. Half of
the successes and the failure together are the original. -/
theorem trial_balance {n : ℕ} {a κ w Z : Fin n → ℝ} {κ₀ w₀ wf Z₀ Zf θ : ℝ} (ha : ∀ j, 0 ≤ a j)
    (hκ : ∀ j, 0 < κ j) (hκ₀ : 0 < κ₀) (hw : ∀ j, 0 ≤ w j) (hwf : 0 ≤ wf)
    (hf : wf = w₀ - (∑ j, a j * w j) / 2) (hS : 3 / 4 * w₀ ≤ ∑ j, a j * w j)
    (hZ : ∀ j, |Z j - κ j * w j| ≤ 3 * θ * (κ j * w j)) (hZ₀ : |Z₀ - κ₀ * w₀| ≤ 3 * θ * (κ₀ * w₀))
    (hZf : |Zf - κ₀ * wf| ≤ 3 * θ * (κ₀ * wf)) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 100) :
    |∑ j, a j / 2 * κ₀ / κ j * Z j + Zf - Z₀| ≤ 8 * θ * Z₀ ∧
      Z₀ / 3 ≤ ∑ j, a j / 2 * κ₀ / κ j * Z j := by
  set S := ∑ j, a j * w j with hSdef
  have hS0 : 0 ≤ S := sum_nonneg fun j _ => mul_nonneg (ha j) (hw j)
  have hw₀ : 0 ≤ w₀ := by linarith
  have e : ∑ j, a j / 2 * κ₀ / κ j * (κ j * w j) = κ₀ * S / 2 := by
    rw [hSdef, mul_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    have := (hκ j).ne'
    field_simp
  -- the successes
  have h₁ : |∑ j, a j / 2 * κ₀ / κ j * Z j - κ₀ * S / 2| ≤ 3 * θ * (κ₀ * S / 2) := by
    rw [← e, ← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    have h0 : 0 ≤ a j / 2 * κ₀ / κ j := div_nonneg (mul_nonneg (by linarith [ha j]) hκ₀.le) (hκ j).le
    rw [← mul_sub, abs_mul, abs_of_nonneg h0]
    calc _ ≤ a j / 2 * κ₀ / κ j * (3 * θ * (κ j * w j)) := mul_le_mul_of_nonneg_left (hZ j) h0
      _ = _ := by ring
  set U := ∑ j, a j / 2 * κ₀ / κ j * Z j with hU
  have p₀ : 0 ≤ κ₀ * w₀ := mul_nonneg hκ₀.le hw₀
  have pS : 0 ≤ κ₀ * S := mul_nonneg hκ₀.le hS0
  have pf : 0 ≤ κ₀ * wf := mul_nonneg hκ₀.le hwf
  have hS' : 3 / 4 * (κ₀ * w₀) ≤ κ₀ * S := by nlinarith
  have hf' : κ₀ * wf = κ₀ * w₀ - κ₀ * S / 2 := by rw [hf]; ring
  rw [abs_le] at h₁ hZ₀ hZf
  have k₁ : θ * (κ₀ * w₀) ≤ 1 / 100 * (κ₀ * w₀) := mul_le_mul_of_nonneg_right hθ p₀
  have k₂ : θ * (κ₀ * S) ≤ 1 / 100 * (κ₀ * S) := mul_le_mul_of_nonneg_right hθ pS
  have k₃ : 0 ≤ θ * (κ₀ * w₀) := mul_nonneg hθ0 p₀
  have k₄ : 97 / 100 * (κ₀ * w₀) ≤ Z₀ := by linarith [hZ₀.1]
  have k₅ : θ * (97 / 100 * (κ₀ * w₀)) ≤ θ * Z₀ := mul_le_mul_of_nonneg_left k₄ hθ0
  have k₆ : θ * (κ₀ * wf) = θ * (κ₀ * w₀) - θ * (κ₀ * S) / 2 := by rw [hf']; ring
  constructor
  · rw [abs_le]
    constructor <;> linarith [h₁.1, h₁.2, hZ₀.1, hZ₀.2, hZf.1, hZf.2]
  · linarith [h₁.1, hZ₀.2]

/-! ### The parameters -/

section Numbers
open Filter Topology

/-- The conditions on the time `T = r^{1/3}`, where `x = log r = 3 log T`. -/
theorem exists_large_time (c A : ℝ) : ∃ T₀ : ℝ, ∀ T, T₀ ≤ T → 16 ≤ T ∧ c ≤ Real.log (T ^ 3) ∧
    10 ^ 6 * Real.log (T ^ 3) ^ 2 ≤ T ∧ A * T ^ 6 ≤ Real.exp (T / 2) ∧ Real.log 1250 ≤ T ^ (3 / 4 : ℝ) := by
  have h₁ : ∀ᶠ T : ℝ in atTop, c ≤ Real.log (T ^ 3) :=
    (Real.tendsto_log_atTop.comp (tendsto_pow_atTop three_ne_zero)).eventually_ge_atTop c
  have h₂ : ∀ᶠ T : ℝ in atTop, 10 ^ 6 * Real.log (T ^ 3) ^ 2 ≤ T := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (c := 1 / (9 * 10 ^ 6)) (by positivity)
    filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with T hT h0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg h0, abs_of_nonneg (sq_nonneg _)] at hT
    rw [Real.log_pow]
    push_cast
    linarith
  have h₃ : ∀ᶠ T : ℝ in atTop, A * T ^ 6 ≤ Real.exp (T / 2) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp
      (tendsto_id.atTop_div_const (r := 2) two_pos)
    have h' := (h.const_mul (|A| * 2 ^ 6)).eventually_le_const (u := 1) (by rw [mul_zero]; exact one_pos)
    filter_upwards [h', eventually_ge_atTop (0 : ℝ)] with T hT h0
    simp only [Function.comp_apply, id] at hT
    have h₄ : |A| * T ^ 6 * Real.exp (-(T / 2)) ≤ 1 := by
      calc _ = |A| * 2 ^ 6 * ((T / 2) ^ 6 * Real.exp (-(T / 2))) := by ring
        _ ≤ 1 := hT
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h₄
    exact (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)).trans h₄
  have h₄ : ∀ᶠ T : ℝ in atTop, Real.log 1250 ≤ T ^ (3 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  obtain ⟨T₀, h⟩ := eventually_atTop.mp ((eventually_ge_atTop (16 : ℝ)).and (h₁.and (h₂.and (h₃.and h₄))))
  exact ⟨T₀, h⟩

theorem cutErr_le {Λ T η y : ℝ} (hΛ : 0 ≤ Λ) (hη : 0 ≤ η) (hη' : η ≤ Real.exp (-y)) (h₁ : 3 * Λ + T ≤ y)
    (h₂ : 3 * Λ + T ≤ 1 / 5 * Real.exp T) (hT : 2 ≤ T) : cutErr Λ T η ≤ 6 * Real.exp (-T) := by
  have hE : Real.exp (-T) ≤ 1 / 3 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp T])
  have h₅ : Λ ≤ Real.exp Λ := by linarith [Real.add_one_le_exp Λ]
  have h₆ : Λ * (Real.exp (2 * Λ) * η) ≤ Real.exp (-T) := by
    calc _ ≤ Real.exp Λ * (Real.exp (2 * Λ) * Real.exp (-y)) := by gcongr
      _ = Real.exp (Λ + (2 * Λ + -y)) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have h₇ : Λ * Real.exp (2 * Λ - 1 / 5 * Real.exp T) ≤ Real.exp (-T) := by
    calc _ ≤ Real.exp Λ * Real.exp (2 * Λ - 1 / 5 * Real.exp T) :=
          mul_le_mul_of_nonneg_right h₅ (Real.exp_pos _).le
      _ = Real.exp (Λ + (2 * Λ - 1 / 5 * Real.exp T)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  set z := Λ * (Real.exp (2 * Λ) * η + 2 * Real.exp (2 * Λ - 1 / 5 * Real.exp T)) with hz
  have hz' : z = Λ * (Real.exp (2 * Λ) * η) + 2 * (Λ * Real.exp (2 * Λ - 1 / 5 * Real.exp T)) := by
    rw [hz]; ring
  have hz0 : 0 ≤ z := by positivity
  have h₈ := GateCalculus.exp_sub_one_le_two_mul hz0 (by linarith)
  rw [cutErr, ← hz]
  linarith

theorem moveErr_le {ε₀ Λ T P : ℝ} (h₁ : ε₀ * T ≤ Real.exp (-T)) (hP : 1 ≤ P) (hΛ : Λ ≤ P) :
    cutMoveErr ε₀ Λ T ≤ 9 * slopeBound * P * Real.exp (-T) := by
  have hsB := slopeBound_pos
  have hE := Real.exp_pos (-T)
  have h₅ : 2 * Λ / Real.cosh T ≤ 4 * P * Real.exp (-T) := by
    rw [div_le_iff₀ (Real.cosh_pos T)]
    have h₆ : 1 / 2 ≤ Real.exp (-T) * Real.cosh T := by
      calc (1 : ℝ) / 2 = Real.exp (-T) * (Real.exp T / 2) := by
            rw [mul_div_assoc', ← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [Real.cosh_eq]; linarith) hE.le
    nlinarith
  have h₆ : Real.exp (-T) ≤ P * Real.exp (-T) := le_mul_of_one_le_left hE.le hP
  rw [cutMoveErr]
  calc _ ≤ slopeBound * (9 * (P * Real.exp (-T))) := mul_le_mul_of_nonneg_left (by linarith) hsB.le
    _ = _ := by ring

/-- `T^{3/4} ≤ T / 2`. -/
theorem rpow_le_half {T : ℝ} (hT : 16 ≤ T) : T ^ (3 / 4 : ℝ) ≤ T / 2 := by
  have h₅ : T = T ^ (3 / 4 : ℝ) * T ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have h₆ : (2 : ℝ) ≤ T ^ (1 / 4 : ℝ) := by
    calc (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hT (by norm_num)
  have h₇ : 0 ≤ T ^ (3 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  nlinarith

/-- **The errors of a trial.** With the time `T = r^{1/3}` and `y = c r log r` all errors are at most
`e^{-r^{1/4}} / 8`, if the cost `Λ` of the boundary is at most `y / 16`, and if the error `η` of the
restriction to balls is at most `e^{-y}`. -/
theorem errors_le {T Λ η y : ℝ} (hT : 16 ≤ T) (hy : 16 * T ^ 3 ≤ y) (hy' : y ≤ T ^ 6)
    (h₃ : 8 * (6 + 9 * slopeBound) * T ^ 6 ≤ Real.exp (T / 2)) (h₄ : Real.log 1250 ≤ T ^ (3 / 4 : ℝ))
    (hΛ : 0 ≤ Λ) (hΛ' : Λ + 1 ≤ y / 16) (hη : 0 ≤ η) (hη' : η ≤ Real.exp (-y)) :
    4 * (Λ + 1) ≤ Real.cosh T ∧ Real.exp (-(y / 2)) * T ≤ 1 / 2 ∧
      2 * Real.exp (2 * (Λ + 1)) * (2 * Real.exp (T ^ 3) * η) ≤ Real.exp (-(y / 2)) ∧
      cutErr Λ T η ≤ Real.exp (-T ^ (3 / 4 : ℝ)) / 8 ∧
      cutMoveErr (Real.exp (-(y / 2))) (Λ + 1) T ≤ Real.exp (-T ^ (3 / 4 : ℝ)) / 8 ∧
      Real.exp (-T ^ (3 / 4 : ℝ)) / 8 ≤ 1 / 10000 := by
  have hsB := slopeBound_pos
  have hT1 : 1 ≤ T := by linarith
  have hTR : T ≤ T ^ 3 := le_self_pow₀ hT1 three_ne_zero
  have hT6 : 1 ≤ T ^ 6 := one_le_pow₀ hT1
  have hTT : T ≤ T ^ 6 := le_self_pow₀ hT1 (by norm_num)
  have hEp := Real.exp_pos (-T)
  -- the exponential of `T`
  have hexpT : 48 * T ^ 6 ≤ Real.exp T := by
    have hexp : 48 * T ^ 6 ≤ Real.exp (T / 2) :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) h₃
    exact hexp.trans (Real.exp_le_exp.mpr (by linarith))
  have hcosh : Real.exp T / 2 ≤ Real.cosh T := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-T)]
  have hE : Real.exp (-T) ≤ 1 / 16 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp T])
  have hq := rpow_le_half hT
  -- the final bound
  have hfin : ∀ z : ℝ, z ≤ (6 + 9 * slopeBound) * T ^ 6 * Real.exp (-T) →
      z ≤ Real.exp (-T ^ (3 / 4 : ℝ)) / 8 := fun z hz => by
    have h₅ : (6 + 9 * slopeBound) * T ^ 6 * Real.exp (-T) ≤ Real.exp (T / 2) / 8 * Real.exp (-T) :=
      mul_le_mul_of_nonneg_right (by linarith) hEp.le
    have h₆ : Real.exp (T / 2) / 8 * Real.exp (-T) = Real.exp (-(T / 2)) / 8 := by
      rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
    have h₇ : Real.exp (-(T / 2)) ≤ Real.exp (-T ^ (3 / 4 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hε : Real.exp (-(y / 2)) * T ≤ Real.exp (-T) := by
    have h₅ : T ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
    calc _ ≤ Real.exp (-(y / 2)) * Real.exp T := mul_le_mul_of_nonneg_left h₅ (Real.exp_pos _).le
      _ = Real.exp (-(y / 2) + T) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hP : 0 ≤ T ^ 6 * Real.exp (-T) := by positivity
  refine ⟨by linarith, by linarith, ?_, hfin _ ?_, hfin _ ?_, ?_⟩
  · -- quiet evolutions
    have h₅ : (4 : ℝ) ≤ Real.exp 2 := by
      have h₆ := Real.add_one_le_exp (1 : ℝ)
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul (by linarith) (by linarith) zero_le_two (Real.exp_pos _).le
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    calc 2 * Real.exp (2 * (Λ + 1)) * (2 * Real.exp (T ^ 3) * η)
        = 4 * Real.exp (2 * (Λ + 1)) * Real.exp (T ^ 3) * η := by ring
      _ ≤ Real.exp 2 * Real.exp (2 * (Λ + 1)) * Real.exp (T ^ 3) * Real.exp (-y) := by gcongr
      _ = Real.exp (2 + 2 * (Λ + 1) + T ^ 3 + -y) := by simp only [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · -- the exact cut
    have h₅ := cutErr_le hΛ hη hη' (by linarith) (T := T) (by linarith) (by linarith)
    have h₆ : 0 ≤ slopeBound * (T ^ 6 * Real.exp (-T)) := mul_nonneg hsB.le hP
    have h₇ : Real.exp (-T) ≤ T ^ 6 * Real.exp (-T) := le_mul_of_one_le_left hEp.le hT6
    calc _ ≤ 6 * Real.exp (-T) := h₅
      _ ≤ 6 * (T ^ 6 * Real.exp (-T)) + 9 * (slopeBound * (T ^ 6 * Real.exp (-T))) := by linarith
      _ = _ := by ring
  · -- Proposition 9
    have h₅ := moveErr_le hε hT6 (Λ := Λ + 1) (by linarith)
    calc _ ≤ 9 * slopeBound * T ^ 6 * Real.exp (-T) := h₅
      _ ≤ 9 * slopeBound * T ^ 6 * Real.exp (-T) + 6 * (T ^ 6 * Real.exp (-T)) := by linarith
      _ = _ := by ring
  · have h₅ : Real.exp (-T ^ (3 / 4 : ℝ)) ≤ 1 / 1250 := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by norm_num) ?_
      calc (1250 : ℝ) = Real.exp (Real.log 1250) := (Real.exp_log (by norm_num)).symm
        _ ≤ _ := Real.exp_le_exp.mpr h₄
    linarith

/-- The number of sites is small compared with the radius of the balls. -/
theorem log_sites_le {r l v : ℕ} {x : ℝ} (hx : x = Real.log r) (hr6 : (10 : ℝ) ^ 6 ≤ r) (hx40 : 40 ≤ x)
    (hxl : 10 ^ 6 * x ^ 2 ≤ r) (hl : (r : ℝ) ≤ 10 ^ 6 * l) (hv : v ≤ 112 * r ^ 2) :
    Real.log (v + 2) ≤ l := by
  have hv' : (v : ℝ) ≤ 112 * r ^ 2 := by exact_mod_cast hv
  have h₁ : (v : ℝ) + 2 ≤ r ^ 3 := by
    have h₂ : (1 : ℝ) ≤ r ^ 2 := one_le_pow₀ (by linarith)
    have h₃ : (114 : ℝ) * r ^ 2 ≤ r * r ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    calc (v : ℝ) + 2 ≤ 114 * r ^ 2 := by linarith
      _ ≤ r * r ^ 2 := h₃
      _ = _ := by ring
  have h₂ : Real.log (v + 2) ≤ 3 * x := by
    refine (Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) v]) h₁).trans ?_
    rw [Real.log_pow, ← hx]
    norm_num
  have h₃ : 3 * x ≤ x ^ 2 := by nlinarith
  have h₄ : (10 : ℝ) ^ 6 * (3 * x) ≤ 10 ^ 6 * l := by linarith
  exact h₂.trans (le_of_mul_le_mul_left h₄ (by norm_num))

/-- **The numbers of a trial.** For `log r ≥ C₀ (1 + b)` and balls of radius `l ≥ r / 10⁶` the time
`T = r^{1/3}` satisfies all conditions, for a boundary of cost `K₁ (1 + b) r`. -/
theorem exists_numbers (ρ₀ : ℕ) {K₁ : ℝ} (hK₁ : 0 ≤ K₁) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {b : ℝ} {r l : ℕ}, 0 ≤ b → C₀ * (1 + b) ≤ Real.log r → 10 ^ 6 ≤ r → r ≤ 10 ^ 6 * l →
      1 + b ≤ Real.log r ∧ ∃ T ε₀ : ℝ, (∀ v : ℕ, v ≤ 112 * r ^ 2 → LineScale (lineConst ρ₀) b T 0 l v) ∧
        4 * (K₁ * (1 + b) * r + 1) ≤ Real.cosh T ∧ ε₀ * T ≤ 1 / 2 ∧
        2 * Real.exp (2 * (K₁ * (1 + b) * r + 1)) *
          (2 * Real.exp r * Real.exp (-(lineRate ρ₀ * l * Real.log l))) ≤ ε₀ ∧
        cutErr (K₁ * (1 + b) * r) T (Real.exp (-(lineRate ρ₀ * l * Real.log l))) ≤
          Real.exp (-(r : ℝ) ^ (1 / 4 : ℝ)) / 8 ∧
        cutMoveErr ε₀ (K₁ * (1 + b) * r + 1) T ≤ Real.exp (-(r : ℝ) ^ (1 / 4 : ℝ)) / 8 ∧
        Real.exp (-(r : ℝ) ^ (1 / 4 : ℝ)) / 8 ≤ 1 / 10000 := by
  have hc₁ := lineRate_pos ρ₀
  have hc₁' : lineRate ρ₀ ≤ 1 := by
    rw [lineRate, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ ρ₀ := Nat.cast_nonneg _
    linarith
  have hC₁ := lineConst_pos ρ₀
  set c := lineRate ρ₀ / (2 * 10 ^ 6) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [hc, div_le_one (by positivity)]; linarith
  obtain ⟨T₀, hT₀⟩ := exists_large_time 0 (8 * (6 + 9 * slopeBound))
  have p₁ : 0 ≤ 16 / c := by positivity
  have p₂ : 0 ≤ 16 * (K₁ + 1) / c := by positivity
  have p₃ := abs_nonneg T₀
  refine ⟨1 + 40 + 16 / c + 2 * lineConst ρ₀ + 16 * (K₁ + 1) / c + 3 * |T₀|, by linarith, ?_⟩
  intro b r l hb hlog hr6 hl₁
  set x := Real.log r with hx
  -- the consequences of the condition on the logarithm
  have use : ∀ {u : ℝ}, u ≤ 1 + 40 + 16 / c + 2 * lineConst ρ₀ + 16 * (K₁ + 1) / c + 3 * |T₀| →
      u * (1 + b) ≤ x := fun hu => (mul_le_mul_of_nonneg_right hu (by linarith)).trans hlog
  have use' : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 + 40 + 16 / c + 2 * lineConst ρ₀ + 16 * (K₁ + 1) / c + 3 * |T₀| →
      u ≤ x := fun h0 hu => (le_mul_of_one_le_right h0 (by linarith)).trans (use hu)
  have hx40 : 40 ≤ x := use' (by norm_num) (by linarith)
  have hxc : 16 / c ≤ x := use' p₁ (by linarith)
  have hr6' : (10 : ℝ) ^ 6 ≤ r := by exact_mod_cast hr6
  have hr0 : (0 : ℝ) < r := by linarith
  have hxr : x ≤ r := Real.log_le_self hr0.le
  -- the time
  set T := (r : ℝ) ^ (1 / 3 : ℝ) with hT
  have hT3 : T ^ 3 = r := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
  have hT34 : T ^ (3 / 4 : ℝ) = (r : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hT, ← Real.rpow_mul hr0.le]; norm_num
  have hTx : T₀ ≤ T := by
    have h₁ : T = Real.exp (x / 3) := by
      rw [hT, Real.rpow_def_of_pos hr0]; congr 1; ring
    have h₂ : 3 * |T₀| ≤ x := use' (by linarith) (by linarith)
    rw [h₁]
    linarith [Real.add_one_le_exp (x / 3), le_abs_self T₀]
  obtain ⟨hT16, -, hTlog, hTexp, hT1250⟩ := hT₀ T hTx
  rw [hT3, ← hx] at hTlog
  have hTr : T ≤ r := by rw [← hT3]; exact le_self_pow₀ (by linarith) three_ne_zero
  -- the radius of the balls
  have hl₁' : (r : ℝ) ≤ 10 ^ 6 * l := by exact_mod_cast hl₁
  have hl0 : (0 : ℝ) < l := by linarith
  have hlogl : x / 2 ≤ Real.log l := by
    have h₁ : x ≤ Real.log (10 ^ 6) + Real.log l := by
      rw [← Real.log_mul (by positivity) hl0.ne']
      exact Real.log_le_log hr0 hl₁'
    have h₂ : Real.log (10 ^ 6) ≤ 20 := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      calc (10 : ℝ) ^ 6 ≤ 2 ^ 20 := by norm_num
        _ ≤ Real.exp 1 ^ 20 := pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) 20
        _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  set y := c * (r * x) with hy
  have hηy : Real.exp (-(lineRate ρ₀ * l * Real.log l)) ≤ Real.exp (-y) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have h₁ : (r : ℝ) / 10 ^ 6 ≤ l := by rw [div_le_iff₀ (by positivity)]; linarith
    calc y = lineRate ρ₀ * (r / 10 ^ 6) * (x / 2) := by rw [hy, hc]; ring
      _ ≤ lineRate ρ₀ * l * Real.log l :=
          mul_le_mul (mul_le_mul_of_nonneg_left h₁ hc₁.le) hlogl (by linarith) (by positivity)
  -- the cost of the boundary
  set Λ := K₁ * (1 + b) * r with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hyr : (1 : ℝ) ≤ (1 + b) * r := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hΛ' : Λ + 1 ≤ y / 16 := by
    have h₁ : 16 * (K₁ + 1) / c * (1 + b) ≤ x := use (by linarith)
    have h₂ : (K₁ + 1) * (1 + b) ≤ c * x / 16 := by
      rw [le_div_iff₀ (by norm_num)]
      calc (K₁ + 1) * (1 + b) * 16 = c * (16 * (K₁ + 1) / c * (1 + b)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hc0.le
    calc Λ + 1 ≤ (K₁ + 1) * (1 + b) * r := by rw [hΛ]; linarith
      _ ≤ c * x / 16 * r := mul_le_mul_of_nonneg_right h₂ hr0.le
      _ = y / 16 := by rw [hy]; ring
  have hy16 : 16 * T ^ 3 ≤ y := by
    have h₁ : 16 ≤ c * x := by rw [div_le_iff₀ hc0] at hxc; linarith
    rw [hT3, hy]
    calc 16 * (r : ℝ) ≤ c * x * r := mul_le_mul_of_nonneg_right h₁ hr0.le
      _ = _ := by ring
  have hy6 : y ≤ T ^ 6 := by
    have h₁ : T ^ 6 = r * r := by rw [← hT3]; ring
    rw [h₁, hy]
    calc c * (r * x) ≤ 1 * (r * r) :=
          mul_le_mul hc1 (mul_le_mul_of_nonneg_left hxr hr0.le) (by positivity) zero_le_one
      _ = _ := one_mul _
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := errors_le hT16 hy16 hy6 hTexp hT1250 hΛ0 hΛ' (Real.exp_pos _).le hηy
  rw [hT3] at e₃
  rw [hT34] at e₄ e₅ e₆
  have hbx : 1 + b ≤ x := by
    have := use (u := 1) (by linarith)
    linarith
  refine ⟨hbx, T, Real.exp (-(y / 2)), fun v hv => ⟨by linarith, le_rfl, ?_, ?_, ?_⟩, e₁, e₂, e₃, e₄, e₅, e₆⟩
  · have h₁ : lineConst ρ₀ * (1 + b) ≤ x := use (by linarith)
    have h₂ : lineConst ρ₀ * (1 + b) * T ≤ x * T := mul_le_mul_of_nonneg_right h₁ (by linarith)
    have h₃ : 10 ^ 6 * (x ^ 2 * T ^ 2) ≤ 10 ^ 6 * l := by
      calc 10 ^ 6 * (x ^ 2 * T ^ 2) = 10 ^ 6 * x ^ 2 * T ^ 2 := by ring
        _ ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right hTlog (sq_nonneg _)
        _ = r := by rw [← hT3]; ring
        _ ≤ _ := hl₁'
    calc _ ≤ (x * T) ^ 2 := pow_le_pow_left₀
          (mul_nonneg (mul_nonneg hC₁.le (by linarith)) (by linarith)) h₂ 2
      _ = x ^ 2 * T ^ 2 := by ring
      _ ≤ l := le_of_mul_le_mul_left h₃ (by positivity)
  · have h₁ : 2 * lineConst ρ₀ ≤ x := use' (by linarith) (by linarith)
    linarith
  · exact log_sites_le rfl hr6' hx40 (hTlog.trans hTr) hl₁' hv

end Numbers

end FirstSquare
end GibbsDepth
