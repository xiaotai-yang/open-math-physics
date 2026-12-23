import GibbsDepth.FastAmplitudes
import GibbsDepth.FastUpdates
import GibbsDepth.SparseCalculus
import GibbsDepth.SlackStatement
import GibbsDepth.SerialUpdate
import GibbsDepth.ParallelUpdate
import GibbsDepth.ExecStatement

/-!
# Global updates on small tori

The two regimes of Theorem 1 with power slack in which the torus has no room for local updates
(`SlackStatement.lean`). The budget is `E ≤ L ^ (2 - κ)`, and `L ≤ E`.

* `smallAbove_of_inputs` (`SmallAbove`, regime T2a): above the temperature threshold and for
  `L ≤ C₀ E / log (2 + E)` the depth is of the order `E / log (2 + E)`.
* `smallBelow_of_inputs` (`SmallBelow`, regime T3a): below the threshold, at the budget `E = L ^ (2 - κ)`,
  the depth is double exponential in `(1 + β J)³`.
* `slack_depth_of_inputs`: Theorem 1 with power slack for all tori, from five statements that are hypotheses.

**The proof.** The change of scale gives an exact resolution of the amplitude through a length `ℓ`, a small
power of `E`, into branches `gprod ws * gprod us |w⟩` with weak gates `ws` and exact circuits `us`.
1. The letters of `w` become one more layer of `us` (`letterLayer`). With the thermal corrections of the
   lengths in `(ℓ, N]`, `N = O(E / log E)`, the vector is then `gprod us * M |0⟩`, where `M` is the product
   of all weak gates, conjugated by `us` (`gateVec_letters`, `exists_circuit_of_zero`).
2. `M` is one path sum on the whole torus (`TorusExpansions`, `TorusSum`), and `‖M - 1‖ ≤ 1 / 4`.
3. One global update prepares the direction of `M |0⟩` from the word of zeros. Above the threshold it runs in
   parallel: the executor gives a program, and `exists_parallel_preparation` turns it into a circuit of depth
   `O(L)` (`exists_parallel_of_sum`). Below the threshold it runs in series, with a depth polynomial in `E`
   and in the depth `F` of the exact synthesis at the start length (`exists_serial_of_sum`).
4. The circuit `us` is applied at the end, and `exactEnsemble_of_torus` gives the exact ensemble of the Gibbs
   state.

**The exponents.** From `E ≤ L ^ (2 - κ)` one gets `L ≥ E ^ (1/2 + κ/4)`, the slack that the executor needs,
and `L² ≥ E ^ (1 + κ/2)`. So the keys and the touched sites fill only a small fraction of the torus, and the
errors `e^{-c L²}` of the selection are below `e^{-5 E}`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open LengthSteps WordPhase LocalUpdates

namespace SmallTorus

/-! ### The letters of the word as one more layer of the frame -/

section Letters
variable {L q : ℕ} [NeZero L] [NeZero q]

/-- The one-site gate at `x` that maps the letter `0` to the letter `w x`. -/
def letterGate (w : Word (Site L) q) (x : Site L) : Gate (Site L) q :=
  Gate.ofUnitary {x} (productOp fun y => if y = x then siteShift (w x) else 1)
    (LocalStability.supportedOn_productOp fun y hy => if_neg (by simpa using hy))
    (productOp_mem_unitary fun y => by
      split_ifs
      · exact siteShift_mem_unitary _
      · exact one_mem _)

/-- One layer of one-site gates that maps the word of zeros to `w`. -/
def letterLayer (w : Word (Site L) q) : List (Gate (Site L) q) :=
  (univ : Finset (Site L)).toList.map (letterGate w)

omit [NeZero q] in
theorem gprod_letterLayer (w : Word (Site L) q) :
    gprod (letterLayer w) = productOp fun x => siteShift (w x) := by
  have h := BlockEnsemble.prod_site_ops (fun x => siteShift (w x)) (univ : Finset (Site L)).toList
    (nodup_toList _)
  simp only [mem_toList, mem_univ, if_true] at h
  rw [gprod, letterLayer, List.map_map]
  exact h

theorem gprod_letterLayer_mulVec (w : Word (Site L) q) :
    gprod (letterLayer w) *ᵥ Pi.single 0 1 = Pi.single w 1 := by
  rw [gprod_letterLayer]
  ext i
  rw [mulVec_single_one, col_apply, productOp_apply]
  simp only [siteShift, of_apply, Pi.zero_apply, zero_add]
  rw [Pi.single_apply]
  by_cases h : i = w
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨x, hx⟩ : ∃ x, i x ≠ w x := by
      by_contra h'; push Not at h'; exact h (funext h')
    exact prod_eq_zero (mem_univ x) (if_neg hx)

omit [NeZero q] in
theorem mem_letterLayer {w : Word (Site L) q} {g : Gate (Site L) q} (hg : g ∈ letterLayer w) :
    g.IsUnitary ∧ DepthOn g.supp 1 g.op ∧ ∀ r, DiamLE g.supp r := by
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hg
  have h : (letterGate w x).IsUnitary := Gate.isUnitary_ofUnitary ..
  refine ⟨h, .gate (.inl ⟨x, rfl⟩) subset_rfl (letterGate w x).supp_op h, fun r y hy z hz => ?_⟩
  rw [mem_singleton.mp hy, mem_singleton.mp hz, CircAux.dist_self]
  exact Nat.zero_le r

omit [NeZero q] in
theorem disjointLayer_letterLayer (w : Word (Site L) q) : DisjointLayer (letterLayer w) := by
  rw [DisjointLayer, letterLayer, List.pairwise_map]
  exact (nodup_toList _).imp fun h => disjoint_singleton.mpr h

omit [NeZero q] in
/-- A branch with the letters of its word as one more layer of the frame. -/
theorem _root_.GibbsDepth.CircuitBranch.letters {k r D : ℕ} {η : ℝ} {W : Gate (Site L) q → Prop}
    {ws us : List (List (Gate (Site L) q))} (h : CircuitBranch k r η D W ws us) (w : Word (Site L) q) :
    CircuitBranch (k + 1) r η (D + 1) W ws (us ++ [letterLayer w]) := by
  have hf : (us ++ [letterLayer w]).flatten = us.flatten ++ letterLayer w := by simp
  refine ⟨h.weak.mono (Nat.le_succ k) le_rfl, h.size, h.data, ⟨?_, fun l hl => ?_⟩, fun g hg => ?_, ?_⟩
  · rw [List.length_append, List.length_singleton]
    exact Nat.succ_le_succ h.frame.1
  · rcases List.mem_append.mp hl with hl | hl
    · exact h.frame.2 l hl
    · rw [List.mem_singleton.mp hl]
      exact ⟨disjointLayer_letterLayer w, fun g hg => (mem_letterLayer hg).2.2 r⟩
  · rw [hf] at hg
    exact (List.mem_append.mp hg).elim (h.unitary g) fun hg => (mem_letterLayer hg).1
  · rw [hf, gprod_append, gprod_letterLayer]
    exact ((depthOn_univ.mpr h.depth).mul (depthOn_productOp fun x => siteShift_mem_unitary _)).hasDepth

/-- In the frame of the letters the word of a branch is the word of zeros. -/
theorem gateVec_letters (us l : List (Gate (Site L) q)) (w : Word (Site L) q) :
    gateVec w (l.map (Gate.conj us)) =
      gprod (letterLayer w) *ᵥ gateVec 0 (l.map (Gate.conj (us ++ letterLayer w))) := by
  have hu : gprod (letterLayer w) ∈ unitary (Op (Site L) q) :=
    gprod_mem_unitary fun g hg => (mem_letterLayer hg).1
  have e : gprod (l.map (Gate.conj us)) *ᵥ Pi.single w 1 =
      gprod (letterLayer w) *ᵥ (gprod (l.map (Gate.conj (us ++ letterLayer w))) *ᵥ Pi.single 0 1) := by
    rw [← gprod_letterLayer_mulVec w, mulVec_mulVec, mulVec_mulVec, gprod_map_conj, gprod_map_conj,
      ginv_append, gprod_append]
    simp only [Matrix.mul_assoc, gprod_mul_ginv_mul]
  rw [gateVec, e, normalize, vnorm_unitary_mulVec hu, ← mulVec_smul]
  rfl

/-- **The frame comes last.** A circuit that prepares the direction of `M |0⟩`, with the product `M` of the
conjugated weak gates, gives a circuit for the vector of the branch. -/
theorem exists_circuit_of_zero {D D' : ℕ} {ε : ℝ} {us l : List (Gate (Site L) q)}
    (hus : ∀ g ∈ us, g.IsUnitary) (hD : HasDepth D' (gprod us)) (w : Word (Site L) q) {V : Op (Site L) q}
    {θ : ℂ} (hV : HasDepth D V) (hθ : ‖θ‖ = 1)
    (h : vnorm (V *ᵥ Pi.single 0 1 - θ • gateVec 0 (l.map (Gate.conj (us ++ letterLayer w)))) ≤ ε) :
    ∃ U : Op (Site L) q, HasDepth (D + 2 + D') U ∧ ∃ θ : ℂ, ‖θ‖ = 1 ∧
      vnorm (U *ᵥ Pi.single w 1 - θ • gateVec w (l ++ us)) ≤ ε := by
  have hu : gprod (letterLayer w) ∈ unitary (Op (Site L) q) :=
    gprod_mem_unitary fun g hg => (mem_letterLayer hg).1
  have hd : DepthOn univ 1 (gprod (letterLayer w)) := by
    rw [gprod_letterLayer]; exact depthOn_productOp fun x => siteShift_mem_unitary _
  refine FastUpdates.exists_circuit_of_prepares hus hD
    ⟨gprod (letterLayer w) * V * (gprod (letterLayer w))ᴴ, ((hd.mul (depthOn_univ.mpr hV)).mul
      hd.conjTranspose).mono_depth (by omega), θ, hθ, ?_⟩
  have e : (gprod (letterLayer w))ᴴ *ᵥ Pi.single w 1 = Pi.single 0 1 := by
    rw [← gprod_letterLayer_mulVec w, mulVec_mulVec, ← star_eq_conjTranspose, (Unitary.mem_iff.mp hu).1,
      one_mulVec]
  rw [gateVec_letters, ← mulVec_mulVec, e, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub,
    vnorm_unitary_mulVec hu]
  exact h

end Letters

/-! ### Path sums on the whole torus -/

section Sums
variable {L q b : ℕ} [NeZero L] [NeZero q]

omit [NeZero q] in
/-- A box of side at least `L` is the whole torus. -/
theorem digitBox_eq_univ {a : ℕ} (h : L ≤ q ^ a) (o : Site L) : digitBox q a o = univ := by
  refine eq_univ_of_forall fun x => mem_box.mpr
    ⟨(x.1 - o.1).val, (ZMod.val_lt _).trans_le h, (x.2 - o.2).val, (ZMod.val_lt _).trans_le h, ?_⟩
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_sub_cancel, add_sub_cancel]

/-- A path sum with small circuits has coefficients of modulus at most one, and its operations are
contractions. -/
theorem bounded_of_small {X : PathSum (Rec b q) (Site L) q} {T S : ℕ} {Q : Finset (Site L)}
    {loc : Word (Fin b) q → Site L} (h : X.Small T S Q loc) : X.Bounded := by
  have hdiag : ∀ {B : Type} [Fintype B] [DecidableEq B] {f : Word B q → ℂ} {d w : ℕ},
      HasBlock d w 1 (diagonal f) → ∀ i, ‖f i‖ ≤ 1 := fun h i => by
    have h1 := h.norm_le
    rw [Matrix.l2_opNorm_diagonal] at h1
    exact (norm_le_pi_norm _ i).trans h1
  refine ⟨fun r => hdiag h.ini (ofLex r), fun r s => hdiag h.nxt (Sum.elim (ofLex r) (ofLex s)),
    fun r => hdiag h.fin (ofLex r), fun r => ?_⟩
  obtain ⟨A, h1, h2⟩ := h.op (loc (ofLex r))
  have h3 := h2 (ofLex r) rfl
  rw [toLex_ofLex] at h3
  rw [h3]
  exact (norm_embed_le _).trans ((norm_le_norm_choice A _).trans h1.norm_le)

/-- **The sum over all nonempty paths is small.** -/
theorem norm_run_sub_one_le {X : PathSum (Rec b q) (Site L) q} (h : X.Bounded) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (h1 : ζ * (q : ℝ) ^ b ≤ 1 / 8) (m : ℕ) : ‖X.run (fun _ => 0) 1 1 ζ m - 1‖ ≤ 1 / 7 := by
  have hcard : ((Fintype.card (Rec b q) : ℕ) : ℝ) = (q : ℝ) ^ b := by
    rw [Fintype.card_lex, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  have hx : 0 ≤ ζ * (Fintype.card (Rec b q) : ℝ) := by positivity
  have h2 := h.norm_weight_le (W := X.sepWord (fun _ => 0) 1 1)
    (h.norm_sepWord_le (fun _ => 0) 1 GateCalculus.norm_one_le) hζ
  rw [PathSum.run, sum_range_succ']
  have e : (ζ : ℂ) ^ 0 • X.sepPart (fun _ => 0) 1 1 0 = 1 := by
    simp [PathSum.sepPart, PathSum.sepWord, PathSum.word]
  rw [e, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun n _ => h2 (n + 1)).trans ?_)
  rw [hcard] at hx ⊢
  calc ∑ n ∈ range m, (ζ * (q : ℝ) ^ b) ^ (n + 1) ≤ ∑ n ∈ range m, (1 / 8 : ℝ) * (1 / 8) ^ n :=
        sum_le_sum fun n _ => by rw [← pow_succ']; exact pow_le_pow_left₀ hx h1 _
    _ = 1 / 8 * ∑ n ∈ range m, (1 / 8 : ℝ) ^ n := (mul_sum _ _ _).symm
    _ ≤ 1 / 8 * (1 / (1 - 1 / 8)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [one_div (1 - (1 / 8 : ℝ)),
          ← tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
          fun n _ => by positivity
    _ = 1 / 7 := by norm_num

end Sums

/-! ### The parallel update of a path sum -/

section Updates
variable {L q : ℕ} [NeZero L] [NeZero q]

/-- **An operator given by a path sum on the whole torus**, up to the error `e^{-8 E}`. This is the
conclusion of `TorusExpansions`: at most `m ≤ E` records of `b ≤ C₂ log E` digits, small circuits of depth at
most `F E ^ κ`, and radii and numbers of blanks at most `E ^ κ`. -/
def TorusSum (κ C₂ E : ℝ) (F : ℕ) (M : Op (Site L) q) : Prop :=
  ∃ (a b T S m : ℕ) (px py : Fin a → Fin b) (ζ : ℝ) (X : PathSum (Rec b q) (Site L) q),
    L ≤ q ^ a ∧ q ^ a ≤ q * L ∧ (T : ℝ) ≤ F * E ^ κ ∧ (S : ℝ) ≤ E ^ κ ∧ (b : ℝ) ≤ C₂ * Real.log E ∧
    (m : ℝ) ≤ E ∧ 0 ≤ ζ ∧ ζ * (q : ℝ) ^ b ≤ (E ^ 4)⁻¹ ∧
    X.Small T S (digitBox q a 0) (readSite 0 px py) ∧
    ‖X.run (fun _ => 0) 1 1 ζ m - M‖ ≤ Real.exp (-(8 * E))

/-- The vector `M |0⟩` is close to the one of the path sum, and it has a norm of at least `3 / 4`. -/
theorem vnorm_target {b m : ℕ} {X : PathSum (Rec b q) (Site L) q} (hX : X.Bounded) {ζ E : ℝ} (hζ : 0 ≤ ζ)
    (hE : 2 ≤ E) (h1 : ζ * (q : ℝ) ^ b ≤ (E ^ 4)⁻¹) {M : Op (Site L) q}
    (hM : ‖X.run (fun _ => 0) 1 1 ζ m - M‖ ≤ Real.exp (-(8 * E))) :
    vnorm (X.run (fun _ => 0) 1 1 ζ m *ᵥ Pi.single 0 1 - M *ᵥ Pi.single 0 1) ≤ Real.exp (-(8 * E)) ∧
      3 / 4 ≤ vnorm (M *ᵥ Pi.single 0 1) := by
  have hE4 : (E ^ 4)⁻¹ ≤ 1 / 8 := by
    rw [one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (8 : ℝ) ≤ 2 ^ 4 := by norm_num
      _ ≤ E ^ 4 := pow_le_pow_left₀ zero_le_two hE 4
  have h2 := norm_run_sub_one_le hX hζ (h1.trans hE4) m
  have hs : vnorm (Pi.single 0 1 : Word (Site L) q → ℂ) = 1 := vnorm_single 0
  have h3 : vnorm (X.run (fun _ => 0) 1 1 ζ m *ᵥ Pi.single 0 1 - M *ᵥ Pi.single 0 1) ≤
      Real.exp (-(8 * E)) := by
    rw [← sub_mulVec]
    refine (vnorm_mulVec_le _ _).trans ?_
    rw [hs, mul_one]
    exact hM
  refine ⟨h3, ?_⟩
  have h4 : vnorm (X.run (fun _ => 0) 1 1 ζ m *ᵥ Pi.single 0 1 - Pi.single 0 1) ≤ 1 / 7 := by
    have h := vnorm_mulVec_le (X.run (fun _ => 0) 1 1 ζ m - 1) (Pi.single 0 1 : Word (Site L) q → ℂ)
    rw [sub_mulVec, one_mulVec, hs, mul_one] at h
    exact h.trans h2
  have h5 : Real.exp (-(8 * E)) ≤ 1 / 14 := by
    have h6 := Real.add_one_le_exp (8 * E)
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have h7 := vnorm_sub_le_add (Pi.single 0 1) (X.run (fun _ => 0) 1 1 ζ m *ᵥ Pi.single 0 1)
    (M *ᵥ Pi.single 0 1)
  rw [vnorm_sub_comm (Pi.single 0 1) (X.run (fun _ => 0) 1 1 ζ m *ᵥ Pi.single 0 1)] at h7
  have h8 := vnorm_add_le (Pi.single 0 1 - M *ᵥ Pi.single 0 1) (M *ᵥ Pi.single 0 1)
  rw [sub_add_cancel, hs] at h8
  linarith

/-- Without separators and epochs, the input of the executor is the plain sum over the paths. -/
theorem run_exec {b : ℕ} (X : PathSum (Rec b q) (Site L) q) (ζ : ℝ) (m : ℕ) :
    X.run (fun r => digitNum (lead (Nat.zero_le b) r)) (q ^ 0) (letterProj ∅ 0) ζ m =
      X.run (fun _ => 0) 1 1 ζ m := by
  have e1 : (fun r : Rec b q => digitNum (lead (Nat.zero_le b) r)) = fun _ => 0 := by
    funext r; simp [digitNum]
  have e2 : (letterProj ∅ 0 : Op (Site L) q) = 1 := by
    rw [letterProj, ← diagonal_one]
    congr 1
    funext i
    exact if_pos fun x hx => absurd hx (notMem_empty x)
  rw [e1, e2, pow_zero]

end Updates

/-- Large budgets are above any constant, also after a power. -/
theorem exists_le_rpow (M : ℝ) {s : ℝ} (hs : 0 < s) : ∃ E₀ : ℝ, 1 ≤ E₀ ∧ ∀ E : ℝ, E₀ ≤ E → M ≤ E ^ s := by
  obtain ⟨E₀, h⟩ := Filter.eventually_atTop.mp ((tendsto_rpow_atTop hs).eventually_ge_atTop M)
  exact ⟨max E₀ 1, le_max_right _ _, fun E hE => h E ((le_max_left _ _).trans hE)⟩

/-- **The parallel update of a path sum** (regime T2a). For the slack `κ` of the budget, `E ≤ L ^ (2 - κ)`,
there is an exponent `κ'` for the overheads such that every operator `M` that is given by a path sum as in
`TorusSum`, with circuits of depth at most `E ^ κ'`, has a circuit of depth `C L` that prepares the direction
of `M |0⟩`. The program comes from the executor, and `exists_parallel_preparation` turns it into a circuit. -/
theorem exists_parallel_of_sum {q : ℕ} [NeZero q] (hq : 2 ≤ q) (hX : ExecTheorem q) {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) : ∃ κ' : ℝ, 0 < κ' ∧ ∀ C₂ : ℝ, ∃ (C : ℕ) (E₁ : ℝ), ∀ (L : ℕ) [NeZero L] (E : ℝ)
      (M : Op (Site L) q), E₁ ≤ E → E ≤ (L : ℝ) ^ (2 - κ) → (L : ℝ) ≤ E → TorusSum κ' C₂ E 1 M →
      ∃ (V : Op (Site L) q) (θ : ℂ), HasDepth (C * L) V ∧ ‖θ‖ = 1 ∧
        vnorm (V *ᵥ Pi.single 0 1 - θ • normalize (M *ᵥ Pi.single 0 1)) ≤ Real.exp (-(4 * E)) := by
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁, κ₁ = κ / 4 := ⟨_, rfl⟩
  have hκ₁0 : 0 < κ₁ := by linarith
  obtain ⟨κ₀, n₀, hκ₀, hX⟩ := hX κ₁ hκ₁0 (by linarith)
  obtain ⟨α, κp, Cp, hα, hκp, hpar⟩ := exists_parallel_preparation q hq
  refine ⟨min κ₀ (κ₁ / (n₀ + 1)), lt_min hκ₀ (by positivity), fun C₂ => ?_⟩
  obtain ⟨C, E₀, hX⟩ := hX C₂ 9 κp hκp
  obtain ⟨E₂, hE₂, h2⟩ := exists_le_rpow (max (8 * C) 2) (half_pos hκ₁0)
  obtain ⟨E₃, hE₃, h3⟩ := exists_le_rpow (max (C * 2 ^ n₀ / α) (5 / κp)) hκ₁0
  refine ⟨Cp * ((4 * C * C + 1) * 6), max (max E₀ E₂) (max E₃ (max (q + 4) (3 * Cp))), ?_⟩
  intro L _ E M hE hEL hLE ⟨a, b, T, S, m, px, py, ζ, X, ha, ha', hT, hS, hb, hm, hζ, hζ1, hXs, hM⟩
  simp only [max_le_iff] at hE
  obtain ⟨⟨hE0, hE2⟩, hE3, hEq, hECp⟩ := hE
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hE4 : 4 ≤ E := by linarith
  have hE1 : 1 ≤ E := by linarith
  have hEp : 0 < E := by linarith
  have h2 := h2 E hE2
  have h3 := h3 E hE3
  rw [max_le_iff] at h2 h3
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  -- the side of the torus
  have hside : E ^ (1 / 2 + κ₁) ≤ L := by
    calc E ^ (1 / 2 + κ₁) ≤ ((L : ℝ) ^ (2 - κ)) ^ (1 / 2 + κ₁) := Real.rpow_le_rpow hEp.le hEL (by linarith)
      _ = (L : ℝ) ^ ((2 - κ) * (1 / 2 + κ₁)) := by rw [← Real.rpow_mul (by linarith)]
      _ ≤ (L : ℝ) ^ (1 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
          rw [hκ₁]
          linarith [mul_nonneg hκ.le hκ.le]
      _ = L := Real.rpow_one _
  have hmin : min (q ^ a) L = L := min_eq_right ha
  -- the program of the executor
  have hκ' : min κ₀ (κ₁ / (n₀ + 1)) ≤ κ₀ := min_le_left _ _
  have hprog := hX L E ζ a b 0 m T S 0 X px py (Nat.zero_le b) ∅ 0 hE0 (by rw [hmin]; exact hside)
    (by
      have h4 : ((q ^ a : ℕ) : ℝ) ≤ q * L := by exact_mod_cast ha'
      calc ((q ^ a : ℕ) : ℝ) ≤ q * L := h4
        _ ≤ E * E := mul_le_mul (by linarith) hLE (by linarith) hEp.le
        _ = E ^ 2 := (sq E).symm)
    (by
      rw [Nat.cast_one, one_mul] at hT
      exact hT.trans (Real.rpow_le_rpow_of_exponent_le hE1 hκ'))
    (hS.trans (Real.rpow_le_rpow_of_exponent_le hE1 hκ')) hb hm hζ hζ1 (empty_subset _) hXs
  obtain ⟨s, hs⟩ : ∃ s, s = ⌈E ^ (1 / 2 + κ₁ / 2)⌉₊ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = ⌈E ^ (κ₁ / 4)⌉₊ := ⟨_, rfl⟩
  rw [hmin, run_exec, ← hs, ← hd] at hprog
  obtain ⟨P, α', hα1, hα2, hPe, hPs⟩ := hprog
  replace hPs := hPs rfl
  -- the side of the regions and the depth of the free circuits
  have hceil : ∀ {t : ℝ}, 0 ≤ t → ((⌈E ^ t⌉₊ : ℕ) : ℝ) ≤ 2 * E ^ t := fun {t} ht => by
    have h4 := Real.one_le_rpow hE1 ht
    linarith [Nat.ceil_lt_add_one (show 0 ≤ E ^ t by linarith)]
  have hs2 : (s : ℝ) ≤ 2 * E ^ (1 / 2 + κ₁ / 2) := hs ▸ hceil (by linarith)
  have hd2 : (d : ℝ) ≤ 2 * E ^ (κ₁ / 4) := hd ▸ hceil (by linarith)
  have hs0 : 0 < s := hs ▸ Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hEp _)
  have hu := Real.rpow_pos_of_pos hEp (1 / 2 + κ₁ / 2)
  have hsL : E ^ (κ₁ / 2) * E ^ (1 / 2 + κ₁ / 2) ≤ L := by
    rw [← Real.rpow_add hEp, show κ₁ / 2 + (1 / 2 + κ₁ / 2) = 1 / 2 + κ₁ by ring]
    exact hside
  have hsC : C * s ≤ L / 4 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h4 : ((C * s * 4 : ℕ) : ℝ) ≤ L := by
      push_cast
      calc (C : ℝ) * s * 4 ≤ C * (2 * E ^ (1 / 2 + κ₁ / 2)) * 4 := by gcongr
        _ = 8 * C * E ^ (1 / 2 + κ₁ / 2) := by ring
        _ ≤ E ^ (κ₁ / 2) * E ^ (1 / 2 + κ₁ / 2) := mul_le_mul_of_nonneg_right h2.1 hu.le
        _ ≤ L := hsL
    exact_mod_cast h4
  have hsL' : s ≤ L := by
    have h4 : (s : ℝ) ≤ L := hs2.trans ((mul_le_mul_of_nonneg_right h2.2 hu.le).trans hsL)
    exact_mod_cast h4
  have hds : d * s ≤ 4 * L := by
    have h4 : ((d * s : ℕ) : ℝ) ≤ 4 * L := by
      push_cast
      calc (d : ℝ) * s ≤ 2 * E ^ (κ₁ / 4) * (2 * E ^ (1 / 2 + κ₁ / 2)) :=
            mul_le_mul hd2 hs2 (Nat.cast_nonneg _) (by positivity)
        _ = 4 * E ^ (κ₁ / 4 + (1 / 2 + κ₁ / 2)) := by
            rw [Real.rpow_add hEp (κ₁ / 4) (1 / 2 + κ₁ / 2)]; ring
        _ ≤ 4 * E ^ (1 / 2 + κ₁) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hE1 ?_) (by norm_num)
            linarith
        _ ≤ 4 * L := by linarith
    exact_mod_cast h4
  -- the number of touched sites
  have hv1 : 1 ≤ E ^ κ₁ := Real.one_le_rpow hE1 hκ₁0.le
  have hL2 : E * E ^ κ₁ * E ^ κ₁ ≤ (L : ℝ) ^ 2 := by
    calc E * E ^ κ₁ * E ^ κ₁ = (E ^ (1 / 2 + κ₁)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hEp.le, show (1 / 2 + κ₁) * ((2 : ℕ) : ℝ) = 1 + κ₁ + κ₁ by
            push_cast; ring, Real.rpow_add hEp, Real.rpow_add hEp, Real.rpow_one]
      _ ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg hEp.le _) hside 2
  have hSn : ((S : ℝ) + 1) ^ n₀ ≤ 2 ^ n₀ * E ^ κ₁ := by
    have h4 : 1 ≤ E ^ min κ₀ (κ₁ / (n₀ + 1)) := Real.one_le_rpow hE1 (lt_min hκ₀ (by positivity)).le
    calc ((S : ℝ) + 1) ^ n₀ ≤ (2 * E ^ min κ₀ (κ₁ / (n₀ + 1))) ^ n₀ :=
          pow_le_pow_left₀ (by positivity) (by linarith) n₀
      _ = 2 ^ n₀ * E ^ (min κ₀ (κ₁ / (n₀ + 1)) * n₀) := by
          rw [mul_pow, ← Real.rpow_natCast (E ^ _), ← Real.rpow_mul hEp.le]
      _ ≤ 2 ^ n₀ * E ^ κ₁ := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hE1 ?_) (by positivity)
          calc min κ₀ (κ₁ / (n₀ + 1)) * n₀ ≤ κ₁ / (n₀ + 1) * (n₀ + 1) :=
                mul_le_mul (min_le_right _ _) (by linarith) (Nat.cast_nonneg _) (by positivity)
            _ = κ₁ := div_mul_cancel₀ _ (by positivity)
  have htouch : (C : ℝ) * m * (S + 1) ^ n₀ ≤ α * (L : ℝ) ^ 2 := by
    have h4 := h3.1
    rw [div_le_iff₀ hα] at h4
    calc (C : ℝ) * m * (S + 1) ^ n₀ ≤ C * E * (2 ^ n₀ * E ^ κ₁) := by gcongr
      _ = C * 2 ^ n₀ * (E * E ^ κ₁) := by ring
      _ ≤ E ^ κ₁ * α * (E * E ^ κ₁) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = α * (E * E ^ κ₁ * E ^ κ₁) := by ring
      _ ≤ α * (L : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hL2 hα.le
  have hsparse : P.Sparse (L / 4) (α * (L : ℝ) ^ 2) :=
    ⟨fun ρ hρ x hx y hy => (hPs.diam ρ hρ x hx y hy).trans hsC, hPs.comm,
      fun κ' hκ' => (hPs.touched κ' hκ').imp fun A hA => ⟨hA.1.trans htouch, hA.2⟩⟩
  -- the circuit
  obtain ⟨hv, hv34⟩ := vnorm_target (bounded_of_small hXs) hζ (by linarith) hζ1 hM
  have hnear : vnorm ((α' : ℂ) • (P.op *ᵥ Pi.single 0 1) - M *ᵥ Pi.single 0 1) ≤
      Real.exp (-(9 * E)) + Real.exp (-(8 * E)) := by
    refine (vnorm_sub_le_add _ (X.run (fun _ => 0) 1 1 ζ m *ᵥ Pi.single 0 1) _).trans (add_le_add ?_ hv)
    rw [← smul_mulVec, ← sub_mulVec]
    refine (vnorm_mulVec_le _ _).trans ?_
    rw [vnorm_single, mul_one]
    exact hPe
  have hα5 : α' ≤ 5 / 4 := by
    have h4 : E⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) hE4
    linarith
  obtain ⟨V, θ, hV, hθ, hVe⟩ := hpar P (M *ᵥ Pi.single 0 1) hs0 hsL' (ParallelUpdate.regions_le C hs0 hsL')
    hsparse (Nat.floor_le (by positivity)) (by linarith) hα5 hv34 hnear
  refine ⟨V, θ, ((depthOn_univ.mpr hV).mono_depth ?_).hasDepth, hθ, hVe.trans ?_⟩
  · -- the depth
    have h4 : L + 1 + d * s ≤ 6 * L := by
      have := NeZero.one_le (n := L)
      omega
    calc Cp * ((4 * C * C + 1) * (L + 1 + d * s)) ≤ Cp * ((4 * C * C + 1) * (6 * L)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)
      _ = _ := by ring
  · -- the error
    have h4 : 5 * E ≤ κp * (L : ℝ) ^ 2 := by
      have h5 := h3.2
      rw [div_le_iff₀ hκp] at h5
      have h6 : E * E ^ κ₁ ≤ E * E ^ κ₁ * E ^ κ₁ := le_mul_of_one_le_right (by positivity) hv1
      calc 5 * E ≤ E ^ κ₁ * κp * E := mul_le_mul_of_nonneg_right h5 hEp.le
        _ = κp * (E * E ^ κ₁) := by ring
        _ ≤ κp * (L : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (h6.trans hL2) hκp.le
    have h7 : Real.exp (-(κp * (L : ℝ) ^ 2)) ≤ Real.exp (-(5 * E)) := Real.exp_le_exp.mpr (by linarith)
    have h8 : Real.exp (-(9 * E)) ≤ Real.exp (-(5 * E)) := Real.exp_le_exp.mpr (by linarith)
    have h9 : Real.exp (-(8 * E)) ≤ Real.exp (-(5 * E)) := Real.exp_le_exp.mpr (by linarith)
    have hCp : (0 : ℝ) ≤ Cp := Nat.cast_nonneg _
    calc (Cp : ℝ) * Real.exp (-(κp * (L : ℝ) ^ 2)) + Cp * (Real.exp (-(9 * E)) + Real.exp (-(8 * E)))
        ≤ Cp * Real.exp (-(5 * E)) + Cp * (Real.exp (-(5 * E)) + Real.exp (-(5 * E))) := by gcongr
      _ = 3 * Cp * Real.exp (-(5 * E)) := by ring
      _ ≤ Real.exp E * Real.exp (-(5 * E)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          linarith [Real.add_one_le_exp E]
      _ = Real.exp (-(4 * E)) := by rw [← Real.exp_add]; ring_nf

/-! ### From the updates to the Gibbs state -/

/-- **The exact ensemble from one global update per branch.** Let the amplitude through the length `ℓ` have a
resolution with circuits, with the factor `F` in the depth. For every branch, with the letters of its word as
one more layer of the frame, let a circuit of depth `D` prepare the direction of `M |0⟩` up to the error
`e^{-4 E}`, where `M` is the product of the thermal corrections with lengths in `(ℓ, N]` and of the weak
gates, conjugated by the frame. Then the Gibbs state has an exact ensemble of depth `D + F ℓ ^ p + 3`. -/
theorem exactEnsemble_of_torus {L q r₀ k K C₁ p ℓ N F D : ℕ} [NeZero L] [NeZero q] {J β E c c₁ : ℝ}
    (H : Interaction L q r₀ J) (hβ : 0 ≤ β) {G : Scales L r₀} (hF : Facts C₁ c₁ G (scaled H hβ))
    (hc₁ : 0 < c₁) (hℓ2 : 2 ≤ ℓ) (hF1 : 1 ≤ F) (hℓN : ℓ ≤ N) (hN0 : 1 ≤ N) (hE0 : 0 ≤ E)
    (hLE : (L : ℝ) ≤ Real.exp E) (htail : 6 * E ≤ c₁ / 2 * (N * Real.log N))
    (hexpE : (8 * ((C₁ : ℝ) + 1) + 22) * Real.exp (-E) ≤ 1)
    (hres : CircuitResolutionF k K ℓ p F c (slowWeak p F c L E ℓ)
      (ampProd G (scaled H hβ) (cut G ℓ) * (ampProd G (scaled H hβ) (cut G ℓ))ᴴ))
    (hupd : ∀ ws us : List (List (Gate (Site L) q)),
      CircuitBranch (k + 1) (ℓ ^ (p + 1)) (Real.exp (-(c * (ℓ * Real.log ℓ)))) (F * ℓ ^ (p + 1))
        (slowWeak (p + 1) F c L E ℓ) ws us →
      (∀ g ∈ us.flatten, DepthOn g.supp (F * ℓ ^ (p + 1)) g.op) →
      ∃ (V : Op (Site L) q) (θ : ℂ), HasDepth D V ∧ ‖θ‖ = 1 ∧ vnorm (V *ᵥ Pi.single 0 1 -
        θ • gateVec 0 ((weakList G (scaled H hβ) ℓ N ws).map (Gate.conj us.flatten))) ≤ Real.exp (-(4 * E))) :
    ExactEnsemble (D + F * ℓ ^ p + 3) (Real.exp (-2 * E)) (H.gibbs β) := by
  obtain ⟨Z, _, a, hs, ws, us, w, ha, hb, hg, -, hA⟩ := hres
  have h1 : 1 ≤ ℓ ^ p := Nat.one_le_pow _ _ (by omega)
  have h2 : ℓ ^ p * 2 ≤ ℓ ^ (p + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hℓ2
  have h3 : F * ℓ ^ p + 1 ≤ F * ℓ ^ (p + 1) := by
    have h4 := Nat.mul_le_mul_left F h2
    have h5 : 1 ≤ F * ℓ ^ p := Nat.mul_pos hF1 h1
    rw [← mul_assoc] at h4
    omega
  refine PolylogDepth.ExactEnsemble.mono_depth (FastUpdates.exactEnsemble_of_resolution
    (D := D + 2 + F * ℓ ^ p) (ws := fun z => hs z ++ ws z) H hβ hF hc₁ hℓN hN0 hE0 hLE htail hexpE ha hA
    fun z => ?_) (by omega)
  have hbr := ((hb z).letters (w z)).mono (r' := ℓ ^ (p + 1)) (η' := Real.exp (-(c * (ℓ * Real.log ℓ))))
    (D' := F * ℓ ^ (p + 1)) (W' := slowWeak (p + 1) F c L E ℓ) (by omega) le_rfl h3 fun g _ hg =>
      SeriesBlock.mono hg (by omega) (by omega) le_rfl
  have hf : (us z ++ [letterLayer (w z)]).flatten = (us z).flatten ++ letterLayer (w z) := by simp
  obtain ⟨V, θ, hV, hθ, hVe⟩ := hupd (hs z ++ ws z) (us z ++ [letterLayer (w z)]) hbr fun g hg' => by
    rw [hf] at hg'
    rcases List.mem_append.mp hg' with h | h
    · exact (hg z g h).mono_depth (by omega)
    · exact (mem_letterLayer h).2.1.mono_depth (by omega)
  rw [hf] at hVe
  refine exists_circuit_of_zero (hb z).unitary (hb z).depth (w z) hV hθ (hVe.trans ?_)
  linarith [Real.exp_pos (-(4 * E))]

/-! ### Small tori above the threshold -/

/-- A constant multiple of `R = E / log (2 + E)` is at most `E`, if `E` is large. -/
theorem mul_reach_le {B E : ℝ} (hE : 1 ≤ E) (hB : Real.exp B ≤ E) : B * (E / Real.log (2 + E)) ≤ E := by
  have h1 : 0 < Real.log (2 + E) := Real.log_pos (by linarith)
  have h2 : B ≤ Real.log (2 + E) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  calc B * (E / Real.log (2 + E)) = B / Real.log (2 + E) * E := by ring
    _ ≤ 1 * E := mul_le_mul_of_nonneg_right ((div_le_one h1).mpr h2) (by linarith)
    _ = E := one_mul E

/-- **Small tori above the threshold** (regime T2a). The change of scale with circuits gives the branches at
a length `ℓ` that is a small power of `E`. All gates of a branch form one path sum on the whole torus, and
one global update in parallel applies it, at a depth of the order `L`. -/
theorem _root_.GibbsDepth.smallAbove_of_inputs {q r₀ : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hS : CircuitScalesStatement q r₀) (hX : ExecTheorem q) (hT : TorusExpansions q r₀) :
    SmallAbove q r₀ := by
  intro κ C₀ hκ hκ1
  obtain ⟨κ', hκ', hpar⟩ := exists_parallel_of_sum hq hX hκ hκ1
  obtain ⟨k, K, C₁, p, c, c₁, γ₁, hc, hc₁, hγ₁, hscale⟩ := exists_circuit_scales hq hS
  obtain ⟨C₂, K₀, γ₀, hγ₀, hT⟩ := hT (k + 1) C₁ (p + 1) c c₁ κ' hc hc₁ hκ'
  obtain ⟨Cp, E₁, hpar⟩ := hpar C₂
  obtain ⟨γ, hγ, hγ1, hγ0, hγκ, hγp⟩ :
      ∃ γ : ℝ, 0 < γ ∧ γ ≤ γ₁ ∧ γ ≤ γ₀ ∧ γ ≤ κ' ∧ γ ≤ 1 / (4 * (p + 1)) :=
    ⟨min (min γ₁ γ₀) (min κ' (1 / (4 * (p + 1)))), lt_min (lt_min hγ₁ hγ₀) (lt_min hκ' (by positivity)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  rw [le_div_iff₀ (by positivity)] at hγp
  obtain ⟨A₁, hscale⟩ := hscale K₀ γ hγ hγ1
  obtain ⟨A₂, hT⟩ := hT γ 8 hγ hγ0
  obtain ⟨B₀, hB₀⟩ := FastUpdates.exists_largest_length hc₁
  obtain ⟨E₀, hE₀, hnum⟩ := FastNumbers.exists_numbers 0 (8 * (C₁ + 1) + 22) 2 hγ one_pos
  refine ⟨|A₁| + |A₂| + |K₀| + |E₁| + E₀ + Real.exp B₀ + Real.exp C₀, Cp * |C₀| + 4, by positivity, ?_⟩
  intro L _ J β E H hβ hEL hLR hhot
  have hb0 : 0 ≤ β * J := mul_nonneg hβ H.strength_nonneg
  have hy3 : 1 ≤ (1 + β * J) ^ 3 := one_le_pow₀ (by linarith)
  have p1 := abs_nonneg A₁
  have p2 := abs_nonneg A₂
  have p3 := abs_nonneg K₀
  have p4 := abs_nonneg E₁
  have p5 := Real.exp_pos (B₀ : ℝ)
  have p6 := Real.exp_pos C₀
  obtain ⟨A, hA⟩ : ∃ A, A = |A₁| + |A₂| + |K₀| + |E₁| + E₀ + Real.exp B₀ + Real.exp C₀ := ⟨_, rfl⟩
  rw [← hA] at hhot
  have hAE : A ≤ E := le_of_exp_exp_le (by linarith) hb0 hhot
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  obtain ⟨n1, n2, -, n6⟩ := hnum E (by linarith)
  obtain ⟨N, hN0, hRN, hN2, htail⟩ := hB₀ E hE1 n1
  have hNE : (N : ℝ) ≤ E := hN2.trans (mul_reach_le hE1 (by linarith))
  have hLE : (L : ℝ) ≤ E := hLR.trans (mul_reach_le hE1 (by linarith))
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hLexp : (L : ℝ) ≤ Real.exp E := by linarith [Real.add_one_le_exp E]
  have hsqrt : E ^ (1 / 2 : ℝ) ≤ L := by
    calc E ^ (1 / 2 : ℝ) ≤ ((L : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          refine Real.rpow_le_rpow hE0.le (hEL.trans ?_) (by norm_num)
          exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = L := by rw [← Real.rpow_mul (by linarith)]; norm_num
  have hrange : LargeRange A₁ (β * J) E L :=
    LargeRange.mono (A := A) ⟨hhot, hsqrt, hLexp⟩ (by linarith [le_abs_self A₁]) hb0
  have hlog : K₀ * (1 + β * J) ^ 3 ≤ Real.log E := by
    have h1 := (Real.le_log_iff_exp_le hE0).mpr hhot
    have h2 := Real.add_one_le_exp (A * (1 + β * J) ^ 3)
    have h3 : K₀ * (1 + β * J) ^ 3 ≤ A * (1 + β * J) ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self K₀]) (by linarith)
    linarith
  obtain ⟨G, ℓ, hGM, hGs, hGsE, hF, hℓ1, hℓ2, hres⟩ := hscale L J β E H hβ hrange
  replace hGsE : (G.s : ℝ) ≤ E ^ (κ' / 8) :=
    hGsE.trans (Real.rpow_le_rpow_of_exponent_le hE1 (by linarith))
  rw [← slowWeak_one] at hres
  have hγ' : γ * (4 * (p + 1)) = 2 * (2 * γ * p) + 4 * γ := by ring
  have hγ'' : 0 ≤ 2 * γ * p := by positivity
  have hsqrt1 : 1 ≤ E ^ (1 / 2 : ℝ) := Real.one_le_rpow hE1 (by norm_num)
  have hℓN : ℓ ≤ N := by
    have h1 : (ℓ : ℝ) ≤ E ^ (1 / 2 : ℝ) := hℓ2.trans (Real.rpow_le_rpow_of_exponent_le hE1 (by linarith))
    have h2 : (ℓ : ℝ) ≤ N := by linarith
    exact_mod_cast h2
  have hexpE : (8 * ((C₁ : ℝ) + 1) + 22) * Real.exp (-E) ≤ 1 := by
    refine le_trans ?_ n6
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hE1)
  refine ⟨Cp * L + 1 * ℓ ^ p + 3, ?_, exactEnsemble_of_torus H hβ hF hc₁
    (by exact_mod_cast n2.trans hℓ1) le_rfl hℓN hN0 hE0.le hLexp htail hexpE hres fun ws us hbr hcirc => ?_⟩
  · -- the depth
    have h1 : (ℓ : ℝ) ^ p ≤ E ^ (1 / 2 : ℝ) := by
      calc (ℓ : ℝ) ^ p ≤ (E ^ (2 * γ)) ^ p := pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ2 p
        _ = E ^ (2 * γ * p) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hE0.le]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hE1 (by linarith)
    have hR0 : 0 ≤ E / Real.log (2 + E) := by linarith
    have h2 : (Cp : ℝ) * L ≤ Cp * (|C₀| * (E / Real.log (2 + E))) :=
      mul_le_mul_of_nonneg_left (hLR.trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) hR0))
        (Nat.cast_nonneg _)
    push_cast
    calc (Cp : ℝ) * L + 1 * (ℓ : ℝ) ^ p + 3 ≤
          Cp * (|C₀| * (E / Real.log (2 + E))) + 4 * (E / Real.log (2 + E)) := by linarith
      _ = _ := by ring
  · -- one update for every branch
    exact hpar L E _ (by linarith [le_abs_self E₁]) hEL hLE
      (hT L J β E H hβ G ℓ N 1 ws us 0 (by linarith [le_abs_self A₂]) hlog hLE hGM hGs hGsE hF hℓ1 hℓ2 hNE
        le_rfl hbr hcirc)

/-! ### The serial update of a path sum -/

/-- **The serial update of a path sum** (regime T3a). As `exists_parallel_of_sum`, but the small circuits may
have any depth `F E ^ κ'`. The depth of the circuit is polynomial in `E` and `F`. -/
theorem exists_serial_of_sum {q : ℕ} [NeZero q] (hS : SerialPreparationStatement q) {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) : ∃ κ' : ℝ, 0 < κ' ∧ ∀ C₂ : ℝ, ∃ (C n₀ c₃ : ℕ) (E₁ : ℝ), ∀ (L : ℕ) [NeZero L]
      (E : ℝ) (F : ℕ) (M : Op (Site L) q), E₁ ≤ E → E ≤ (L : ℝ) ^ (2 - κ) → (L : ℝ) ≤ E → 1 ≤ F →
      TorusSum κ' C₂ E F M → ∃ (V : Op (Site L) q) (θ : ℂ),
        HasDepth (C * ⌈E ^ (|C₂| * Real.log q)⌉₊ ^ n₀ * (c₃ * ⌈E⌉₊ * F) ^ n₀) V ∧ ‖θ‖ = 1 ∧
        vnorm (V *ᵥ Pi.single 0 1 - θ • normalize (M *ᵥ Pi.single 0 1)) ≤ Real.exp (-(4 * E)) := by
  obtain ⟨α, κs, C, n₀, hα, hκs, hS⟩ := hS
  obtain ⟨κ', hκ'⟩ : ∃ κ', κ' = κ / 16 := ⟨_, rfl⟩
  have hκ'0 : 0 < κ' := by linarith
  refine ⟨κ', hκ'0, fun C₂ => ?_⟩
  obtain ⟨E₂, hE₂, h2⟩ := exists_le_rpow (max (18 * (|C₂| / κ' + 1) / α) (5 / κs)) hκ'0
  refine ⟨C, n₀, ⌈|C₂|⌉₊ + 5, max E₂ (max 4 (3 * C)), ?_⟩
  intro L _ E F M hE hEL hLE hF ⟨a, b, T, S, m, px, py, ζ, X, ha, ha', hT, hSm, hb, hm, hζ, hζ1, hXs, hM⟩
  simp only [max_le_iff] at hE
  obtain ⟨hE2, hE4, hEC⟩ := hE
  have hE1 : 1 ≤ E := by linarith
  have hEp : 0 < E := by linarith
  have h2 := h2 E hE2
  rw [max_le_iff] at h2
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  rw [digitBox_eq_univ ha] at hXs
  have hv1 : 1 ≤ E ^ κ' := Real.one_le_rpow hE1 hκ'0.le
  have hv0 : 0 < E ^ κ' := by linarith
  -- the area of the torus
  have hL2 : E * (E ^ κ') ^ 4 ≤ (L : ℝ) ^ 2 := by
    calc E * (E ^ κ') ^ 4 = E ^ (1 + 4 * κ') := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hEp.le, Real.rpow_add hEp, Real.rpow_one]
          congr 2; push_cast; ring
      _ ≤ ((L : ℝ) ^ (2 - κ)) ^ (1 + 4 * κ') := Real.rpow_le_rpow hEp.le hEL (by linarith)
      _ = (L : ℝ) ^ ((2 - κ) * (1 + 4 * κ')) := by rw [← Real.rpow_mul (by linarith)]
      _ ≤ (L : ℝ) ^ (2 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
          rw [hκ']
          linarith [mul_nonneg hκ.le hκ.le]
      _ = (L : ℝ) ^ 2 := by rw [← Real.rpow_natCast]; norm_num
  have habs := abs_nonneg C₂
  have hlogE : 0 ≤ Real.log E := Real.log_nonneg hE1
  have hb' : (b : ℝ) + 1 ≤ (|C₂| / κ' + 1) * E ^ κ' := by
    have h3 := Real.log_le_rpow_div hEp.le hκ'0
    calc (b : ℝ) + 1 ≤ |C₂| * Real.log E + 1 := by
          linarith [mul_le_mul_of_nonneg_right (le_abs_self C₂) hlogE]
      _ ≤ |C₂| * (E ^ κ' / κ') + E ^ κ' := add_le_add (mul_le_mul_of_nonneg_left h3 habs) hv1
      _ = _ := by ring
  have hroom : (((m + 1) * (b + 1) * (2 * S + 1) ^ 2 : ℕ) : ℝ) ≤ α * (L : ℝ) ^ 2 := by
    push_cast
    have h3 := h2.1
    rw [div_le_iff₀ hα] at h3
    calc ((m : ℝ) + 1) * (b + 1) * (2 * S + 1) ^ 2 ≤
          (2 * E) * ((|C₂| / κ' + 1) * E ^ κ') * (3 * E ^ κ') ^ 2 := by
            gcongr
            · linarith
            · linarith
      _ = 18 * (|C₂| / κ' + 1) * (E * (E ^ κ') ^ 3) := by ring
      _ ≤ E ^ κ' * α * (E * (E ^ κ') ^ 3) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = α * (E * (E ^ κ') ^ 4) := by ring
      _ ≤ α * (L : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hL2 hα.le
  have hE8 : (E ^ 4)⁻¹ ≤ 1 / 8 := by
    rw [one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (8 : ℝ) ≤ 4 ^ 4 := by norm_num
      _ ≤ E ^ 4 := pow_le_pow_left₀ (by norm_num) hE4 4
  obtain ⟨hv, hv34⟩ := vnorm_target (bounded_of_small hXs) hζ (by linarith) hζ1 hM
  obtain ⟨V, θ, hV, hθ, hVe⟩ := hS X (M *ᵥ Pi.single 0 1) hXs hζ (hζ1.trans hE8) hroom hv34 hv
  refine ⟨V, θ, ((depthOn_univ.mpr hV).mono_depth ?_).hasDepth, hθ, hVe.trans ?_⟩
  · -- the depth
    have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have h3 : q ^ b ≤ ⌈E ^ (|C₂| * Real.log q)⌉₊ := by
      have h4 : ((q ^ b : ℕ) : ℝ) ≤ E ^ (|C₂| * Real.log q) := by
        push_cast
        have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
        calc (q : ℝ) ^ b = Real.exp (b * Real.log q) := by rw [Real.exp_nat_mul, Real.exp_log hq0]
          _ ≤ Real.exp (|C₂| * Real.log E * Real.log q) := by
              refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hlq)
              exact hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) hlogE)
          _ = E ^ (|C₂| * Real.log q) := by rw [Real.rpow_def_of_pos hEp]; ring_nf
      exact_mod_cast h4.trans (Nat.le_ceil _)
    have h5 : L + m + b + T + S + 1 ≤ (⌈|C₂|⌉₊ + 5) * ⌈E⌉₊ * F := by
      have hκE : E ^ κ' ≤ E := by
        calc E ^ κ' ≤ E ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hE1 (by linarith)
          _ = E := Real.rpow_one E
      have hF1 : (1 : ℝ) ≤ F := by exact_mod_cast hF
      have hEF : E ≤ E * F := le_mul_of_one_le_right hEp.le hF1
      have h6 : (b : ℝ) ≤ |C₂| * (E * F) := by
        refine hb.trans ((mul_le_mul_of_nonneg_right (le_abs_self C₂) hlogE).trans ?_)
        exact mul_le_mul_of_nonneg_left
          (((Real.log_le_sub_one_of_pos hEp).trans (by linarith)).trans hEF) habs
      have h7 : (T : ℝ) ≤ E * F := hT.trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hκE (by linarith))
      have h8 : ((L + m + b + T + S + 1 : ℕ) : ℝ) ≤ (((⌈|C₂|⌉₊ + 5) * ⌈E⌉₊ * F : ℕ) : ℝ) := by
        push_cast
        calc (L : ℝ) + m + b + T + S + 1 ≤ (|C₂| + 5) * (E * F) := by linarith
          _ ≤ (⌈|C₂|⌉₊ + 5) * (⌈E⌉₊ * F) := by
              have := Nat.le_ceil |C₂|
              have := Nat.le_ceil E
              gcongr
          _ = _ := by ring
      exact_mod_cast h8
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)) (Nat.pow_le_pow_left h5 _)
  · -- the error
    have h4 : 5 * E ≤ κs * (L : ℝ) ^ 2 := by
      have h5 := h2.2
      rw [div_le_iff₀ hκs] at h5
      have h6 : E * E ^ κ' ≤ E * (E ^ κ') ^ 4 :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ hv1 (by norm_num)) hEp.le
      calc 5 * E ≤ E ^ κ' * κs * E := mul_le_mul_of_nonneg_right h5 hEp.le
        _ = κs * (E * E ^ κ') := by ring
        _ ≤ κs * (L : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (h6.trans hL2) hκs.le
    have h7 : Real.exp (-(κs * (L : ℝ) ^ 2)) ≤ Real.exp (-(5 * E)) := Real.exp_le_exp.mpr (by linarith)
    have h9 : Real.exp (-(8 * E)) ≤ Real.exp (-(5 * E)) := Real.exp_le_exp.mpr (by linarith)
    have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg _
    calc (C : ℝ) * Real.exp (-(κs * (L : ℝ) ^ 2)) + C * Real.exp (-(8 * E))
        ≤ C * Real.exp (-(5 * E)) + C * Real.exp (-(5 * E)) := by gcongr
      _ = 2 * C * Real.exp (-(5 * E)) := by ring
      _ ≤ Real.exp E * Real.exp (-(5 * E)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          linarith [Real.add_one_le_exp E]
      _ = Real.exp (-(4 * E)) := by rw [← Real.exp_add]; ring_nf

/-! ### Small tori below the threshold -/

open SlackStatement FastAmplitudes

/-- **The lengths below the threshold.** Let `z ≥ 1` stand for `(1 + β J)³`, and let the budget be
`E = L ^ (2 - κ) ≤ exp (exp (a z))`. The start length `x` is between `e^{k₁ z}` and `e^{k₂ z}`, and the end
length is `ℓ = ⌈E ^ γ⌉`. If `L ≥ e^{k₀ z}` for a constant `k₀`, all conditions of `CircuitScalesStatement`
hold. -/
theorem exists_lengths_below (Cb p₂ X₀ : ℕ) (Cl a : ℝ) {k₁ M γ κ τ : ℝ} (hk₁ : 0 ≤ k₁) (hM : 0 ≤ M)
    (hγ : 0 < γ) (hτ : 0 < τ) (hγp : γ * (4 * (p₂ + 1)) ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ k₂ k₀ : ℝ, 0 ≤ k₂ ∧
      ∀ (z E : ℝ) (L : ℕ), 1 ≤ z → Real.exp (k₀ * z) ≤ L → E = (L : ℝ) ^ (2 - κ) →
        E ≤ Real.exp (Real.exp (a * z)) → (L : ℝ) ≤ E ∧ M ≤ E ∧ M * z ≤ Real.log E ∧ M ≤ E ^ γ ∧
          ∃ x ℓ : ℕ, Real.exp (k₁ * z) ≤ x ∧ X₀ ≤ x ∧ 1 ≤ x ∧ (x : ℝ) ≤ Real.exp (k₂ * z) ∧
            (x : ℝ) ≤ E ^ τ ∧ Cb * x ≤ L ∧ x ^ p₂ ≤ ℓ ∧ Cl * Real.log (Real.log ℓ) ≤ x ∧
            ℓ ^ p₂ ≤ L ∧ E ^ γ ≤ ℓ ∧ (ℓ : ℝ) ≤ E ^ (2 * γ) ∧ 4 ≤ ℓ ∧ 1 ≤ Real.log ℓ := by
  obtain ⟨k₁', hk₁'⟩ : ∃ k₁', k₁' = k₁ + |Cl| * |a| := ⟨_, rfl⟩
  have hk₁'0 : 0 ≤ k₁' := by rw [hk₁']; positivity
  obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ℝ, k₂ = k₁' + (2 + X₀) := ⟨_, rfl⟩
  have hk₂0 : 0 ≤ k₂ := by rw [hk₂]; positivity
  refine ⟨k₂, p₂ * k₂ / γ + (k₂ + Cb) + M + (M + 3) / γ + k₂ / τ, hk₂0, ?_⟩
  intro z E L hz hL hE hEa
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = p₂ * k₂ / γ + (k₂ + Cb) + M + (M + 3) / γ + k₂ / τ := ⟨_, rfl⟩
  rw [← hk₀] at hL
  have hz0 : 0 ≤ z := by linarith
  have e1 : 0 ≤ p₂ * k₂ / γ := by positivity
  have e2 : 0 ≤ (M + 3) / γ := by positivity
  have e3 : 0 ≤ k₂ / τ := by positivity
  have hCb : (0 : ℝ) ≤ Cb := Nat.cast_nonneg _
  have hk₀0 : 0 ≤ k₀ := by linarith
  have hk₀z : k₀ ≤ k₀ * z := le_mul_of_one_le_right hk₀0 hz
  have hL0 : (0 : ℝ) < L := (Real.exp_pos _).trans_le hL
  have hL1 : (1 : ℝ) ≤ L := (Real.one_le_exp (by positivity)).trans hL
  have hLE : (L : ℝ) ≤ E := by
    calc (L : ℝ) = (L : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ E := by rw [hE]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hE1 : 1 ≤ E := hL1.trans hLE
  have hE0 : 0 < E := by linarith
  have hlogE : k₀ * z ≤ Real.log E := (Real.le_log_iff_exp_le hE0).mpr (hL.trans hLE)
  have hEγ : Real.exp (γ * (k₀ * z)) ≤ E ^ γ := by
    rw [Real.rpow_def_of_pos hE0, mul_comm]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlogE hγ.le)
  have hγk : M + 3 ≤ γ * (k₀ * z) := by
    have h1 : (M + 3) / γ ≤ k₀ * z := by linarith
    rwa [div_le_iff₀' hγ] at h1
  have hMγ : M + 4 ≤ E ^ γ := by linarith [Real.add_one_le_exp (γ * (k₀ * z))]
  refine ⟨hLE, ?_, ?_, by linarith, ?_⟩
  · linarith [Real.add_one_le_exp (k₀ * z)]
  · exact (mul_le_mul_of_nonneg_right (by linarith) hz0).trans hlogE
  -- the start length
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x = ⌈Real.exp (k₁' * z)⌉₊ + X₀ := ⟨_, rfl⟩
  have hX₀ : (0 : ℝ) ≤ X₀ := Nat.cast_nonneg _
  have hx1 : Real.exp (k₁' * z) ≤ x := by
    rw [hx]; push_cast
    linarith [Nat.le_ceil (Real.exp (k₁' * z))]
  have hone : 1 ≤ Real.exp (k₁' * z) := Real.one_le_exp (by positivity)
  have hx2 : (x : ℝ) ≤ Real.exp (k₂ * z) := by
    calc (x : ℝ) ≤ (2 + X₀) * Real.exp (k₁' * z) := by
          rw [hx]; push_cast
          have h1 := (Nat.ceil_lt_add_one (Real.exp_pos (k₁' * z)).le).le
          have h2 : (X₀ : ℝ) ≤ X₀ * Real.exp (k₁' * z) := le_mul_of_one_le_right hX₀ hone
          linarith
      _ ≤ _ := by rw [hk₂]; exact mul_exp_le hz (by positivity)
  -- the end length
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ℓ = ⌈E ^ γ⌉₊ := ⟨_, rfl⟩
  obtain ⟨l1, l2, l3, l4⟩ := endLength hE1 (by linarith) hℓ
  have hγ' : γ * (4 * (p₂ + 1)) = 4 * (γ * p₂) + 4 * γ := by ring
  have hγ'' : 0 ≤ γ * p₂ := by positivity
  refine ⟨x, ℓ, ?_, by omega, ?_, hx2, ?_, ?_, ?_, ?_, ?_, l1, l2, l3, l4⟩
  · refine le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hz0)) hx1
    rw [hk₁']; exact le_add_of_nonneg_right (by positivity)
  · exact_mod_cast hone.trans hx1
  · refine hx2.trans ?_
    rw [Real.rpow_def_of_pos hE0]
    refine Real.exp_le_exp.mpr ?_
    have h1 : k₂ / τ ≤ k₀ := by linarith
    rw [div_le_iff₀ hτ] at h1
    calc k₂ * z ≤ k₀ * τ * z := mul_le_mul_of_nonneg_right h1 hz0
      _ = k₀ * z * τ := by ring
      _ ≤ Real.log E * τ := mul_le_mul_of_nonneg_right hlogE hτ.le
  · have h1 : ((Cb * x : ℕ) : ℝ) ≤ L := by
      push_cast
      calc (Cb : ℝ) * x ≤ Cb * Real.exp (k₂ * z) := mul_le_mul_of_nonneg_left hx2 hCb
        _ ≤ Real.exp ((k₂ + Cb) * z) := mul_exp_le hz hCb
        _ ≤ Real.exp (k₀ * z) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hz0)
        _ ≤ L := hL
    exact_mod_cast h1
  · have h1 : ((x ^ p₂ : ℕ) : ℝ) ≤ ℓ := by
      push_cast
      calc (x : ℝ) ^ p₂ ≤ Real.exp (k₂ * z) ^ p₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) hx2 p₂
        _ = Real.exp (p₂ * k₂ * z) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (γ * (k₀ * z)) := by
            refine Real.exp_le_exp.mpr ?_
            have h2 : p₂ * k₂ / γ ≤ k₀ := by linarith
            rw [div_le_iff₀' hγ] at h2
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right h2 hz0
        _ ≤ E ^ γ := hEγ
        _ ≤ ℓ := l1
    exact_mod_cast h1
  · -- `log log ℓ ≤ a z`
    have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
    have h1 : Real.log ℓ ≤ Real.exp (a * z) := by
      have h2 : (ℓ : ℝ) ≤ E := by
        calc (ℓ : ℝ) ≤ E ^ (2 * γ) := l2
          _ ≤ E ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hE1 (by linarith)
          _ = E := Real.rpow_one E
      have h3 := Real.log_le_log hℓ0 (h2.trans hEa)
      rwa [Real.log_exp] at h3
    have h2 : Real.log (Real.log ℓ) ≤ |a| * z := by
      have h3 := Real.log_le_log (by linarith) h1
      rw [Real.log_exp] at h3
      exact h3.trans (mul_le_mul_of_nonneg_right (le_abs_self a) hz0)
    calc Cl * Real.log (Real.log ℓ) ≤ |Cl| * Real.log (Real.log ℓ) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg l4)
      _ ≤ |Cl| * (|a| * z) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ ≤ k₁' * z := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by rw [hk₁']; exact le_add_of_nonneg_left hk₁) hz0
      _ ≤ Real.exp (k₁' * z) := by linarith [Real.add_one_le_exp (k₁' * z)]
      _ ≤ x := hx1
  · have h1 : ((ℓ ^ p₂ : ℕ) : ℝ) ≤ L := by
      push_cast
      calc (ℓ : ℝ) ^ p₂ ≤ (E ^ (2 * γ)) ^ p₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) l2 p₂
        _ = (L : ℝ) ^ ((2 - κ) * (2 * γ * p₂)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hE0.le, hE, ← Real.rpow_mul hL0.le]
        _ ≤ (L : ℝ) ^ (1 : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
            calc (2 - κ) * (2 * γ * p₂) ≤ 2 * (2 * γ * p₂) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ ≤ 1 := by linarith
        _ = L := Real.rpow_one _
    exact_mod_cast h1

/-- **The depth below the threshold.** All factors are at most `e^{t W}`, if `E ≤ e^W` and `x² ≤ W`. -/
theorem exists_depth_le (q K' p n₀ Cs c₃ : ℕ) [NeZero q] {s : ℝ} (hs : 0 ≤ s) : ∃ t : ℝ, 0 < t ∧
    ∀ (E W : ℝ) (x ℓ : ℕ), 1 ≤ E → 1 ≤ W → E ≤ Real.exp W → 1 ≤ x → (x : ℝ) ^ 2 ≤ W → (ℓ : ℝ) ≤ E →
      ((Cs * ⌈E ^ s⌉₊ ^ n₀ * (c₃ * ⌈E⌉₊ * startFactor q (K' * x)) ^ n₀ +
        startFactor q (K' * x) * ℓ ^ p + 3 : ℕ) : ℝ) ≤ Real.exp (t * W) := by
  have hq1 : (1 : ℝ) ≤ 144 * (q : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
    linarith [one_le_pow₀ h1 (n := 2)]
  have hlq := Real.log_nonneg hq1
  obtain ⟨tF, htF⟩ : ∃ tF : ℝ, tF = ((2 * K' + 1) ^ 2 + 1) * Real.log (144 * (q : ℝ) ^ 2) := ⟨_, rfl⟩
  have htF0 : 0 ≤ tF := by rw [htF]; positivity
  obtain ⟨tD, htD⟩ : ∃ tD : ℝ, tD = Cs + n₀ * (1 + s) + n₀ * (c₃ + 2 + tF) := ⟨_, rfl⟩
  have htD0 : 0 ≤ tD := by rw [htD]; positivity
  refine ⟨tD + (tF + p) + 4, by positivity, ?_⟩
  intro E W x ℓ hE hW hEW hx hxW hℓ
  have hW0 : 0 ≤ W := by linarith
  have hE0 : 0 < E := by linarith
  have hnat : ∀ n : ℕ, (n : ℝ) ≤ Real.exp (n * W) := fun n => by
    have h1 : (n : ℝ) ≤ n * W := le_mul_of_one_le_right (Nat.cast_nonneg n) hW
    linarith [Real.add_one_le_exp (n * W)]
  have htwo : (2 : ℝ) ≤ Real.exp W := by linarith [Real.add_one_le_exp W]
  -- the exact synthesis at the start length
  have hF : (startFactor q (K' * x) : ℝ) ≤ Real.exp (tF * W) := by
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
    have h2 : (((2 * (K' * x) + 1) ^ 2 + 1 : ℕ) : ℝ) ≤ ((2 * K' + 1) ^ 2 + 1) * W := by
      push_cast
      have h3 : 2 * ((K' : ℝ) * x) + 1 ≤ (2 * K' + 1) * x := by linarith
      calc (2 * ((K' : ℝ) * x) + 1) ^ 2 + 1 ≤ ((2 * K' + 1) * x) ^ 2 + (x : ℝ) ^ 2 :=
            add_le_add (pow_le_pow_left₀ (by positivity) h3 2) (one_le_pow₀ hx1)
        _ = ((2 * K' + 1) ^ 2 + 1) * (x : ℝ) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hxW (by positivity)
    rw [startFactor, synthDepth]
    push_cast
    rw [← Real.exp_log (show (0 : ℝ) < 144 * q ^ 2 by linarith), ← Real.exp_nat_mul, htF]
    refine Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right h2 hlq).trans_eq ?_)
    ring
  have hceil : (⌈E⌉₊ : ℝ) ≤ Real.exp (2 * W) := by
    calc (⌈E⌉₊ : ℝ) ≤ 2 * E := by linarith [Nat.ceil_lt_add_one hE0.le]
      _ ≤ Real.exp W * Real.exp W := mul_le_mul htwo hEW hE0.le (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hceil' : (⌈E ^ s⌉₊ : ℝ) ≤ Real.exp ((1 + s) * W) := by
    have h1 : 1 ≤ E ^ s := Real.one_le_rpow hE hs
    calc (⌈E ^ s⌉₊ : ℝ) ≤ 2 * E ^ s := by linarith [Nat.ceil_lt_add_one (show 0 ≤ E ^ s by linarith)]
      _ ≤ Real.exp W * Real.exp W ^ s :=
          mul_le_mul htwo (Real.rpow_le_rpow hE0.le hEW hs) (by linarith) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_mul, ← Real.exp_add]; ring_nf
  have h1 : (Cs : ℝ) * (⌈E ^ s⌉₊ : ℝ) ^ n₀ * (c₃ * ⌈E⌉₊ * startFactor q (K' * x)) ^ n₀ ≤
      Real.exp (tD * W) := by
    calc (Cs : ℝ) * (⌈E ^ s⌉₊ : ℝ) ^ n₀ * (c₃ * ⌈E⌉₊ * startFactor q (K' * x)) ^ n₀ ≤
          Real.exp (Cs * W) * Real.exp ((1 + s) * W) ^ n₀ *
            (Real.exp (c₃ * W) * Real.exp (2 * W) * Real.exp (tF * W)) ^ n₀ := by
              gcongr
              · exact hnat Cs
              · exact hnat c₃
      _ = _ := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
            ← Real.exp_add, htD]
          ring_nf
  have h2 : (startFactor q (K' * x) : ℝ) * (ℓ : ℝ) ^ p ≤ Real.exp ((tF + p) * W) := by
    calc (startFactor q (K' * x) : ℝ) * (ℓ : ℝ) ^ p ≤ Real.exp (tF * W) * Real.exp W ^ p := by
          gcongr
          exact hℓ.trans hEW
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  have h3 : (3 : ℝ) ≤ Real.exp (2 * W) := by linarith [Real.add_one_le_exp (2 * W)]
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have mono : ∀ {t : ℝ}, t ≤ tD + (tF + p) + 2 → Real.exp (t * W) ≤ Real.exp ((tD + (tF + p) + 2) * W) :=
    fun h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hW0)
  push_cast
  calc _ ≤ Real.exp ((tD + (tF + p) + 2) * W) + Real.exp ((tD + (tF + p) + 2) * W) +
        Real.exp ((tD + (tF + p) + 2) * W) := by
          refine add_le_add (add_le_add (h1.trans (mono ?_)) (h2.trans (mono ?_))) (h3.trans (mono ?_)) <;>
            linarith
    _ = 3 * Real.exp ((tD + (tF + p) + 2) * W) := by ring
    _ ≤ Real.exp (2 * W) * Real.exp ((tD + (tF + p) + 2) * W) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- **Small tori below the threshold** (regime T3a), at the largest budget `E = L ^ (2 - κ)`. The start
length of the change of scale is a power of the mesh, so the exact synthesis has a depth `F` that is double
exponential in `(1 + β J)³`. The end length is a small power of `E`. One global update in series applies all
gates of a branch. -/
theorem _root_.GibbsDepth.smallBelow_of_inputs {q r₀ : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hS : CircuitScalesStatement q r₀) (hU : SerialPreparationStatement q) (hT : TorusExpansions q r₀) :
    SmallBelow q r₀ := by
  intro κ a hκ hκ1
  obtain ⟨κ', hκ', hser⟩ := exists_serial_of_sum hU hκ hκ1
  obtain ⟨kb, Cb, C₁, c₀, c₁, hc₀, hc₁, -, hC₁, hamp⟩ :=
    PolylogDepth.exists_amplitudes (fun C c hC hc => weakFormChange q hq hC hc)
      (initialEnsemble_three q r₀ hq)
  obtain ⟨k, K, K', p, p₂, X₀, c, C₀, Cl, hc, hscale⟩ := hS kb Cb C₁ c₀ c₁ hc₀ hc₁ hC₁
  obtain ⟨C₂, K₀, γ₀, hγ₀, hT⟩ := hT (k + 1) C₁ (p + 2) (c / 2) c₁ κ' (half_pos hc) hc₁ hκ'
  obtain ⟨Cs, n₀, c₃, E₁, hser⟩ := hser C₂
  obtain ⟨m, Cm, p₀, hCm, hm, hamp⟩ := hamp (max K₀ C₀)
  obtain ⟨γ, hγ, hγ0, hγp⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ γ₀ ∧ γ ≤ 1 / (4 * (p₂ + 1)) :=
    ⟨min γ₀ (1 / (4 * (p₂ + 1))), lt_min hγ₀ (by positivity), min_le_left _ _, min_le_right _ _⟩
  rw [le_div_iff₀ (by positivity)] at hγp
  obtain ⟨A₂, hT⟩ := hT γ 8 hγ hγ0
  obtain ⟨B₀, hB₀⟩ := FastUpdates.exists_largest_length hc₁
  obtain ⟨E₀, hE₀, hnum⟩ := FastNumbers.exists_numbers 0 (8 * (C₁ + 1) + 22) 0 hγ one_pos
  obtain ⟨M, hM⟩ : ∃ M, M = |K₀| + |E₁| + |A₂| + E₀ + Real.exp B₀ + 2 / c := ⟨_, rfl⟩
  have p1 := abs_nonneg K₀
  have p2 := abs_nonneg E₁
  have p3 := abs_nonneg A₂
  have p4 := Real.exp_pos (B₀ : ℝ)
  have p5 : 0 < 2 / c := by positivity
  obtain ⟨k₂, k₀, hk₂, hlen⟩ := exists_lengths_below Cb p₂ X₀ Cl a (k₁ := p₀ * Cm) (M := M) (τ := κ' / 8)
    (by positivity) (by linarith) hγ (by positivity) hγp hκ hκ1
  obtain ⟨t, ht, hdepth⟩ := exists_depth_le q K' (p + 1) n₀ Cs c₃ (s := |C₂| * Real.log q)
    (mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg q))
  obtain ⟨b₀, hb₀, hb₀1, hb₀2⟩ : ∃ b₀ : ℝ, 0 ≤ b₀ ∧ a ≤ b₀ ∧ 2 * k₂ ≤ b₀ :=
    ⟨max (2 * k₂) a, le_max_of_le_left (by linarith), le_max_right _ _, le_max_left _ _⟩
  refine ⟨k₀, b₀ + t, by linarith, ?_⟩
  intro L _ J β H hβ hL hE
  have hb0 : 0 ≤ β * J := mul_nonneg hβ H.strength_nonneg
  have hy1 : 1 ≤ 1 + β * J := by linarith
  obtain ⟨z, hz⟩ : ∃ z, z = (1 + β * J) ^ 3 := ⟨_, rfl⟩
  have hz1 : 1 ≤ z := hz ▸ one_le_pow₀ hy1
  have hz0 : 0 ≤ z := by linarith
  rw [← hz] at hL hE ⊢
  obtain ⟨E, hEdef⟩ : ∃ E, E = (L : ℝ) ^ (2 - κ) := ⟨_, rfl⟩
  rw [← hEdef] at hE ⊢
  obtain ⟨hLE, hME, hMlog, hMγ, x, ℓ, x1, x2, x3, x4, x8, x5, x6, x7, l1, l2, l3, l4, l5⟩ :=
    hlen z E L hz1 hL hEdef hE
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  obtain ⟨n1, -, -, n6⟩ := hnum E (by linarith)
  obtain ⟨N, hN0, hRN, hN2, htail⟩ := hB₀ E hE1 n1
  have hNE : (N : ℝ) ≤ E := hN2.trans (mul_reach_le hE1 (by linarith))
  have hLexp : (L : ℝ) ≤ Real.exp E := by linarith [Real.add_one_le_exp E]
  -- the resolution at the start length
  have hmx : m (1 + β * J) ^ p₀ ≤ x := by
    have h1 : ((m (1 + β * J) ^ p₀ : ℕ) : ℝ) ≤ x := by
      refine le_trans ?_ x1
      push_cast
      calc (m (1 + β * J) : ℝ) ^ p₀ ≤ Real.exp (Cm * (1 + β * J) ^ 3) ^ p₀ :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hm _ hy1).2 p₀
        _ = Real.exp (p₀ * Cm * z) := by rw [← Real.exp_nat_mul, hz]; ring_nf
    exact_mod_cast h1
  obtain ⟨G, hGM, hGs, hsx, -, hbx, hF, hy⟩ := hamp L J β H x hβ hmx x5
  have hbranch := (hy x le_rfl).2 x5
  rw [neg_mul] at hbranch
  have hG : ∀ {K₁ : ℝ}, K₁ ≤ max K₀ C₀ → K₁ * (1 + β * J) ≤ Real.log G.s := fun hK =>
    (mul_le_mul_of_nonneg_right hK (by linarith)).trans hGs
  -- the resolution at the end length
  have hres := hscale H hβ G x ℓ hGM (hG (le_max_right _ _)) hF x2 hsx hbx x6 x7 l1 hbranch
  obtain ⟨F, hFdef⟩ : ∃ F, F = startFactor q (K' * x) := ⟨_, rfl⟩
  have hF1 : 1 ≤ F := by
    rw [hFdef, startFactor, synthDepth]
    exact Nat.one_le_pow _ _ (Nat.mul_pos (by norm_num) (pow_pos (NeZero.pos q) 2))
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hsmall : Real.exp (-(c / 2 * (ℓ * Real.log ℓ))) ≤ 1 / 2 := by
    have h1 : 2 / c ≤ ℓ * Real.log ℓ := by
      calc 2 / c ≤ E ^ γ := by linarith
        _ ≤ ℓ := l2
        _ ≤ ℓ * Real.log ℓ := le_mul_of_one_le_right hℓ0.le l5
    rw [div_le_iff₀ hc] at h1
    calc Real.exp (-(c / 2 * (ℓ * Real.log ℓ))) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  rw [← hFdef] at hres
  have hres' := hres.slowWeak (E := E) hq l4 hF1 hc.le hsmall
  have hγ' : γ * (4 * (p₂ + 1)) = 4 * (γ * p₂) + 4 * γ := by ring
  have hγ'' : 0 ≤ γ * p₂ := by positivity
  have hsqrt1 : 1 ≤ E ^ (1 / 2 : ℝ) := Real.one_le_rpow hE1 (by norm_num)
  have hℓsqrt : (ℓ : ℝ) ≤ E ^ (1 / 2 : ℝ) := l3.trans (Real.rpow_le_rpow_of_exponent_le hE1 (by linarith))
  have hℓN : ℓ ≤ N := by
    have h2 : (ℓ : ℝ) ≤ N := by linarith
    exact_mod_cast h2
  have hℓE : (ℓ : ℝ) ≤ E := by
    calc (ℓ : ℝ) ≤ E ^ (1 / 2 : ℝ) := hℓsqrt
      _ ≤ E ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hE1 (by norm_num)
      _ = E := Real.rpow_one E
  have hexpE : (8 * ((C₁ : ℝ) + 1) + 22) * Real.exp (-E) ≤ 1 := by
    refine le_trans ?_ n6
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hE1)
  have hlog : K₀ * (1 + β * J) ^ 3 ≤ Real.log E := by
    rw [← hz]
    exact (mul_le_mul_of_nonneg_right (by linarith [le_abs_self K₀]) hz0).trans hMlog
  refine ⟨Cs * ⌈E ^ (|C₂| * Real.log q)⌉₊ ^ n₀ * (c₃ * ⌈E⌉₊ * F) ^ n₀ + F * ℓ ^ (p + 1) + 3, ?_,
    exactEnsemble_of_torus H hβ hF hc₁ (by omega) hF1 hℓN hN0 hE0.le hLexp htail hexpE hres'
      fun ws us hbr hcirc => ?_⟩
  · -- the depth
    have hW1 : 1 ≤ Real.exp (b₀ * z) := Real.one_le_exp (by positivity)
    have h1 := hdepth E (Real.exp (b₀ * z)) x ℓ hE1 hW1
      (hE.trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb₀1 hz0)))) x3
      (by
        calc (x : ℝ) ^ 2 ≤ Real.exp (k₂ * z) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) x4 2
          _ = Real.exp (2 * k₂ * z) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
          _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb₀2 hz0)) hℓE
    rw [← hFdef] at h1
    exact h1.trans (Real.exp_le_exp.mpr (mul_exp_le hz1 ht.le))
  · -- one update for every branch
    exact hser L E F _ (by linarith [le_abs_self E₁]) hEdef.le hLE hF1
      (hT L J β E H hβ G ℓ N F ws us 0 (by linarith [le_abs_self A₂]) hlog hLE hGM (hG (le_max_left _ _))
        ((Nat.cast_le.mpr hsx).trans x8) hF l2 l3 hNE hF1 hbr hcirc)

end SmallTorus

/-! ### Theorem 1 with power slack -/

/-- **Theorem 1 with power slack for all tori**, from five statements that are hypotheses: the change of scale
with circuits (`CircuitScalesStatement`), circuits for the phases of the local updates (`FastPhases`), the
executor (`ExecTheorem`), the serial update (`SerialPreparationStatement`), and the expansion of all gates of
a branch on the whole torus (`TorusExpansions`). For every `κ > 0`, all `L`, `β ≥ 0` and `ε < 1/2` with
`E = log (2 L / ε) ≤ L ^ (2 - κ)` the minimum depth is at most
`exp (exp (C (1 + β J)³)) + C E / log (2 + E)`. -/
theorem slack_depth_of_inputs {q r₀ : ℕ} [NeZero q] (hS : 2 ≤ q → CircuitScalesStatement q r₀)
    (hP : 2 ≤ q → ∀ (p : ℕ) (c : ℝ), 0 < c → FastPhases q r₀ (sparseWeak p c)) (hX : 2 ≤ q → ExecTheorem q)
    (hU : 2 ≤ q → SerialPreparationStatement q) (hT : 2 ≤ q → TorusExpansions q r₀) :
    SlackDepthTheorem q r₀ := by
  refine slack_depth_of_cases (fun hq => ?_) (fun hq => smallAbove_of_inputs hq (hS hq) (hX hq) (hT hq))
    fun hq => smallBelow_of_inputs hq (hS hq) (hU hq) (hT hq)
  obtain ⟨p, c, hc, ha⟩ := circuitAmplitudes_of_scales hq (hS hq)
  obtain ⟨a₀, -, h⟩ := FastUpdates.exists_reachAbove ha (hP hq p c hc)
  exact ⟨a₀, h⟩

end GibbsDepth
