import GibbsDepth.MarkovShields

/-!
# The separation theorem with two scales and a reference state (Sections 12.5, 13.3 and 14.4-14.6)

The separation theorem of `GibbsDepth.SeparationTwoScale` completes a partially matched strip with the data
`StripSplit`: the common region is `C = M ∪ C'`, and the strip `M ∩ C'` avoids the sites `D₀` near the ends.
This file proves the same theorem with the reference density of Section 12.5, `Reg.StripReference`, which
has no such condition.

**Why this is needed for a ring.** By `StripSplit.avoid` and `M \ D₀ ⊆ Q` the strip lies in the accessible
part `Q` of `M`, whose levels are at most two, and it contains no near sites. Directly behind an opening the
levels are large, since the half height `H` is small there. `SeparationReference.mem_of_path` shows what
follows: if all sites of a path from the overlap to a site `x` of the interior are near the ends or have a
level above two, then `x ∈ D₀`. For a ring a path around an opening should have this property; this last
geometric step is argued by hand and not formalized. Then `D₀` contains the interior, while its size has to
be small. The reference state only needs a margin of the overlap inside `M`, and `M` may pass behind the
openings.

## Main results

* `SeparationReference.stripReference_lift_iff`: a reference state for a subfamily of registers is one for
  the larger family, and conversely.
* `pressure_le_of_twoScale_of_reference`: the counterpart of `pressure_le_of_twoScale'`, with explicit
  errors.
* `pressure_le_of_markovTwo_of_reference`: the hypotheses on correlations are Markov bounds only.
* `pressure_le_of_gaps_twoGroups_of_reference`: the version for the two groups of steps of Section 14.6,
  where the Markov bounds are needed for regions with a gap between their levels.

The error `ε` of the reference state enters as `2 Λ √ε`, where `Λ` bounds the size of the whole system.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace GibbsDepth

namespace SeparationReference
open Reg Registers Separation

/-! ### The strip cannot pass behind an opening -/

/-- **The obstruction to `StripSplit`.** Every term lies in `M` or in `C'`, the strip `M ∩ C'` avoids the
overlap and `D₀`, and the sites of `M` outside `D₀` lie in the accessible part `Q`, which has levels at most
two and whose near sites belong to `D₀`. Let `p` be a path from the overlap, with consecutive sites in a
common term. If every site of the path is in the overlap, near an end, or of level above two, then the path
stays in `M`, and its sites of level above two belong to `D₀`. -/
theorem mem_of_path {W 𝒥 ι : Type*} [Fintype W] [DecidableEq W] [DecidableEq 𝒥] {g : Sectors W 𝒥}
    {M C' D₀ Q Nr : Finset W} {E : Finset ι} {Sp : ι → Finset W} (hE : ∀ e ∈ E, Sp e ⊆ M ∨ Sp e ⊆ C')
    (avoid : Disjoint (M ∩ C') (g.A ∩ g.C ∪ D₀)) (hJQ : g.A ∩ g.C ⊆ Q) (hQM : Q ⊆ M) (hDQ : M \ D₀ ⊆ Q)
    (hQD : Q ∩ Nr ⊆ D₀) (hQ : ∀ x ∈ Q, g.lev x ≤ 2) {p : ℕ → W} {n : ℕ} (h0 : p 0 ∈ g.A ∩ g.C)
    (hstep : ∀ i < n, ∃ e ∈ E, p i ∈ Sp e ∧ p (i + 1) ∈ Sp e)
    (hp : ∀ i ≤ n, p i ∈ g.A ∩ g.C ∨ p i ∈ Nr ∨ 2 < g.lev (p i)) :
    ∀ i ≤ n, p i ∈ M ∧ (2 < g.lev (p i) → p i ∈ D₀) := by
  have high : ∀ x ∈ M, 2 < g.lev x → x ∈ D₀ := fun x hx h => by
    by_contra h1
    exact absurd (hQ x (hDQ (mem_sdiff.mpr ⟨hx, h1⟩))) (not_le.mpr h)
  intro i
  induction i with
  | zero => exact fun _ => ⟨hQM (hJQ h0), high _ (hQM (hJQ h0))⟩
  | succ i ih =>
    intro hi
    obtain ⟨hM, -⟩ := ih (by omega)
    obtain ⟨e, he, h1, h2⟩ := hstep i (by omega)
    suffices p (i + 1) ∈ M from ⟨this, high _ this⟩
    rcases hE e he with h3 | h3
    · exact h3 h2
    · -- otherwise the previous site would lie in the strip
      have h4 : p i ∉ g.A ∩ g.C ∪ D₀ := disjoint_left.mp avoid (mem_inter.mpr ⟨hM, h3 h1⟩)
      rw [mem_union, not_or] at h4
      have h5 : p i ∈ Q := hDQ (mem_sdiff.mpr ⟨hM, h4.2⟩)
      rcases hp i (by omega) with h6 | h6 | h6
      · exact absurd h6 h4.1
      · exact absurd (hQD (mem_inter.mpr ⟨h5, h6⟩)) h4.2
      · exact absurd (hQ _ h5) (not_le.mpr h6)

/-! ### The reference state in another family of registers -/

section Lift
variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {R : ι → Type*}
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] (φ : ι' ↪ ι) {A B : Finset ι'} {S T U : Finset ι}

/-- A matrix between two regions of a subfamily, as a matrix between their images. -/
def liftRect {A B : Finset ι'} (hS : A.map φ = S) (hT : B.map φ = T)
    (M : Matrix (Reg.Part (fun j => R (φ j)) A) (Reg.Part (fun j => R (φ j)) B) ℂ) :
    Matrix (Reg.Part R S) (Reg.Part R T) ℂ :=
  M.submatrix (mapPart φ hS).symm (mapPart φ hT).symm

theorem liftRect_gram (hS : A.map φ = S) (hT : B.map φ = T)
    (M : Matrix (Reg.Part (fun j => R (φ j)) A) (Reg.Part (fun j => R (φ j)) B) ℂ) :
    (liftRect (R := R) φ hS hT M)ᴴ * liftRect φ hS hT M = lift φ hT (Mᴴ * M) :=
  submatrix_mul_equiv Mᴴ M _ _ _

theorem liftRect_conj (hS : A.map φ = S) (hT : B.map φ = T)
    (M : Matrix (Reg.Part (fun j => R (φ j)) A) (Reg.Part (fun j => R (φ j)) B) ℂ)
    (X : Matrix (Reg.Part (fun j => R (φ j)) B) (Reg.Part (fun j => R (φ j)) B) ℂ) :
    liftRect (R := R) φ hS hT M * lift φ hT X * (liftRect φ hS hT M)ᴴ = lift φ hS (M * X * Mᴴ) := by
  have h1 : liftRect (R := R) φ hS hT M * lift φ hT X = liftRect φ hS hT (M * X) :=
    submatrix_mul_equiv M X _ _ _
  rw [h1]
  exact submatrix_mul_equiv (M * X) Mᴴ _ _ _

theorem trNorm_lift (hS : A.map φ = S)
    (M : Matrix (Reg.Part (fun j => R (φ j)) A) (Reg.Part (fun j => R (φ j)) A) ℂ) :
    trNorm (lift (R := R) φ hS M) = trNorm M := Reg.trNorm_submatrix _ _

theorem lift_isHermitian_iff (hS : A.map φ = S)
    {M : Matrix (Reg.Part (fun j => R (φ j)) A) (Reg.Part (fun j => R (φ j)) A) ℂ} :
    (lift (R := R) φ hS M).IsHermitian ↔ M.IsHermitian :=
  ⟨fun h => unlift_lift (R := R) φ hS M ▸ unlift_isHermitian φ hS h, lift_isHermitian φ hS⟩

/-- The averages of Eq. (286) commute with the passage to a larger family of registers. -/
theorem lift_averageOut (hS : A.map φ = S) (hT : B.map φ = T) (h : A ⊆ B) (h' : S ⊆ T)
    (X : Matrix (Reg.Part (fun j => R (φ j)) B) (Reg.Part (fun j => R (φ j)) B) ℂ) :
    lift (R := R) φ hT (averageOut h X) = averageOut h' (lift φ hT X) := by
  have h1 : (B \ A).map φ = T \ S := by rw [map_sdiff, hT, hS]
  have h2 : Fintype.card (Reg.Part (fun j => R (φ j)) (B \ A)) = Fintype.card (Reg.Part R (T \ S)) :=
    Fintype.card_congr (mapPart φ h1)
  rw [averageOut, averageOut, lift_placeSub φ hS hT h h', lift_smul, lift_margSub φ hS hT h h', h2]

variable {C M J D₀ : Finset ι'} {C' M' J' D₀' : Finset ι}

/-- **A reference state of a subfamily of registers is a reference state in the larger family, and
conversely.** -/
theorem stripReference_lift_iff (hC : C.map φ = C') (hM : M.map φ = M') (hJ : J.map φ = J')
    (hD : D₀.map φ = D₀') {h1 : M ⊆ C} {h3 : J ⊆ M} (h1' : M' ⊆ C') (h3' : J' ⊆ M')
    {Kc ℓ : Matrix (Reg.Part (fun j => R (φ j)) C) (Reg.Part (fun j => R (φ j)) C) ℂ}
    {ℓM : Matrix (Reg.Part (fun j => R (φ j)) M) (Reg.Part (fun j => R (φ j)) M) ℂ} {κ : Type*} [Fintype κ]
    {T : κ → Matrix (Reg.Part (fun j => R (φ j)) C) (Reg.Part (fun j => R (φ j)) M) ℂ} {ε Λ Λ₀ : ℝ} :
    StripReference (R := R) h1' h3' D₀' (lift φ hC Kc) (lift φ hC ℓ) (lift φ hM ℓM)
      (fun a => liftRect φ hC hM (T a)) ε Λ Λ₀ ↔ StripReference h1 h3 D₀ Kc ℓ ℓM T ε Λ Λ₀ := by
  have hS : (M \ D₀).map φ = M' \ D₀' := by rw [map_sdiff, hM, hD]
  -- the identities behind the fields
  have e1 : (NormedSpace.exp (lift (R := R) φ hC ℓ)).trace = (NormedSpace.exp ℓ).trace := by
    rw [exp_lift, trace_lift]
  have e2 : NormedSpace.exp (lift (R := R) φ hM ℓM) = margSub h1' (NormedSpace.exp (lift φ hC ℓ)) ↔
      NormedSpace.exp ℓM = margSub h1 (NormedSpace.exp ℓ) := by
    rw [exp_lift, exp_lift, ← lift_margSub φ hM hC h1 h1']
    exact (lift_injective φ hM).eq_iff
  have e3 : ‖lift (R := R) φ hC ℓ + lift φ hC Kc + (pressure (lift (R := R) φ hC Kc) : ℂ) • 1‖ =
      ‖ℓ + Kc + (pressure Kc : ℂ) • 1‖ := by
    rw [pressure_lift, ← lift_one (R := R) φ hC, ← lift_smul, ← lift_add, ← lift_add, norm_lift]
  have e4 : ∑ a, (liftRect (R := R) φ hC hM (T a))ᴴ * liftRect φ hC hM (T a) =
      lift φ hM (∑ a, (T a)ᴴ * T a) := by
    rw [lift_sum]
    exact sum_congr rfl fun a _ => liftRect_gram φ hC hM (T a)
  have e5 : ∀ X, ∑ a, liftRect (R := R) φ hC hM (T a) * lift φ hM X * (liftRect φ hC hM (T a))ᴴ =
      lift φ hC (∑ a, T a * X * (T a)ᴴ) := fun X => by
    rw [lift_sum]
    exact sum_congr rfl fun a _ => liftRect_conj φ hC hM (T a) X
  have e6 : ∀ X, trNorm (margSub (h3'.trans h1')
      (∑ a, liftRect (R := R) φ hC hM (T a) * lift φ hM X * (liftRect φ hC hM (T a))ᴴ) -
        margSub h3' (lift φ hM X)) =
      trNorm (margSub (h3.trans h1) (∑ a, T a * X * (T a)ᴴ) - margSub h3 X) := fun X => by
    rw [e5, ← lift_margSub φ hJ hC (h3.trans h1), ← lift_margSub φ hJ hM h3, ← lift_sub, trNorm_lift]
  have e7 : ‖lift (R := R) φ hM ℓM - averageOut (sdiff_subset : M' \ D₀' ⊆ M') (lift φ hM ℓM)‖ =
      ‖ℓM - averageOut (sdiff_subset : M \ D₀ ⊆ M) ℓM‖ := by
    rw [← lift_averageOut φ hS hM sdiff_subset, ← lift_sub, norm_lift]
  have e8 : ∑ i ∈ D₀', Real.log (Fintype.card (R i)) =
      ∑ i ∈ D₀, Real.log (Fintype.card (R (φ i))) := by rw [← hD, sum_map]
  constructor
  · intro h
    exact
    { herm := (lift_isHermitian_iff φ hC).mp h.herm
      herm_marg := (lift_isHermitian_iff φ hM).mp h.herm_marg
      trace_eq := e1.symm.trans h.trace_eq
      exp_marg := e2.mp h.exp_marg
      log_le := e3.symm.le.trans h.log_le
      kraus := lift_injective (R := R) φ hM (by rw [← e4, lift_one]; exact h.kraus)
      recover := lift_injective (R := R) φ hC (by rw [← e5, ← exp_lift, ← exp_lift]; exact h.recover)
      keep := fun X hX => (e6 X).symm.le.trans (h.keep _ (isDensity_lift φ hM hX))
      log_marg_le := (norm_lift (R := R) φ hM ℓM).symm.le.trans h.log_marg_le
      log_average_le := e7.symm.le.trans h.log_average_le
      dim_le := e8.symm.le.trans h.dim_le }
  · intro h
    exact
    { herm := (lift_isHermitian_iff φ hC).mpr h.herm
      herm_marg := (lift_isHermitian_iff φ hM).mpr h.herm_marg
      trace_eq := e1.trans h.trace_eq
      exp_marg := e2.mpr h.exp_marg
      log_le := e3.le.trans h.log_le
      kraus := by rw [e4, h.kraus, lift_one]
      recover := by rw [exp_lift, e5, h.recover, exp_lift]
      keep := fun X hX => by
        have h4 := e6 (unlift φ hM X)
        rw [lift_unlift] at h4
        exact h4.le.trans (h.keep _ (isDensity_unlift φ hM hX))
      log_marg_le := (norm_lift (R := R) φ hM ℓM).le.trans h.log_marg_le
      log_average_le := e7.le.trans h.log_average_le
      dim_le := e8.le.trans h.dim_le }

omit [Fintype ι'] [DecidableEq ι'] in
/-- Larger bounds for the sizes and for the error. -/
theorem stripReference_mono {C M J D₀ : Finset ι} {h1 : M ⊆ C} {h3 : J ⊆ M}
    {Kc ℓ : Matrix (Reg.Part R C) (Reg.Part R C) ℂ} {ℓM : Matrix (Reg.Part R M) (Reg.Part R M) ℂ}
    {κ : Type*} [Fintype κ] {T : κ → Matrix (Reg.Part R C) (Reg.Part R M) ℂ} {ε ε' Λ Λ' Λ₀ Λ₀' : ℝ}
    (h : StripReference h1 h3 D₀ Kc ℓ ℓM T ε Λ Λ₀) (hε : ε ≤ ε') (hΛ : Λ ≤ Λ') (hΛ₀ : Λ₀ ≤ Λ₀') :
    StripReference h1 h3 D₀ Kc ℓ ℓM T ε' Λ' Λ₀' :=
  { h with
    log_le := h.log_le.trans hε
    keep := fun X hX => (h.keep X hX).trans hε
    log_marg_le := h.log_marg_le.trans hΛ
    log_average_le := h.log_average_le.trans hΛ₀
    dim_le := h.dim_le.trans hΛ₀ }

end Lift

end SeparationReference


/-! ### The separation theorem -/

section TwoScales
open Reg Separation SeparationTwoScale SeparationReference
variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {n₁ n₂ : ℕ}
  {S : W → Type} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] [∀ x, Nonempty (S x)] {g : Sectors W 𝒥}
  {v : SweepLevels (n₁ + n₂)} {Kp Km : Matrix (Reg.Part S g.A) (Reg.Part S g.A) ℂ}
  {Kc : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ} {Nr D₀ Q M : Finset W}
  {η η₀ H₀ Λ Λ₀ Λ₁ ε₀ ε₀' ε₁ ε₁' : ℝ}

/-- **The separation theorem with two scales and a reference state**, with the errors in explicit form. This
is `pressure_le_of_twoScale'` with the reference density of Section 12.5 in place of a strip that is tested
to full accuracy. The set `M` contains a margin of the overlap in `C`, and its sites outside `D₀` are
accessible. -/
theorem pressure_le_of_twoScale_of_reference
    (h : g.TwoScale v Kp Km Kc Nr D₀ Q η η₀ H₀ Λ Λ₀ Λ₁ ε₀ ε₀' ε₁ ε₁')
    (hMC : M ⊆ g.C) (hJQ : g.A ∩ g.C ⊆ Q) (hQM : Q ⊆ M) (hDQ : M \ D₀ ⊆ Q)
    (hQ : ∀ x ∈ Q, g.lev x ≤ 6) {ℓ : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ}
    {ℓM : Matrix (Reg.Part S M) (Reg.Part S M) ℂ} {κ₀ : Type*} [Fintype κ₀]
    {T : κ₀ → Matrix (Reg.Part S g.C) (Reg.Part S M) ℂ} {ε : ℝ}
    (hs : StripReference hMC (hJQ.trans hQM) D₀ Kc ℓ ℓM T ε Λ Λ₀) (hε₁ : 0 ≤ ε₁) (hε₁' : 0 ≤ ε₁') :
    pressure (place g.A Km + place g.C Kc) - η₀ - η -
      (Λ₁ * ((4 * Λ / 2 ^ n₁ + 8 * Λ₀) / 2 ^ n₂ + 448 * Λ₀ ^ 3 * ε₀ ^ (1 / 6 : ℝ) + 2 * ε₁) +
        Λ₁ * (1568 * Λ ^ 3 * ε₀' ^ (1 / 6 : ℝ) + 2 * ε₁') +
        24 * (2 * Λ * √ε + Λ₀ * (Λ₁ * √(2 * ε₁)) ^ (1 / 4 : ℝ) + 2 * Λ * √(Λ₁ * √(2 * ε₁')) +
          4 * Λ ^ 2 / √H₀)) ≤ pressure (place g.A Kp + place g.C Kc) := by
  have hΛ := h.one_le
  have hΛ0 : 0 ≤ Λ := by linarith
  have hΛ₀ := h.near_one
  have hΛ₁ := h.sectors_one
  have hK : (place g.A Km + place g.C Kc).IsHermitian :=
    (isHermitian_place h.Km_herm).add (isHermitian_place h.Kc_herm)
  have hσd : IsDensity (g.gibbs Km Kc) := isDensity_gibbsState hK
  -- the paired information
  have hpair : ∀ {N N' : Finset W} {a b : ℝ}, N ⊆ N' → bufferInfo (g.gibbs Km Kc) N N' ≤ a →
      bufferInfo (g.gibbs Km Kc) (N \ Nr) N' ≤ b →
      cmi (canonical (g.gibbs Km Kc)) (both N) (both N'ᶜ) (orig (N' \ N)) ≤
        112 * Λ₀ ^ 3 * a ^ (1 / 6 : ℝ) + 224 * Λ ^ 3 * b ^ (1 / 6 : ℝ) := fun hN h1 h2 =>
    cmi_canonical_buffer_le' hσd hN hΛ₀ h.near_size h.site_dim h.dim_le h.near_dim h1 h2
  have hVC : g.V ⊆ g.C := fun x hx => by simp at hx ⊢; linarith
  have hε₀ : 0 ≤ ε₀ := (bufferInfo_nonneg hσd hVC).trans h.markov_overlap
  have hε₀' : 0 ≤ ε₀' := (bufferInfo_nonneg hσd (sdiff_subset.trans hVC)).trans h.markov_overlap_far
  set a := ε₀ ^ (1 / 6 : ℝ) with ha
  set b := ε₀' ^ (1 / 6 : ℝ) with hb
  have ha0 : 0 ≤ a := Real.rpow_nonneg hε₀ _
  have hb0 : 0 ≤ b := Real.rpow_nonneg hε₀' _
  set μ := 112 * Λ₀ ^ 3 * a + 224 * Λ ^ 3 * b with hμ
  set μ' := 336 * Λ ^ 3 * b with hμ'
  have hμ0 : 0 ≤ μ := by positivity
  have hμ0' : 0 ≤ μ' := by positivity
  have hstep : ∀ i, ∀ k < n₁ + n₂, g.block i (v.p₁ k) (v.q₀ k) ⊆ g.block i (v.p₀ k) (v.q₁ k) := by
    intro i k hk x hx
    have va := v.left_le k hk
    have vb := v.right_le k hk
    simp at hx ⊢
    exact ⟨hx.1, by linarith, by linarith⟩
  have hY : ∀ i, {x ∈ Q | g.sec x = i} ⊆ g.block i (-6) 6 := fun i x hx => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hx
    have h3 := hQ x h1
    have h4 := hMC (hQM h1)
    simp at h4 ⊢
    exact ⟨h2, by linarith, by linarith⟩
  obtain ⟨κ, _, κ', _, ω, hF, hcost, hpr, hpr', hsites⟩ := exists_state (v := v)
    (Ex := fun k => if k < n₁ then Nr else ∅)
    (Y := fun i => {x ∈ Q | g.sec x = i}) (Y' := fun i => {x ∈ Q | g.sec x = i} \ D₀) (cA := μ) (cB := μ)
    (c₁ := μ' + 4 * Λ₀ + ε₁') (c₂ := μ + ε₁) (e := fun k => if k < n₁ then μ' else μ)
    (e' := fun k => if k < n₁ then ε₁' else ε₁) (l := fun k => if k < n₁ then Λ₀ else 0) (n₁ := n₁)
    h.toComparison rfl (Nat.le_add_right _ _) hY (fun i => sdiff_subset.trans (hY i)) h.privacy
    (fun i k hk => by
      dsimp only
      split_ifs with hk1
      · exact h.detector_far i k hk1
      · rw [sdiff_empty]
        exact h.detector_full i k (not_lt.mp hk1) hk)
    (hpair hVC h.markov_overlap h.markov_overlap_far)
    (fun i => hpair (fun x hx => by simp at hx ⊢; exact ⟨hx.1, by linarith, by linarith⟩)
      (h.markov_copies i) (h.markov_copies_far i))
    (fun i k hk => by
      dsimp only
      split_ifs with hk1
      · have h1 := h.markov_far i k hk
        have h2 : Λ₀ ^ 3 ≤ Λ ^ 3 := pow_le_pow_left₀ (by linarith) h.near_size 3
        refine (hpair (a := ε₀') (b := ε₀') (sdiff_subset.trans (hstep i k hk)) h1
          (by rw [Finset.sdiff_idem]; exact h1)).trans ?_
        rw [← hb, hμ']
        nlinarith
      · rw [sdiff_empty]
        exact hpair (hstep i k hk) (h.markov_full i k (not_lt.mp hk1) hk) (h.markov_far i k hk))
    (fun k _ => by
      dsimp only
      split_ifs
      · exact h.near_dim
      · simp)
    (by positivity) (by positivity)
    (fun k hk => by
      dsimp only
      rw [if_pos hk, if_pos hk, if_pos hk])
    (fun k _ hk => by
      dsimp only
      rw [if_neg (not_lt.mpr hk), if_neg (not_lt.mpr hk), if_neg (not_lt.mpr hk)]
      linarith)
  -- the trace defects
  have hdef : ∀ {Y : 𝒥 → Finset W} {E : 𝒥 → Finset (Regs W 𝒥 (n₁ + n₂))} {ε : ℝ},
      (∀ i, E i = up (orig (Y i))) → (∀ i, E i ⊆ (overlap g (n₁ + n₂)).G i) →
      (∀ i, cmi ω (up (orig (Y i))) ((overlap g (n₁ + n₂)).N i) (overlap g (n₁ + n₂)).Rec ≤ ε) →
      (overlap g (n₁ + n₂)).defect ω E ≤ Λ₁ * √(2 * ε) := by
    intro Y E ε hE hG h1
    refine (Overlap.defect_le hF.dens hF.classical hG).trans ?_
    have h2 : ∀ i ∈ (univ : Finset 𝒥), √(2 * cmi ω (E i) ((overlap g (n₁ + n₂)).N i)
        (overlap g (n₁ + n₂)).Rec) ≤ √(2 * ε) := by
      intro i _
      rw [hE]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h1 i) zero_le_two)
    refine (sum_le_card_nsmul _ _ _ h2).trans ?_
    rw [nsmul_eq_mul, card_univ]
    exact mul_le_mul_of_nonneg_right h.sectors_le (Real.sqrt_nonneg _)
  have hE : ∀ i, (overlap g (n₁ + n₂)).G i ∩ up (orig Q) = up (orig {x ∈ Q | g.sec x = i}) := by
    intro i
    ext z
    rcases z with ⟨x, c⟩ | r
    · have h3 := hQ x
      have h4 : x ∈ Q → -1 ≤ g.lev x := fun h => by simpa using hMC (hQM h)
      simp [Overlap.G, overlap]
      grind
    · simp
  have hE' : ∀ i, ((overlap g (n₁ + n₂)).G i ∩ up (orig Q)) \ up (orig D₀) =
      up (orig ({x ∈ Q | g.sec x = i} \ D₀)) := by
    intro i
    rw [hE]
    ext z
    rcases z with ⟨x, c⟩ | r
    · simp
      grind
    · simp
  have d1 := hdef hE (fun i => inter_subset_left) hpr
  have d2 := hdef hE' (fun i => sdiff_subset.trans inter_subset_left) hpr'
  -- the split of the strip in the large family
  have hJ1 : (g.A ∩ g.C).map (side false) = orig g.A ∩ orig g.C := map_inter _ _
  have hJ2 : (orig g.A ∩ orig g.C).map (Function.Embedding.inl : W × Bool ↪ Regs W 𝒥 (n₁ + n₂)) =
      (overlap g (n₁ + n₂)).A ∩ (overlap g (n₁ + n₂)).C := map_inter _ _
  have hup : ∀ {X Y : Finset W}, X ⊆ Y → (up (orig X) : Finset (Regs W 𝒥 (n₁ + n₂))) ⊆ up (orig Y) :=
    fun h => map_subset_map.mpr (map_subset_map.mpr h)
  have hJQ' : (overlap g (n₁ + n₂)).A ∩ (overlap g (n₁ + n₂)).C ⊆ up (orig Q) := by
    rw [← hJ2, ← hJ1]
    exact hup hJQ
  have hMC' : up (orig M) ⊆ (overlap g (n₁ + n₂)).C := hup hMC
  have r1 := (stripReference_lift_iff (R := Doubled S) (side false) (C := g.C) (M := M) (J := g.A ∩ g.C)
    (D₀ := D₀) (C' := orig g.C) (M' := orig M) (J' := orig g.A ∩ orig g.C) (D₀' := orig D₀)
    rfl rfl hJ1 rfl (map_subset_map.mpr hMC) (hJ1 ▸ map_subset_map.mpr (hJQ.trans hQM))).mpr hs
  have r2 := (stripReference_lift_iff (R := Fam S κ κ') Function.Embedding.inl (C := orig g.C) (M := orig M)
    (J := orig g.A ∩ orig g.C) (D₀ := orig D₀) (C' := (overlap g (n₁ + n₂)).C)
    (M' := up (orig M)) (J' := (overlap g (n₁ + n₂)).A ∩ (overlap g (n₁ + n₂)).C)
    (D₀' := up (orig D₀)) rfl rfl hJ2 rfl hMC' (hJQ'.trans (hup hQM))).mpr r1
  have r3 := stripReference_mono r2 le_rfl (show Λ ≤ 2 * Λ by linarith) le_rfl
  have key : pressure (place g.A Km + place g.C Kc) - η₀ - η - (overlap g (n₁ + n₂)).cost ω -
      24 * (Λ₀ * (Λ₁ * √(2 * ε₁)) ^ (1 / 4 : ℝ) + 2 * Λ * √(Λ₁ * √(2 * ε₁')) + 2 * Λ * √ε +
        (2 * Λ) ^ 2 / √H₀) ≤ pressure (place g.A Kp + place g.C Kc) := by
    rw [← pressure_big (κ := κ) (κ' := κ') (n := n₁ + n₂) Km Kc,
      ← pressure_big (κ := κ) (κ' := κ') (n := n₁ + n₂) Kp Kc]
    refine pressure_le_of_fields_of_reference hF (M := up (orig M)) (Q := up (orig Q)) (D₀ := up (orig D₀))
      hMC' hJQ' (hup hQM) ?_ ?_ r3 hΛ₀ ?_ d1 d2
    · intro z hz
      rcases z with ⟨x, c⟩ | r
      · simp at hz
        have h3 := hQ x hz.1
        simp [Overlap.S, Overlap.E, overlap, hz.2]
        by_cases h4 : g.lev x ≤ 1
        · exact Or.inl h4
        · exact Or.inr ⟨by linarith, by linarith⟩
      · simp at hz
    · intro z hz
      rcases z with ⟨x, c⟩ | r
      · simp at hz ⊢
        exact ⟨hDQ (mem_sdiff.mpr ⟨hz.1.1, fun h => by simpa [hz.1.2] using hz.2 h⟩), hz.1.2⟩
      · simp at hz
    · exact (hsites Q).trans (margSub_gibbs_big Km Kc _).symm
  -- collect the errors
  have p1 : (0 : ℝ) < 2 ^ n₁ := by positivity
  have p2 : (1 : ℝ) ≤ 2 ^ n₂ := one_le_pow₀ (by norm_num)
  have hc₁ : (μ' + 4 * Λ₀ + ε₁') / 2 ^ n₂ ≤ 4 * Λ₀ / 2 ^ n₂ + (μ' + ε₁') := by
    have h1 : (μ' + ε₁') / 2 ^ n₂ ≤ μ' + ε₁' := div_le_self (by linarith) p2
    have h2 : (μ' + 4 * Λ₀ + ε₁') / 2 ^ n₂ = 4 * Λ₀ / 2 ^ n₂ + (μ' + ε₁') / 2 ^ n₂ := by ring
    linarith
  have k1 : (Fintype.card 𝒥 : ℝ) * (μ + (4 * Λ / 2 ^ (n₁ + n₂) +
      2 * (μ' + 4 * Λ₀ + ε₁') / 2 ^ (n₁ + n₂ - n₁) + 2 * (μ + ε₁))) ≤
      Λ₁ * (3 * μ + (4 * Λ / 2 ^ n₁ + 8 * Λ₀) / 2 ^ n₂ + 2 * (μ' + ε₁') + 2 * ε₁) := by
    have h1 : 0 ≤ 4 * Λ / 2 ^ (n₁ + n₂) := by positivity
    have h2 : 0 ≤ 2 * (μ' + 4 * Λ₀ + ε₁') / 2 ^ (n₁ + n₂ - n₁) := by positivity
    refine (mul_le_mul_of_nonneg_right h.sectors_le (by linarith)).trans
      (mul_le_mul_of_nonneg_left ?_ (by linarith))
    have h3 : 4 * Λ / 2 ^ (n₁ + n₂) = 4 * Λ / 2 ^ n₁ / 2 ^ n₂ := by rw [pow_add, div_div]
    have h4 : (4 * Λ / 2 ^ n₁ + 8 * Λ₀) / 2 ^ n₂ = 4 * Λ / 2 ^ n₁ / 2 ^ n₂ + 2 * (4 * Λ₀ / 2 ^ n₂) := by ring
    have h5 : 2 * (μ' + 4 * Λ₀ + ε₁') / 2 ^ (n₁ + n₂ - n₁) = 2 * ((μ' + 4 * Λ₀ + ε₁') / 2 ^ n₂) := by
      rw [Nat.add_sub_cancel_left, mul_div_assoc]
    rw [h3, h4, h5]
    linarith
  have k2 : μ ≤ Λ₁ * μ := le_mul_of_one_le_left hμ0 hΛ₁
  have k3 : Λ₁ * (3 * μ + (4 * Λ / 2 ^ n₁ + 8 * Λ₀) / 2 ^ n₂ + 2 * (μ' + ε₁') + 2 * ε₁) + Λ₁ * μ =
      Λ₁ * ((4 * Λ / 2 ^ n₁ + 8 * Λ₀) / 2 ^ n₂ + 448 * Λ₀ ^ 3 * a + 2 * ε₁) +
        Λ₁ * (1568 * Λ ^ 3 * b + 2 * ε₁') := by
    rw [hμ, hμ']
    ring
  have k4 : (2 * Λ) ^ 2 / √H₀ = 4 * Λ ^ 2 / √H₀ := by ring
  rw [k4] at key
  linarith

/-- The hypotheses are checked with Markov bounds only. The error of the reference enters through its square
root, multiplied by the size `Λ` of the whole system. -/
theorem pressure_le_of_markovTwo_of_reference {N : 𝒥 → ℕ → Finset W}
    (h : g.MarkovTwo v Kp Km Kc Nr D₀ Q N η η₀ H₀ Λ Λ₀ Λ₁ ε₀ ε₀')
    (hMC : M ⊆ g.C) (hJQ : g.A ∩ g.C ⊆ Q) (hQM : Q ⊆ M) (hDQ : M \ D₀ ⊆ Q)
    (hQ : ∀ x ∈ Q, g.lev x ≤ 6) {ℓ : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ}
    {ℓM : Matrix (Reg.Part S M) (Reg.Part S M) ℂ} {κ₀ : Type*} [Fintype κ₀]
    {T : κ₀ → Matrix (Reg.Part S g.C) (Reg.Part S M) ℂ} {ε : ℝ}
    (hs : StripReference hMC (hJQ.trans hQM) D₀ Kc ℓ ℓM T ε Λ Λ₀) :
    pressure (place g.A Km + place g.C Kc) - η₀ - η -
      8000 * (2 * Λ * √ε + Λ₁ * ((Λ / 2 ^ n₁ + Λ₀) / 2 ^ n₂) +
        Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λ) * ε₀ ^ (1 / 112000 : ℝ) +
        Λ ^ 5 * (ε₀' ^ (1 / 112000 : ℝ) + 1 / √H₀)) ≤ pressure (place g.A Kp + place g.C Kc) := by
  have hΛ := h.one_le
  have hΛ₀ := h.near_one
  have hΛ₁ := h.sectors_one
  have hH := h.field_pos
  obtain ⟨h0, h0'⟩ := h.nonneg
  have hη' : 0 ≤ 2 * Λ * √ε := by positivity
  have hlog : 0 ≤ Real.log Λ := Real.log_nonneg hΛ
  have a1 : 0 ≤ ε₀ ^ (1 / 112000 : ℝ) := Real.rpow_nonneg h0 _
  have a2 : 0 ≤ ε₀' ^ (1 / 112000 : ℝ) := Real.rpow_nonneg h0' _
  have a3 : 0 ≤ 1 / √H₀ := by positivity
  by_cases h1 : ε₀' ≤ 1
  · have hm := h.capped
    have hm0 : 0 ≤ min ε₀ (ε₀' + 2 * Λ₀) := hm.nonneg.1
    have key := pressure_le_of_twoScale_of_reference hm.twoScale hMC hJQ hQM hDQ hQ hs (by positivity)
      (by positivity)
    have k1 := MarkovShields.two_scale_sum (n₁ := n₁) (n₂ := n₂) hΛ₀ h.near_size hΛ₁ h.sectors_size hm0
      ((min_le_right _ _).trans (by linarith)) h0' h1 hη' hH
    have k2 : min ε₀ (ε₀' + 2 * Λ₀) ^ (1 / 112000 : ℝ) ≤ ε₀ ^ (1 / 112000 : ℝ) :=
      Real.rpow_le_rpow hm0 (min_le_left _ _) (by norm_num)
    have k3 : Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λ) * min ε₀ (ε₀' + 2 * Λ₀) ^ (1 / 112000 : ℝ) ≤
        Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λ) * ε₀ ^ (1 / 112000 : ℝ) := by gcongr
    set y := 2 * Λ * √ε + Λ₀ * (Λ₁ * √(2 * (1000 * Λ₀ ^ 2 * (1 + Real.log Λ) *
      min ε₀ (ε₀' + 2 * Λ₀) ^ (1 / 14000 : ℝ) + 1000 * Λ ^ 3 * ε₀' ^ (1 / 14000 : ℝ)))) ^ (1 / 4 : ℝ) +
        2 * Λ * √(Λ₁ * √(2 * (100 * Λ ^ 3 * ε₀' ^ (1 / 2000 : ℝ)))) + 4 * Λ ^ 2 / √H₀ with hy
    have hy0 : 0 ≤ y := by positivity
    linarith
  · have key := crude_le h.toComparison
    have b1 : 1 ≤ ε₀' ^ (1 / 112000 : ℝ) := Real.one_le_rpow (not_le.mp h1).le (by norm_num)
    have p1 : Λ ≤ Λ ^ 5 := le_self_pow₀ hΛ (by norm_num)
    have b2 : Λ ^ 5 * 1 ≤ Λ ^ 5 * (ε₀' ^ (1 / 112000 : ℝ) + 1 / √H₀) := by
      gcongr
      linarith
    have b3 : 0 ≤ Λ₁ * ((Λ / 2 ^ n₁ + Λ₀) / 2 ^ n₂) := by positivity
    have b4 : 0 ≤ Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λ) * ε₀ ^ (1 / 112000 : ℝ) := by positivity
    linarith

/-- **The separation theorem with two scales, the two groups of steps of Section 14.6 and a reference state,
from level gaps.** This is `pressure_le_of_gaps_twoGroups` with the reference density of Section 12.5 in place
of `StripSplit`. The set `M` contains a margin of the overlap `g.A ∩ g.C` in `g.C`. Outside `D₀` it has levels
at most two. No condition links `D₀` to the outer boundary of `M`, so `M` may pass behind the openings. -/
theorem pressure_le_of_gaps_twoGroups_of_reference (h : g.Comparison Kp Km Kc η η₀ H₀ Λ) (h1 : 1 ≤ Λ₀)
    (h2 : Λ₀ ≤ Λ) (h3 : ∑ x ∈ Nr, Real.log (Fintype.card (S x)) ≤ Λ₀)
    (h4 : ∀ x, Real.log (Fintype.card (S x)) ≤ Λ₀) (h5 : 1 ≤ Λ₁) (h6 : Λ₁ ≤ Λ)
    (h7 : (Fintype.card 𝒥 : ℝ) ≤ Λ₁) (hUV : bufferInfo (g.gibbs Km Kc) g.V g.C ≤ ε₀)
    (hUV' : bufferInfo (g.gibbs Km Kc) (g.V \ Nr) g.C ≤ ε₀')
    (hM : ∀ (i : 𝒥) (N N' : Finset W), N ⊆ N' → N' ⊆ g.block i (-10) 20 → g.Gap (1 / (3 * n₂)) N N' →
      bufferInfo (g.gibbs Km Kc) N N' ≤ ε₀)
    (hM' : ∀ (i : 𝒥) (N N' : Finset W), N ⊆ N' → N' ⊆ g.block i (-10) 20 → Disjoint N Nr →
      g.Gap (min (1 / (3 * n₁)) (1 / (3 * n₂))) N N' → bufferInfo (g.gibbs Km Kc) N N' ≤ ε₀')
    (hMC : M ⊆ g.C) (hJQ : g.A ∩ g.C ⊆ Q) (hQM : Q ⊆ M) (hDQ : M \ D₀ ⊆ Q) (hQD : Q ∩ Nr ⊆ D₀)
    (hQ : ∀ x ∈ Q, g.lev x ≤ 2) {ℓ : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ}
    {ℓM : Matrix (Reg.Part S M) (Reg.Part S M) ℂ} {κ₀ : Type*} [Fintype κ₀]
    {T : κ₀ → Matrix (Reg.Part S g.C) (Reg.Part S M) ℂ} {ε : ℝ}
    (hs : StripReference hMC (hJQ.trans hQM) D₀ Kc ℓ ℓM T ε Λ Λ₀) :
    pressure (place g.A Km + place g.C Kc) - η₀ - η -
      8000 * (2 * Λ * √ε + Λ₁ * ((Λ / 2 ^ n₁ + Λ₀) / 2 ^ n₂) +
        Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λ) * ε₀ ^ (1 / 112000 : ℝ) +
        Λ ^ 5 * (ε₀' ^ (1 / 112000 : ℝ) + 1 / √H₀)) ≤ pressure (place g.A Kp + place g.C Kc) :=
  pressure_le_of_markovTwo_of_reference (.of_gaps (v := SweepLevels.twoGroups n₁ n₂) h h1 h2 h3 h4 h5 h6 h7
      (fun x hx => ⟨Sectors.mem_C.mp (hMC (hQM hx)), hQ x hx⟩) hQD (MarkovShields.one_div_three_mul_le n₂)
      ((min_le_right _ _).trans (MarkovShields.one_div_three_mul_le n₂))
      (fun _ hk _ => SweepLevels.stepGap_twoGroups_second n₂ hk)
      (fun k _ => SweepLevels.stepGap_twoGroups n₁ n₂ k) hUV hUV' hM hM')
    hMC hJQ hQM hDQ (fun x hx => (hQ x hx).trans (by norm_num)) hs

end TwoScales

end GibbsDepth
