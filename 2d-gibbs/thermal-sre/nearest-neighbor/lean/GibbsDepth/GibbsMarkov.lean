import GibbsDepth.LiebRobinson
import GibbsDepth.ManyStrips
import GibbsDepth.Separation
import GibbsDepth.StripSplit

/-!
# Lemmas 8 and 22 in the language of registers

The separation theorems in `GibbsDepth.Separation` and `GibbsDepth.SeparationTwoScale` use the information
`bufferInfo σ N N'` of a Gibbs state across the belt `N' \ N`, the pressure estimate `CompatiblePressure` of
Eq. (311), and the data `StripSplit` of Lemma 20. This file derives them from Lemma 8 and from Lemma 22. The
registers are spins with `q` levels on a finite set `W`, so the family of registers is `fun _ : W => Fin q`.
The Hamiltonian is a sum of terms `k e` for `e ∈ E`, and the term `k e` acts on the registers in `Sp e`.

## Hypotheses

The belt separates two disjoint ends `P` and `Q`. It consists of all other registers.

* `BufferDecay.SpinTerms P Q E k Sp κ b` are the hypotheses of Lemma 8. Terms inside one end are arbitrary and
  no term meets both ends. `spinTerms_of_belt` and `spinTerms_of_overlap` restate them for the belts `N' \ N`
  and `A ∩ C`.
* `BeltTerms dst P Q E k Sp κ r₀ b` adds what is needed for bounds in terms of a distance `dst`: the terms at
  the belt have diameter at most `r₀`, and the terms that cross from `P` into the belt have total norm at most
  `b` at every register of `P`.
* `OrdinaryTerms dst E k Sp ord κ r₀ b` is a Hamiltonian with ordinary terms and with arbitrary large terms.
  `OrdinaryTerms.belt` gives `BeltTerms` for all ends that have distance more than `r₀`, if every large term
  lies in one of them. `Interaction.ordinaryTerms` and `OrdinaryTerms.addLarge` are ways to obtain it.

## Main results

* `bufferInfo_le_of_terms`, `bufferInfo_le_of_dist`: Lemma 8 for `bufferInfo`. In the second form the bound is
  `beltConst q κ (1 + b)² ∑ exp (-beltRate q κ r₀ g(v) / (1 + b))`, where `g v` is at most the distance of `v`
  from the other end. The sum runs over `crossSites E Sp N`, the registers of `N` in terms that leave `N`.
* `compatiblePressure_of_terms`, `compatiblePressure_of_dist`: Lemma 8 for `CompatiblePressure`. The ends are
  `A \ C` and `C \ A`. Registers outside `A ∪ C` are allowed, and they do not enter the bound.
* `compatiblePressure_field_of_terms`, `compatiblePressure_field_of_dist`: the same with an arbitrary field on
  registers in `A \ C`.
* `stripSplit_of_dist`: the data of Lemma 20 for a sum of terms.
* `bufferInfo_le_of_strips`, `compatiblePressure_of_strips`: Lemma 22, for a `ManyStrips.StripSystem`.
* `push φ K` is the image of an operator under an injection `φ` of registers. `pressure_push`,
  `pressure_push_le_iff`, `pressure_eq_restrict`, `pressure_restrict_le_iff`: unused registers add a constant
  to the pressure. `Sectors.fields_of_stored`: the copies in the replacements of Eq. (320) can be stored on
  sites deep inside.

The versions with a prime have the ends exchanged. There the sum runs over the other side of the belt, or the
left end of the system of strips is the other one.

## The proof

`GibbsMarkov.LossBound` is the statement of Lemmas 8 and 22 in their own language, with states on `P × B` and
`B × Q`. `GibbsMarkov.conditional_spinTri` identifies the conditional information in both languages, and
`GibbsMarkov.LossBound.compatiblePressure` translates the pressure estimate. There a trial on `A` is extended
by maximally mixed registers. The entropies and the pressure change by the same constants, so unused registers
may lie in the ends and in the belt. `GibbsMarkov.exists_steps` turns numbers of steps into distances.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### Operators on a region -/

namespace Reg

section Operators
variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} {A B : Finset W} {K : Op W q}

theorem supportedOn_place (A : Finset W) (X : Op A q) :
    SupportedOn A (place (R := fun _ : W => Fin q) A X) := by
  rw [place_eq_embed]
  exact supportedOn_embed A X

/-- An operator supported on `A` acts on the registers in `A` as its restriction. -/
theorem place_restrict (h : SupportedOn A K) :
    place (R := fun _ : W => Fin q) A (restrict A K) = K := by
  rw [place_eq_embed, embed_restrict h]

theorem restrict_place [NeZero q] (X : Op A q) :
    restrict A (place (R := fun _ : W => Fin q) A X) = X := by
  rw [place_eq_embed, restrict_embed]

theorem restrict_isHermitian (A : Finset W) (hK : K.IsHermitian) : (restrict A K).IsHermitian := by
  rw [IsHermitian, ← restrict_conjTranspose, hK.eq]

theorem placeSub_restrict [NeZero q] (h : A ⊆ B) (hK : SupportedOn A K) :
    placeSub (R := fun _ : W => Fin q) h (restrict A K) = restrict B K := by
  refine place_injective (R := fun _ : W => Fin q) B ?_
  rw [place_placeSub, place_restrict hK, place_restrict (hK.mono h)]

theorem norm_restrict [NeZero q] (hK : SupportedOn A K) : ‖restrict A K‖ = ‖K‖ := by
  rw [← norm_embed, embed_restrict hK]

theorem norm_place [NeZero q] (X : Op A q) : ‖place (R := fun _ : W => Fin q) A X‖ = ‖X‖ := by
  rw [place_eq_embed, norm_embed]

end Operators

/-- The pressure of `GibbsDepth.PressureIntegral` is the one of `GibbsDepth.Registers`. -/
theorem pressure_eq {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) :
    GibbsDepth.pressure K = Reg.pressure K := rfl

section Sums
variable {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} {ι : Type*} {E EA EC : Finset ι} {k : ι → Op W q}
  {Sp : ι → Finset W} {A C : Finset W}

theorem place_restrict_sum (hs : ∀ e ∈ E, SupportedOn (Sp e) (k e)) (hA : ∀ e ∈ E, Sp e ⊆ A) :
    place (R := fun _ : W => Fin q) A (restrict A (∑ e ∈ E, k e)) = ∑ e ∈ E, k e :=
  place_restrict (SupportedOn.sum fun e he => (hs e he).mono (hA e he))

/-- The Hamiltonians of the terms in `A` and of the terms in `C` add up to the full Hamiltonian. -/
theorem place_restrict_add [DecidableEq ι] (hs : ∀ e ∈ EA ∪ EC, SupportedOn (Sp e) (k e))
    (hA : ∀ e ∈ EA, Sp e ⊆ A) (hC : ∀ e ∈ EC, Sp e ⊆ C) (hd : Disjoint EA EC) :
    place (R := fun _ : W => Fin q) A (restrict A (∑ e ∈ EA, k e)) +
      place (R := fun _ : W => Fin q) C (restrict C (∑ e ∈ EC, k e)) = ∑ e ∈ EA ∪ EC, k e := by
  rw [place_restrict_sum (fun e he => hs e (mem_union_left _ he)) hA,
    place_restrict_sum (fun e he => hs e (mem_union_right _ he)) hC, sum_union hd]

theorem isHermitian_restrict_sum (A : Finset W) (h : ∀ e ∈ E, (k e).IsHermitian) :
    (restrict A (∑ e ∈ E, k e)).IsHermitian := restrict_isHermitian A (EvoAux.isHermitian_sum h)

theorem norm_restrict_sum_le (A : Finset W) : ‖restrict A (∑ e ∈ E, k e)‖ ≤ ∑ e ∈ E, ‖k e‖ :=
  (norm_restrict_le A _).trans (norm_sum_le _ _)

end Sums

end Reg

/-! ### The translation -/

namespace GibbsMarkov
open Reg Registers
open Gibbs (State)
open JointAreaLaws (left right)
open BufferDecay (buffer spinTri SpinTerms SpinConnects decayConst decayRate)

/-! #### Operators tensored with the identity -/

section Amplification
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
  [DecidableEq Z]

theorem trace_amp (e : X × Y ≃ Z) (M : Matrix X X ℂ) :
    (amp e M).trace = (Fintype.card Y : ℂ) * M.trace := by
  rw [trace, ← e.sum_comp, Fintype.sum_prod_type, trace, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [diag_apply, amp_apply, if_true, sum_const, card_univ, nsmul_eq_mul]

theorem exp_amp (e : X × Y ≃ Z) (M : Matrix X X ℂ) :
    NormedSpace.exp (amp e M) = amp e (NormedSpace.exp M) := by
  letI : NormedAlgebra ℚ (Matrix X X ℂ) := .restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Matrix Z Z ℂ) := .restrictScalars ℚ ℂ _
  exact (NormedSpace.map_exp (amp e)
    (LinearMap.continuous_of_finiteDimensional (amp e).toAlgHom.toLinearMap) M).symm

theorem amp_isHermitian (e : X × Y ≃ Z) {M : Matrix X X ℂ} (hM : M.IsHermitian) :
    (amp e M).IsHermitian := by rw [IsHermitian, ← amp_conjTranspose, hM.eq]

/-- Unused systems add the logarithm of their dimension to the pressure. -/
theorem pressure_amp [Nonempty X] [Nonempty Y] (e : X × Y ≃ Z) {M : Matrix X X ℂ} (hM : M.IsHermitian) :
    Reg.pressure (amp e M) = Reg.pressure M + Real.log (Fintype.card Y) := by
  have h1 : 0 < (NormedSpace.exp (-M)).trace.re := by
    rw [Reg.trace_exp_neg hM, Complex.ofReal_re]
    exact sum_pos (fun i _ => Real.exp_pos _) univ_nonempty
  have h2 : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Reg.pressure, Reg.pressure, ← map_neg, exp_amp, trace_amp, ← Complex.ofReal_natCast,
    Complex.re_ofReal_mul, Real.log_mul h2 h1.ne', add_comm]

/-- A maximally mixed system adds the logarithm of its dimension to the entropy. -/
theorem ent_amp [Nonempty Y] (e : X × Y ≃ Z) {M : Matrix X X ℂ} (hM : IsDensity M) :
    ent ((Fintype.card Y : ℂ)⁻¹ • amp e M) = ent M + Real.log (Fintype.card Y) := by
  obtain ⟨U, hU, hd⟩ := exists_diag hM.psd.1
  set d := hM.psd.1.eigenvalues with hde
  have hd0 : ∀ x, 0 ≤ d x := hM.psd.eigenvalues_nonneg
  set m : ℝ := (Fintype.card Y : ℝ) with hm
  have hm0 : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hdiag : amp e (diagonal fun x => (d x : ℂ)) = diagonal fun z => (d (e.symm z).1 : ℂ) := by
    ext z z'
    obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective z
    obtain ⟨⟨x', y'⟩, rfl⟩ := e.surjective z'
    rw [amp_apply, diagonal_apply, diagonal_apply, e.symm_apply_apply, ← ite_and]
    exact if_congr (by rw [e.injective.eq_iff, Prod.mk.injEq, and_comm]) rfl rfl
  have h1 : (Fintype.card Y : ℂ)⁻¹ • amp e M =
      amp e U * diagonal (fun z => ((m⁻¹ * d (e.symm z).1 : ℝ) : ℂ)) * (amp e U)ᴴ := by
    have h2 : diagonal (fun z => ((m⁻¹ * d (e.symm z).1 : ℝ) : ℂ)) =
        (Fintype.card Y : ℂ)⁻¹ • amp e (diagonal fun x => (d x : ℂ)) := by
      rw [hdiag, ← diagonal_smul]
      congr 1
      ext z
      simp [hm]
    rw [h2, Matrix.mul_smul, Matrix.smul_mul, ← amp_conjTranspose, ← map_mul, ← map_mul]
    exact congrArg (fun A => (Fintype.card Y : ℂ)⁻¹ • amp e A) hd
  have h3 : ∑ x, d x = 1 := by rw [hde, ← trace_eq_sum, hM.tr, Complex.one_re]
  rw [ent_eq_of_diag (amp_mem_unitary e hU) (fun z => mul_nonneg (inv_nonneg.mpr hm0.le) (hd0 _)) h1,
    ent_eq_sum hM.psd, ← e.sum_comp, Fintype.sum_prod_type]
  simp only [e.symm_apply_apply, sum_const, card_univ, nsmul_eq_mul]
  have h4 : ∀ x, (Fintype.card Y : ℝ) * Real.negMulLog (m⁻¹ * d x) =
      Real.negMulLog (d x) + d x * Real.log m := by
    intro x
    rw [Real.negMulLog_mul, Real.negMulLog, Real.log_inv, ← hm]
    field_simp
    ring
  rw [sum_congr rfl fun x _ => h4 x, sum_add_distrib, ← sum_mul, h3, one_mul]

theorem isDensity_amp [Nonempty Y] (e : X × Y ≃ Z) {M : Matrix X X ℂ} (hM : IsDensity M) :
    IsDensity ((Fintype.card Y : ℂ)⁻¹ • amp e M) := by
  have hc : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · obtain ⟨B, hB⟩ := exists_mul_conjTranspose hM.psd
    have h1 : (amp e M).PosSemidef := by
      rw [hB, map_mul, amp_conjTranspose]
      exact Matrix.posSemidef_self_mul_conjTranspose _
    have h2 := posSemidef_smul_nonneg h1 (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card Y)))
    simpa using h2
  · rw [trace_smul, trace_amp, hM.tr, mul_one, smul_eq_mul, inv_mul_cancel₀ hc]

theorem norm_amp [Nonempty Y] (e : X × Y ≃ Z) (M : Matrix X X ℂ) : ‖amp e M‖ = ‖M‖ := by
  refine (norm_starAlgHom_le (amp e) M).antisymm ?_
  obtain ⟨y⟩ := ‹Nonempty Y›
  have hf : Function.Injective fun x : X => e (x, y) := fun x x' h => (Prod.mk.inj (e.injective h)).1
  have h := norm_submatrix_le (amp e M) hf hf
  have h1 : (amp e M).submatrix (fun x : X => e (x, y)) (fun x : X => e (x, y)) = M := by
    ext x x'
    rw [submatrix_apply, amp_apply, if_pos rfl]
  rwa [h1] at h

end Amplification

/-! #### Spreading a state over unused registers -/

section Spread
variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {A B C J T : Finset W}

omit [Fintype W] [NeZero q] in
theorem card_word (A : Finset W) : Fintype.card (Reg.Part (fun _ : W => Fin q) A) = q ^ #A := by simp

omit [Fintype W] [NeZero q] in
theorem log_card_word (A : Finset W) :
    Real.log (Fintype.card (Reg.Part (fun _ : W => Fin q) A)) = #A * Real.log q := by
  rw [card_word, Nat.cast_pow, Real.log_pow]

theorem marg_eq_smul_restrict (A : Finset W) (ρ : Op W q) :
    marg (R := fun _ : W => Fin q) A ρ = (q : ℂ) ^ #Aᶜ • restrict A ρ := by
  have hq : (q : ℂ) ^ #Aᶜ ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  ext x y
  rw [marg_apply, Matrix.smul_apply, restrict_apply, smul_eq_mul, mul_inv_cancel_left₀ hq]
  rfl

/-- The state `X` on the registers in `A`, with all other registers maximally mixed. -/
def spread (A : Finset W) (X : Op A q) : Op W q :=
  (Fintype.card (Reg.Part (fun _ : W => Fin q) Aᶜ) : ℂ)⁻¹ • place (R := fun _ : W => Fin q) A X

omit [NeZero q] in
theorem supportedOn_spread (A : Finset W) (X : Op A q) : SupportedOn A (spread A X) :=
  (supportedOn_place A X).smul _

theorem isDensity_spread {X : Op A q} (hX : IsDensity X) : IsDensity (spread A X) :=
  isDensity_amp (glue (R := fun _ : W => Fin q) A) hX

theorem marg_one (A : Finset W) : marg (R := fun _ : W => Fin q) A (1 : Op W q) =
    (Fintype.card (Reg.Part (fun _ : W => Fin q) Aᶜ) : ℂ) • 1 := by
  rw [marg_eq_smul_restrict, restrict_one, card_word]
  push_cast
  rfl

/-- The reduction of `spread A X` to a larger region. -/
theorem marg_spread (h : A ⊆ B) (X : Op A q) : marg (R := fun _ : W => Fin q) B (spread A X) =
    (Fintype.card (Reg.Part (fun _ : W => Fin q) (B \ A)) : ℂ)⁻¹ •
      placeSub (R := fun _ : W => Fin q) h X := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h1 := marg_mul_place (R := fun _ : W => Fin q) B 1 (placeSub (R := fun _ : W => Fin q) h X)
  rw [Matrix.one_mul, marg_one, Matrix.smul_mul, Matrix.one_mul, place_placeSub] at h1
  have h2 : #Aᶜ = #Bᶜ + #(B \ A) := by
    have h3 := card_compl_add_card A
    have h4 := card_compl_add_card B
    have h5 := card_sdiff_add_card_eq_card h
    omega
  rw [spread, map_smul, h1, smul_smul, card_word, card_word, card_word, h2]
  congr 1
  push_cast
  rw [pow_add, mul_inv, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ hq), one_mul]

theorem marg_spread_self (X : Op A q) : marg (R := fun _ : W => Fin q) A (spread A X) = X := by
  have hc : (Fintype.card (Reg.Part (fun _ : W => Fin q) Aᶜ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 := marg_mul_place (R := fun _ : W => Fin q) A 1 X
  rw [Matrix.one_mul, marg_one, Matrix.smul_mul, Matrix.one_mul] at h1
  rw [spread, map_smul, h1, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The entropy of `spread A X` in a larger region. -/
theorem H_spread (h : A ⊆ B) {X : Op A q} (hX : IsDensity X) :
    H (R := fun _ : W => Fin q) (spread A X) B = ent X + #(B \ A) * Real.log q := by
  rw [H, marg_spread h, ← log_card_word (q := q) (B \ A)]
  exact ent_amp (join (R := fun _ : W => Fin q) disjoint_sdiff (union_sdiff_of_subset h)) hX

/-- Two states that are maximally mixed off `A` and off `C` have the same reduction to `T`, if they have the
same reduction to the part `J` of `T` where one of them is not maximally mixed. -/
theorem marg_eq_of_supportedOn {ρ σ : Op W q} (hρ : SupportedOn A ρ) (hσ : SupportedOn C σ) (hJ : J ⊆ T)
    (hA : T ∩ A ⊆ J) (hC : T ∩ C ⊆ J)
    (h : marg (R := fun _ : W => Fin q) J ρ = marg (R := fun _ : W => Fin q) J σ) :
    marg (R := fun _ : W => Fin q) T ρ = marg (R := fun _ : W => Fin q) T σ := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have key : ∀ {A : Finset W} {ρ : Op W q}, SupportedOn A ρ → T ∩ A ⊆ J →
      restrict T ρ = restrict T (embed J (restrict J ρ)) := by
    intro A ρ h1 h2
    have h3 : SupportedOn J (expect Tᶜ ρ) := (h1.expect Tᶜ).mono fun x hx => by
      rw [mem_sdiff, mem_compl, not_not] at hx
      exact h2 (mem_inter.mpr ⟨hx.2, hx.1⟩)
    have h4 : expect Tᶜ ρ = expect Jᶜ ρ := by
      rw [← expect_compl_eq_self h3, expect_expect, union_eq_left.mpr (compl_subset_compl.mpr hJ)]
    rw [← expect_compl, ← h4, expect_compl, restrict_embed]
  have h5 : restrict J ρ = restrict J σ := by
    rw [marg_eq_smul_restrict, marg_eq_smul_restrict] at h
    exact smul_right_injective _ (pow_ne_zero _ hq) h
  rw [marg_eq_smul_restrict, marg_eq_smul_restrict, key hρ hA, key hσ hC, h5]

end Spread

/-! #### The two languages -/

section Chart
variable {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} {P Q : Finset W}

theorem disjoint_buffer_left : Disjoint P (buffer P Q) :=
  disjoint_compl_right.mono_left subset_union_left

theorem disjoint_buffer_right : Disjoint (buffer P Q) Q :=
  (disjoint_compl_right.mono_left subset_union_right).symm

theorem union_buffer_left (h : Disjoint P Q) : P ∪ buffer P Q = Qᶜ := by
  ext v
  have := @disjoint_left _ P Q
  simp only [mem_union, mem_compl]
  tauto

theorem union_buffer_right (h : Disjoint P Q) : buffer P Q ∪ Q = Pᶜ := by
  ext v
  have := @disjoint_left _ P Q
  simp only [mem_union, mem_compl]
  tauto

/-- Configurations of the end `P` and of the buffer. -/
def leftJoin (h : Disjoint P Q) (q : ℕ) :
    Word P q × Word (buffer P Q) q ≃ Reg.Part (fun _ : W => Fin q) Qᶜ :=
  join (R := fun _ : W => Fin q) disjoint_buffer_left (union_buffer_left h)

/-- Configurations of the buffer and of the end `Q`. -/
def rightJoin (h : Disjoint P Q) (q : ℕ) :
    Word (buffer P Q) q × Word Q q ≃ Reg.Part (fun _ : W => Fin q) Pᶜ :=
  join (R := fun _ : W => Fin q) disjoint_buffer_right (union_buffer_right h)

theorem spinTri_left (h : Disjoint P Q) (p : (Word P q × Word (buffer P Q) q) × Word Q q) {v : W}
    (hv : v ∈ P) : spinTri P Q h q p v = p.1.1 ⟨v, hv⟩ := dif_pos hv

theorem spinTri_right (h : Disjoint P Q) (p : (Word P q × Word (buffer P Q) q) × Word Q q) {v : W}
    (hv : v ∈ Q) : spinTri P Q h q p v = p.2 ⟨v, hv⟩ :=
  (dif_neg (disjoint_right.mp h hv)).trans (dif_pos hv)

theorem spinTri_mid (h : Disjoint P Q) (p : (Word P q × Word (buffer P Q) q) × Word Q q) {v : W}
    (hv : v ∈ buffer P Q) : spinTri P Q h q p v = p.1.2 ⟨v, hv⟩ := by
  have h1 := mem_compl.mp hv
  exact (dif_neg fun h2 => h1 (mem_union_left _ h2)).trans (dif_neg fun h2 => h1 (mem_union_right _ h2))

theorem restrict_spinTri_left (h : Disjoint P Q) (p : (Word P q × Word (buffer P Q) q) × Word Q q) :
    Qᶜ.restrict (spinTri P Q h q p) = leftJoin h q p.1 := by
  funext ⟨v, hv⟩
  change spinTri P Q h q p v = _
  by_cases hP : v ∈ P
  · rw [spinTri_left h p hP]
    exact (join_apply_left (R := fun _ : W => Fin q) _ _ p.1.1 p.1.2 hP hv).symm
  · have hB : v ∈ buffer P Q := by
      rw [mem_compl] at hv ⊢
      exact fun h1 => (mem_union.mp h1).elim hP hv
    rw [spinTri_mid h p hB]
    exact (join_apply_right (R := fun _ : W => Fin q) _ _ p.1.1 p.1.2 hB hv).symm

theorem restrict_spinTri_right (h : Disjoint P Q) (p : (Word P q × Word (buffer P Q) q) × Word Q q) :
    Pᶜ.restrict (spinTri P Q h q p) = rightJoin h q (p.1.2, p.2) := by
  funext ⟨v, hv⟩
  change spinTri P Q h q p v = _
  by_cases hQ : v ∈ Q
  · rw [spinTri_right h p hQ]
    exact (join_apply_right (R := fun _ : W => Fin q) _ _ p.1.2 p.2 hQ hv).symm
  · have hB : v ∈ buffer P Q := by
      rw [mem_compl] at hv ⊢
      exact fun h1 => (mem_union.mp h1).elim hv hQ
    rw [spinTri_mid h p hB]
    exact (join_apply_left (R := fun _ : W => Fin q) _ _ p.1.2 p.2 hB hv).symm

/-- An operator on `P` and the buffer, in both languages. -/
theorem onAB_leftJoin (h : Disjoint P Q) (M : Op (Qᶜ : Finset W) q) :
    onAB (Word Q q) (M.submatrix (leftJoin h q) (leftJoin h q)) =
      (place (R := fun _ : W => Fin q) Qᶜ M).submatrix (spinTri P Q h q) (spinTri P Q h q) := by
  ext ⟨x, c⟩ ⟨x', c'⟩
  rw [onAB_apply, submatrix_apply, submatrix_apply, place_apply,
    restrict_spinTri_left, restrict_spinTri_left]
  refine if_congr ⟨fun h1 v hv => ?_, fun h1 => funext fun v => ?_⟩ rfl rfl
  · have hQ : v ∈ Q := by simpa using hv
    rw [spinTri_right h _ hQ, spinTri_right h _ hQ]
    exact congrFun h1 _
  · have h2 := h1 v (by simp)
    rwa [spinTri_right h _ v.2, spinTri_right h _ v.2] at h2

/-- An operator on the buffer and `Q`, in both languages. -/
theorem onBC_rightJoin (h : Disjoint P Q) (M : Op (Pᶜ : Finset W) q) :
    onBC (Word P q) (M.submatrix (rightJoin h q) (rightJoin h q)) =
      (place (R := fun _ : W => Fin q) Pᶜ M).submatrix (spinTri P Q h q) (spinTri P Q h q) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  rw [onBC_apply, submatrix_apply, submatrix_apply, place_apply,
    restrict_spinTri_right, restrict_spinTri_right]
  refine if_congr ⟨fun h1 v hv => ?_, fun h1 => funext fun v => ?_⟩ rfl rfl
  · have hP : v ∈ P := by simpa using hv
    rw [spinTri_left h _ hP, spinTri_left h _ hP]
    exact congrFun h1 _
  · have h2 := h1 v (by simp)
    rwa [spinTri_left h _ v.2, spinTri_left h _ v.2] at h2

/-- The conditional information of the ends, given the buffer. -/
theorem conditional_spinTri (h : Disjoint P Q) (σ : State (Word W q)) :
    ThermalSeparability.conditional (σ.relabel (spinTri P Q h q)) =
      cmi (R := fun _ : W => Fin q) σ.mat P Q (buffer P Q) := by
  set τ := σ.relabel (spinTri P Q h q) with hτ
  have hσ : IsDensity σ.mat := ⟨σ.psd, σ.trace_mat⟩
  have hB := disjoint_buffer_left (P := P) (Q := Q)
  have hC : Disjoint (P ∪ buffer P Q) Q := by rw [union_buffer_left h]; exact disjoint_compl_left
  have hS : P ∪ buffer P Q ∪ Q = univ := by rw [union_buffer_left h, union_comm, union_compl]
  -- the chart of all registers
  have e0 : τ.mat = (marg (R := fun _ : W => Fin q) (P ∪ buffer P Q ∪ Q) σ.mat).submatrix
      (join₃ hB hC) (join₃ hB hC) := by
    have k1 : ∀ p : (Word P q × Word (buffer P Q) q) × Word Q q,
        ((P ∪ buffer P Q ∪ Q).restrict (spinTri P Q h q p) : Reg.Part (fun _ : W => Fin q) _) =
          join₃ (R := fun _ : W => Fin q) hB hC p := by
      intro p
      funext ⟨v, hv⟩
      change spinTri P Q h q p v = join (R := fun _ : W => Fin q) hC rfl
        (join (R := fun _ : W => Fin q) hB rfl p.1, p.2) ⟨v, hv⟩
      rcases mem_union.mp hv with h1 | h1
      · rw [join_apply_left _ _ _ _ h1]
        rcases mem_union.mp h1 with h2 | h2
        · rw [spinTri_left h p h2]
          exact (join_apply_left (R := fun _ : W => Fin q) _ _ p.1.1 p.1.2 h2 h1).symm
        · rw [spinTri_mid h p h2]
          exact (join_apply_right (R := fun _ : W => Fin q) _ _ p.1.1 p.1.2 h2 h1).symm
      · rw [spinTri_right h p h1]
        exact (join_apply_right (R := fun _ : W => Fin q) _ _ _ p.2 h1 hv).symm
    have k2 : ∀ (S : Finset W), S = univ → ∀ x y : Word W q,
        marg (R := fun _ : W => Fin q) S σ.mat (S.restrict x) (S.restrict y) = σ.mat x y := by
      rintro _ rfl x y
      rw [marg_univ]
      rfl
    ext p p'
    rw [hτ, State.relabel_mat, submatrix_apply, submatrix_apply, ← k1, ← k1, k2 _ hS]
  have e1 : (left τ).mat = (marg (R := fun _ : W => Fin q) (P ∪ buffer P Q) σ.mat).submatrix
      (join hB rfl) (join hB rfl) := by
    rw [JointAreaLaws.left_mat, e0]
    exact matPtrace2_join₃ hB hC σ.mat
  have e2 : (right (left τ)).mat = marg (R := fun _ : W => Fin q) (buffer P Q) σ.mat := by
    rw [JointAreaLaws.right_mat, e1, matPtrace1_marg]
  have e3 : (right (ThermalSeparability.ungroup τ)).mat =
      (marg (R := fun _ : W => Fin q) (buffer P Q ∪ Q) σ.mat).submatrix
        (join disjoint_buffer_right rfl) (join disjoint_buffer_right rfl) := by
    rw [JointAreaLaws.right_mat, ThermalSeparability.ungroup, Gibbs.State.relabel_mat, e0]
    exact matPtrace1_join₃ hB hC disjoint_buffer_right σ.mat
  rw [ThermalSeparability.conditional, PairedInformation.state_ent, PairedInformation.state_ent,
    PairedInformation.state_ent, PairedInformation.state_ent, e1, e2, e3, e0, ent_submatrix,
    ent_submatrix, ent_submatrix]
  rfl

end Chart

/-! #### The pressure estimate -/

section Loss
variable {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} {K : Op W q} {P Q A C : Finset W}
  {hPQ : Disjoint P Q} {η : ℝ}

/-- The pressure estimate for compatible marginals, Eq. (136) or Eq. (376), with the ends `P` and `Q` and
with the loss `η`. -/
def LossBound (K : Op W q) {P Q : Finset W} (hPQ : Disjoint P Q) (η : ℝ) : Prop :=
  ∀ (KL : Matrix (Word P q × Word (buffer P Q) q) (Word P q × Word (buffer P Q) q) ℂ)
    (KR : Matrix (Word (buffer P Q) q × Word Q q) (Word (buffer P Q) q × Word Q q) ℂ),
    KL.IsHermitian → KR.IsHermitian →
    onAB (Word Q q) KL + onBC (Word P q) KR = K.submatrix (spinTri P Q hPQ q) (spinTri P Q hPQ q) →
    ∀ (X : State (Word P q × Word (buffer P Q) q)) (Y : State (Word (buffer P Q) q × Word Q q)),
      (right X).mat = (left Y).mat → freeValue KL KR X Y - GibbsDepth.pressure K ≤ η

theorem card_unused (hPQ : Disjoint P Q) (hP : A \ C ⊆ P) (hQ : C \ A ⊆ Q) :
    #(Qᶜ \ A) + #(Pᶜ \ C) = #(buffer P Q \ (A ∩ C)) + #(A ∪ C)ᶜ := by
  have h1 : Qᶜ \ A ∪ Pᶜ \ C = (A ∪ C)ᶜ := by
    ext v
    have k1 := @hP v
    have k2 := @hQ v
    have k3 : v ∈ P → v ∉ Q := fun h => disjoint_left.mp hPQ h
    simp only [mem_union, mem_sdiff, mem_compl] at k1 k2 ⊢
    tauto
  have h2 : (Qᶜ \ A) ∩ (Pᶜ \ C) = buffer P Q \ (A ∩ C) := by
    ext v
    have k1 := @hP v
    have k2 := @hQ v
    simp only [mem_union, mem_sdiff, mem_compl, mem_inter] at k1 k2 ⊢
    tauto
  rw [← card_union_add_card_inter, h1, h2, add_comm]

/-- **From the buffer language to registers.** The Hamiltonians `KA` on `A` and `KC` on `C` add up to `K`.
The part `A \ C` lies in the end `P` and `C \ A` in the end `Q`. Registers outside `A ∪ C` are not used, and
they may lie in the ends or in the buffer. -/
theorem LossBound.compatiblePressure [NeZero q] (h : LossBound K hPQ η) (hP : A \ C ⊆ P) (hQ : C \ A ⊆ Q)
    (hPC : Disjoint P C) (hQA : Disjoint Q A) {KA : Op A q} {KC : Op C q} (hA : KA.IsHermitian)
    (hC : KC.IsHermitian) (hK : place (R := fun _ : W => Fin q) A KA +
      place (R := fun _ : W => Fin q) C KC = K) :
    CompatiblePressure (R := fun _ : W => Fin q) KA KC η := by
  intro X Z hX hZ hXZ
  have hAQ : A ⊆ Qᶜ := subset_compl_iff_disjoint_left.mpr hQA
  have hCP : C ⊆ Pᶜ := subset_compl_iff_disjoint_left.mpr hPC
  set ρ : Op W q := spread A X with hρ
  set σ : Op W q := spread C Z with hσ
  have hρd : IsDensity ρ := isDensity_spread hX
  have hσd : IsDensity σ := isDensity_spread hZ
  have eA : marg (R := fun _ : W => Fin q) A ρ = X := marg_spread_self X
  have eC : marg (R := fun _ : W => Fin q) C σ = Z := marg_spread_self Z
  have eAJ : margSub (R := fun _ : W => Fin q) (inter_subset_left : A ∩ C ⊆ A) X =
      marg (R := fun _ : W => Fin q) (A ∩ C) ρ := by rw [← eA, margSub_marg]
  have eCJ : margSub (R := fun _ : W => Fin q) (inter_subset_right : A ∩ C ⊆ C) Z =
      marg (R := fun _ : W => Fin q) (A ∩ C) σ := by rw [← eC, margSub_marg]
  rw [eAJ, eCJ] at hXZ
  have hJ : A ∩ C ⊆ buffer P Q := fun v hv => by
    have h1 := mem_inter.mp hv
    rw [mem_compl, mem_union, not_or]
    exact ⟨disjoint_right.mp hPC h1.2, disjoint_right.mp hQA h1.1⟩
  have eB : marg (R := fun _ : W => Fin q) (buffer P Q) ρ =
      marg (R := fun _ : W => Fin q) (buffer P Q) σ := by
    refine marg_eq_of_supportedOn (supportedOn_spread A X) (supportedOn_spread C Z) hJ
      (fun v hv => ?_) (fun v hv => ?_) hXZ
    · obtain ⟨h1, h2⟩ := mem_inter.mp hv
      rw [mem_compl, mem_union, not_or] at h1
      by_contra h3
      exact h1.1 (hP (mem_sdiff.mpr ⟨h2, fun h4 => h3 (mem_inter.mpr ⟨h2, h4⟩)⟩))
    · obtain ⟨h1, h2⟩ := mem_inter.mp hv
      rw [mem_compl, mem_union, not_or] at h1
      by_contra h3
      exact h1.2 (hQ (mem_sdiff.mpr ⟨h2, fun h4 => h3 (mem_inter.mpr ⟨h4, h2⟩)⟩))
  -- the two trials in the buffer language
  have d1 := (hρd.marg (R := fun _ : W => Fin q) Qᶜ).submatrix (leftJoin hPQ q)
  have d2 := (hσd.marg (R := fun _ : W => Fin q) Pᶜ).submatrix (rightJoin hPQ q)
  set X' := State.ofMatrix _ d1.psd d1.tr with hX'
  set Y' := State.ofMatrix _ d2.psd d2.tr with hY'
  have m1 : X'.mat = (marg (R := fun _ : W => Fin q) Qᶜ ρ).submatrix (leftJoin hPQ q) (leftJoin hPQ q) :=
    State.ofMatrix_mat _ _ _
  have m2 : Y'.mat = (marg (R := fun _ : W => Fin q) Pᶜ σ).submatrix (rightJoin hPQ q)
      (rightJoin hPQ q) := State.ofMatrix_mat _ _ _
  have m3 : (right X').mat = marg (R := fun _ : W => Fin q) (buffer P Q) ρ := by
    rw [JointAreaLaws.right_mat, m1]
    exact matPtrace1_marg _ _ ρ
  have m4 : (left Y').mat = marg (R := fun _ : W => Fin q) (buffer P Q) σ := by
    rw [JointAreaLaws.left_mat, m2]
    exact matPtrace2_marg _ _ σ
  set LA : Op (Qᶜ : Finset W) q := placeSub (R := fun _ : W => Fin q) hAQ KA with hLA
  set LC : Op (Pᶜ : Finset W) q := placeSub (R := fun _ : W => Fin q) hCP KC with hLC
  have hLAh : LA.IsHermitian := FieldsToPressure.placeSub_isHermitian (R := fun _ : W => Fin q) hAQ hA
  have hLCh : LC.IsHermitian := FieldsToPressure.placeSub_isHermitian (R := fun _ : W => Fin q) hCP hC
  have h1 := h (LA.submatrix (leftJoin hPQ q) (leftJoin hPQ q))
    (LC.submatrix (rightJoin hPQ q) (rightJoin hPQ q)) (hLAh.submatrix _) (hLCh.submatrix _) (by
      rw [onAB_leftJoin, onBC_rightJoin, hLA, hLC, place_placeSub, place_placeSub, ← hK]
      rfl) X' Y' (by rw [m3, m4, eB])
  -- the entropies
  have s1 : JointAreaLaws.S X' = ent X + #(Qᶜ \ A) * Real.log q := by
    rw [PairedInformation.state_ent, m1, ent_submatrix]
    exact H_spread hAQ hX
  have s2 : JointAreaLaws.S Y' = ent Z + #(Pᶜ \ C) * Real.log q := by
    rw [PairedInformation.state_ent, m2, ent_submatrix]
    exact H_spread hCP hZ
  have s3 : JointAreaLaws.S (right X') ≤
      ent (margSub (R := fun _ : W => Fin q) (inter_subset_left : A ∩ C ⊆ A) X) +
        #(buffer P Q \ (A ∩ C)) * Real.log q := by
    rw [PairedInformation.state_ent, m3, eAJ]
    have k1 := H_union_le (R := fun _ : W => Fin q) hρd (A ∩ C) (buffer P Q \ (A ∩ C))
    rw [union_sdiff_of_subset hJ] at k1
    have k2 := H_le_sum_log_card (R := fun _ : W => Fin q) hρd (buffer P Q \ (A ∩ C))
    simp only [Fintype.card_fin, sum_const, nsmul_eq_mul] at k2
    exact k1.trans (add_le_add_right k2 _)
  -- the energies
  have t1 : (X'.mean (LA.submatrix (leftJoin hPQ q) (leftJoin hPQ q))).re = (KA * X).trace.re := by
    have k1 : (marg (R := fun _ : W => Fin q) Qᶜ ρ).submatrix (leftJoin hPQ q) (leftJoin hPQ q) *
        LA.submatrix (leftJoin hPQ q) (leftJoin hPQ q) =
        (marg (R := fun _ : W => Fin q) Qᶜ ρ * LA).submatrix (leftJoin hPQ q) (leftJoin hPQ q) :=
      submatrix_mul_equiv _ _ _ _ _
    have k2 : ((marg (R := fun _ : W => Fin q) Qᶜ ρ * LA).submatrix (leftJoin hPQ q)
        (leftJoin hPQ q)).trace = (marg (R := fun _ : W => Fin q) Qᶜ ρ * LA).trace :=
      (leftJoin hPQ q).sum_comp fun i => (marg (R := fun _ : W => Fin q) Qᶜ ρ * LA) i i
    rw [State.mean, m1, k1, k2, hLA, PairedInformation.trace_marg_mul_placeSub, eA, trace_mul_comm]
  have t2 : (Y'.mean (LC.submatrix (rightJoin hPQ q) (rightJoin hPQ q))).re = (KC * Z).trace.re := by
    have k1 : (marg (R := fun _ : W => Fin q) Pᶜ σ).submatrix (rightJoin hPQ q) (rightJoin hPQ q) *
        LC.submatrix (rightJoin hPQ q) (rightJoin hPQ q) =
        (marg (R := fun _ : W => Fin q) Pᶜ σ * LC).submatrix (rightJoin hPQ q) (rightJoin hPQ q) :=
      submatrix_mul_equiv _ _ _ _ _
    have k2 : ((marg (R := fun _ : W => Fin q) Pᶜ σ * LC).submatrix (rightJoin hPQ q)
        (rightJoin hPQ q)).trace = (marg (R := fun _ : W => Fin q) Pᶜ σ * LC).trace :=
      (rightJoin hPQ q).sum_comp fun i => (marg (R := fun _ : W => Fin q) Pᶜ σ * LC) i i
    rw [State.mean, m2, k1, k2, hLC, PairedInformation.trace_marg_mul_placeSub, eC, trace_mul_comm]
  -- the pressure
  have p1 : GibbsDepth.pressure K = Reg.pressure (totalHam (R := fun _ : W => Fin q) KA KC) +
      #(A ∪ C)ᶜ * Real.log q := by
    have k1 : K = place (R := fun _ : W => Fin q) (A ∪ C) (totalHam (R := fun _ : W => Fin q) KA KC) := by
      rw [totalHam, map_add, place_placeSub, place_placeSub, hK]
    have k2 := pressure_amp (glue (R := fun _ : W => Fin q) (A ∪ C))
      (FieldsToPressure.totalHam_isHermitian (R := fun _ : W => Fin q) hA hC)
    rw [log_card_word] at k2
    rw [k1]
    exact k2
  have c1 : (#(Qᶜ \ A) : ℝ) + #(Pᶜ \ C) = #(buffer P Q \ (A ∩ C)) + #(A ∪ C)ᶜ := by
    exact_mod_cast card_unused hPQ hP hQ
  rw [freeValue, s1, s2, t1, t2, p1] at h1
  rw [freeEnt, freeEnt]
  have c2 := congrArg (· * Real.log q) c1
  simp only [add_mul] at c2
  linarith

end Loss

end GibbsMarkov

/-! ### The hypotheses -/

namespace Reg
open BufferDecay (SpinTerms)

/-- The registers of `X` that lie in some term of `E` that is not contained in `X`. -/
def crossSites {W : Type*} [DecidableEq W] {ι : Type*} (E : Finset ι) (Sp : ι → Finset W)
    (X : Finset W) : Finset W := {v ∈ X | ∃ e ∈ E, v ∈ Sp e ∧ ¬ Sp e ⊆ X}

theorem mem_crossSites {W : Type*} [DecidableEq W] {ι : Type*} {E : Finset ι} {Sp : ι → Finset W}
    {X : Finset W} {v : W} : v ∈ crossSites E Sp X ↔ v ∈ X ∧ ∃ e ∈ E, v ∈ Sp e ∧ ¬ Sp e ⊆ X := mem_filter

theorem crossSites_subset {W : Type*} [DecidableEq W] {ι : Type*} (E : Finset ι) (Sp : ι → Finset W)
    (X : Finset W) : crossSites E Sp X ⊆ X := filter_subset _ _

/-- The constant of the metric form of Lemma 8. -/
def beltConst (q κ : ℕ) : ℝ := 3 * BufferDecay.decayConst q κ

/-- The rate of the metric form of Lemma 8, for terms of diameter at most `r₀`. -/
def beltRate (q κ r₀ : ℕ) : ℝ := BufferDecay.decayRate q κ / (r₀ + 1)

theorem beltConst_pos (q κ : ℕ) [NeZero q] : 0 < beltConst q κ :=
  mul_pos three_pos (BufferDecay.decayConst_pos q κ)

theorem beltRate_pos (q κ r₀ : ℕ) [NeZero q] : 0 < beltRate q κ r₀ :=
  div_pos (BufferDecay.decayRate_pos q κ) (by positivity)

/-- Eq. (311) is symmetric in the two Hamiltonians. -/
theorem CompatiblePressure.symm {ι : Type*} [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (R i)] {A C : Finset ι} {K : Matrix (Part R A) (Part R A) ℂ}
    {Kc : Matrix (Part R C) (Part R C) ℂ} {η : ℝ} (h : CompatiblePressure K Kc η) :
    CompatiblePressure Kc K η := by
  have key : ∀ {J J' : Finset ι} (_ : J = J') {h1 : J ⊆ A} {h2 : J ⊆ C} (h1' : J' ⊆ A) (h2' : J' ⊆ C)
      {X : Matrix (Part R A) (Part R A) ℂ} {Z : Matrix (Part R C) (Part R C) ℂ},
      margSub h2 Z = margSub h1 X → margSub h1' X = margSub h2' Z ∧
        ent (margSub h2 Z) = ent (margSub h1' X) := by
    rintro J _ rfl h1 h2 h1' h2' X Z e
    exact ⟨e.symm, by rw [e]⟩
  have key' : ∀ {U U' : Finset ι} (_ : U = U') {h1 : A ⊆ U} {h2 : C ⊆ U} (h1' : A ⊆ U') (h2' : C ⊆ U'),
      pressure (placeSub h1 K + placeSub h2 Kc) = pressure (placeSub h2' Kc + placeSub h1' K) := by
    rintro U _ rfl h1 h2 h1' h2'
    rw [add_comm]
  intro Z X hZ hX hZX
  obtain ⟨e1, e2⟩ := key (inter_comm C A) inter_subset_left inter_subset_right hZX
  have h1 := h X Z hX hZ e1
  rw [totalHam, key' (union_comm A C) subset_union_right subset_union_left] at h1
  rw [e2, totalHam]
  linarith

theorem CompatiblePressure.mono {ι : Type*} [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (R i)] {A C : Finset ι} {K : Matrix (Part R A) (Part R A) ℂ}
    {Kc : Matrix (Part R C) (Part R C) ℂ} {η η' : ℝ} (h : CompatiblePressure K Kc η) (hη : η ≤ η') :
    CompatiblePressure K Kc η' := fun X Z hX hZ hXZ => by linarith [h X Z hX hZ hXZ]

section Hypotheses
variable {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} {ι : Type*}

/-- **The terms of a Hamiltonian near a belt.** The belt separates the disjoint ends `P` and `Q` and consists
of all other registers. Terms inside `P` and inside `Q` are arbitrary, and no term meets both ends. The terms
that meet the belt act on at most `κ` registers, which have distance at most `r₀` from each other. At every
register of the belt the terms have total norm at most `b`. At the registers of `P` this holds for the terms
that are not contained in `P`. -/
structure BeltTerms (dst : W → W → ℕ) (P Q : Finset W) (E : Finset ι) (k : ι → Op W q)
    (Sp : ι → Finset W) (κ r₀ : ℕ) (b : ℝ) : Prop extends SpinTerms P Q E k Sp κ b where
  nonneg : 0 ≤ b
  triangle : ∀ u v w, dst u w ≤ dst u v + dst v w
  diam : ∀ e ∈ E, ¬ Sp e ⊆ P ∪ Q → ∀ v ∈ Sp e, ∀ w ∈ Sp e, dst v w ≤ r₀
  edge : ∀ v ∈ P, ∑ e ∈ E with v ∈ Sp e ∧ ¬ Sp e ⊆ P, ‖k e‖ ≤ b

/-- **A Hamiltonian with ordinary and with large terms.** The ordinary terms act on at most `κ` registers,
which have distance at most `r₀` from each other, and they have total norm at most `b` at every register. All
other terms are arbitrary. -/
structure OrdinaryTerms (dst : W → W → ℕ) (E : Finset ι) (k : ι → Op W q) (Sp : ι → Finset W)
    (ord : ι → Prop) [DecidablePred ord] (κ r₀ : ℕ) (b : ℝ) : Prop where
  herm : ∀ e ∈ E, (k e).IsHermitian
  supp : ∀ e ∈ E, SupportedOn (Sp e) (k e)
  nonneg : 0 ≤ b
  triangle : ∀ u v w, dst u w ≤ dst u v + dst v w
  card : ∀ e ∈ E, ord e → #(Sp e) ≤ κ
  diam : ∀ e ∈ E, ord e → ∀ v ∈ Sp e, ∀ w ∈ Sp e, dst v w ≤ r₀
  incident : ∀ v, ∑ e ∈ E with ord e ∧ v ∈ Sp e, ‖k e‖ ≤ b

namespace OrdinaryTerms
variable {dst : W → W → ℕ} {E E' : Finset ι} {k : ι → Op W q} {Sp : ι → Finset W} {ord : ι → Prop}
  [DecidablePred ord] {κ r₀ : ℕ} {b : ℝ} {P Q D : Finset W}

theorem subset (h : OrdinaryTerms dst E k Sp ord κ r₀ b) (hE : E' ⊆ E) :
    OrdinaryTerms dst E' k Sp ord κ r₀ b where
  herm e he := h.herm e (hE he)
  supp e he := h.supp e (hE he)
  nonneg := h.nonneg
  triangle := h.triangle
  card e he := h.card e (hE he)
  diam e he := h.diam e (hE he)
  incident v := (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hE) fun _ _ _ =>
    norm_nonneg _).trans (h.incident v)

/-- **The hypotheses near a belt from distances.** The ends have distance more than `r₀`, and every large
term lies in one of them. -/
theorem belt (h : OrdinaryTerms dst E k Sp ord κ r₀ b) (hPQ : Disjoint P Q)
    (hlarge : ∀ e ∈ E, ¬ ord e → Sp e ⊆ P ∨ Sp e ⊆ Q) (hsep : ∀ v ∈ P, ∀ w ∈ Q, r₀ < dst v w) :
    BeltTerms dst P Q E k Sp κ r₀ b := by
  have hord : ∀ e ∈ E, ¬ Sp e ⊆ P ∪ Q → ord e := fun e he h1 => by
    by_contra h2
    exact h1 ((hlarge e he h2).elim (fun h3 => h3.trans subset_union_left)
      fun h3 => h3.trans subset_union_right)
  have hends : ∀ e ∈ E, Disjoint (Sp e) P ∨ Disjoint (Sp e) Q := by
    intro e he
    by_cases h1 : ord e
    · by_contra h2
      rw [not_or] at h2
      obtain ⟨v, hv, hvP⟩ := Finset.not_disjoint_iff.mp h2.1
      obtain ⟨w, hw, hwQ⟩ := Finset.not_disjoint_iff.mp h2.2
      exact absurd (h.diam e he h1 v hv w hw) (not_le.mpr (hsep v hvP w hwQ))
    · exact (hlarge e he h1).elim (fun h3 => Or.inr (hPQ.mono_left h3))
        fun h3 => Or.inl (hPQ.symm.mono_left h3)
  refine ⟨⟨h.herm, h.supp, hends, fun e he h1 => h.card e he (hord e he h1), fun v hP hQ => ?_⟩, h.nonneg,
    h.triangle, fun e he h1 => h.diam e he (hord e he h1), fun v hP => ?_⟩
  · refine le_trans (sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun _ _ _ => norm_nonneg _)
      (h.incident v)
    obtain ⟨h1, h2⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨h1, hord e h1 fun h3 => (mem_union.mp (h3 h2)).elim hP hQ, h2⟩
  · refine le_trans (sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun _ _ _ => norm_nonneg _)
      (h.incident v)
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨h1, hord e h1 fun h4 => h3 fun x hx => ?_, h2⟩
    have h5 : Disjoint (Sp e) Q := (hends e h1).resolve_left (Finset.not_disjoint_iff.mpr ⟨v, h2, hP⟩)
    exact (mem_union.mp (h4 hx)).resolve_right (Finset.disjoint_left.mp h5 hx)

/-- The total norm of the terms that meet a region without large terms. -/
theorem sum_meet_le (h : OrdinaryTerms dst E k Sp ord κ r₀ b)
    (hD : ∀ e ∈ E, ¬ ord e → Disjoint (Sp e) D) :
    ∑ e ∈ E with ¬ Disjoint (Sp e) D, ‖k e‖ ≤ #D * b := by
  calc ∑ e ∈ E with ¬ Disjoint (Sp e) D, ‖k e‖
      ≤ ∑ e ∈ E with ¬ Disjoint (Sp e) D, ∑ v ∈ Sp e ∩ D, ‖k e‖ := by
        refine sum_le_sum fun e he => ?_
        obtain ⟨v, hv, hvD⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp he).2
        exact single_le_sum (f := fun _ => ‖k e‖) (fun _ _ => norm_nonneg _) (mem_inter.mpr ⟨hv, hvD⟩)
    _ = ∑ v ∈ D, ∑ e ∈ E with ord e ∧ v ∈ Sp e, ‖k e‖ := by
        refine sum_comm' fun e v => ?_
        simp only [mem_filter, mem_inter]
        constructor
        · rintro ⟨⟨he, h1⟩, hv, hvD⟩
          exact ⟨⟨he, not_not.mp fun h2 => h1 (hD e he h2), hv⟩, hvD⟩
        · rintro ⟨⟨he, -, hv⟩, hvD⟩
          exact ⟨⟨he, Finset.not_disjoint_iff.mpr ⟨v, hv, hvD⟩⟩, hv, hvD⟩
    _ ≤ ∑ _v ∈ D, b := sum_le_sum fun v _ => h.incident v
    _ = #D * b := by rw [sum_const, nsmul_eq_mul]

end OrdinaryTerms

end Hypotheses

section Checks
variable {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} {ι ι' : Type*} {E : Finset ι} {k : ι → Op W q}
  {Sp : ι → Finset W} {κ r₀ : ℕ} {b : ℝ} {N N' A C P Q : Finset W} {dst : W → W → ℕ}

/-- The hypotheses of Lemma 8 for the belt `N' \ N`. -/
theorem spinTerms_of_belt (herm : ∀ e ∈ E, (k e).IsHermitian) (hsupp : ∀ e ∈ E, SupportedOn (Sp e) (k e))
    (hends : ∀ e ∈ E, Disjoint (Sp e) N ∨ Sp e ⊆ N')
    (hcard : ∀ e ∈ E, ¬ Disjoint (Sp e) (N' \ N) → #(Sp e) ≤ κ)
    (hinc : ∀ v ∈ N' \ N, ∑ e ∈ E with v ∈ Sp e, ‖k e‖ ≤ b) : SpinTerms N N'ᶜ E k Sp κ b where
  herm := herm
  supp := hsupp
  ends e he := (hends e he).imp id fun h => disjoint_compl_right.mono_left h
  card e he hn := by
    refine hcard e he fun h => hn fun v hv => ?_
    have h1 := Finset.disjoint_left.mp h hv
    rw [mem_sdiff, not_and, not_not] at h1
    rw [mem_union, mem_compl]
    tauto
  incident v h1 h2 := hinc v (mem_sdiff.mpr ⟨by simpa using h2, h1⟩)

/-- The hypotheses of Lemma 8 for the overlap `A ∩ C`, if every term lies in `A` or in `C`. -/
theorem spinTerms_of_overlap (herm : ∀ e ∈ E, (k e).IsHermitian)
    (hsupp : ∀ e ∈ E, SupportedOn (Sp e) (k e)) (hinside : ∀ e ∈ E, Sp e ⊆ A ∨ Sp e ⊆ C)
    (hcard : ∀ e ∈ E, ¬ Disjoint (Sp e) (A ∩ C) → #(Sp e) ≤ κ)
    (hinc : ∀ v ∈ A ∩ C, ∑ e ∈ E with v ∈ Sp e, ‖k e‖ ≤ b) (hb : 0 ≤ b) :
    SpinTerms (A \ C) (C \ A) E k Sp κ b where
  herm := herm
  supp := hsupp
  ends e he := (hinside e he).symm.imp (fun h => (sdiff_disjoint.mono_right h).symm)
    fun h => (sdiff_disjoint.mono_right h).symm
  card e he hn := by
    refine hcard e he fun h => hn fun v hv => ?_
    have h1 := Finset.disjoint_left.mp h hv
    have h2 : v ∈ A ∨ v ∈ C := (hinside e he).imp (fun h => h hv) fun h => h hv
    rw [mem_inter] at h1
    rw [mem_union, mem_sdiff, mem_sdiff]
    tauto
  incident v h1 h2 := by
    by_cases h3 : v ∈ A ∩ C
    · exact hinc v h3
    · rw [mem_sdiff] at h1 h2
      rw [mem_inter] at h3
      refine (sum_eq_zero fun e he => ?_).trans_le hb
      obtain ⟨he, hv⟩ := mem_filter.mp he
      rcases hinside e he with h4 | h4
      · have := h4 hv
        tauto
      · have := h4 hv
        tauto

/-- A register of the end `P` that enters the sum is close to the belt. -/
theorem BeltTerms.exists_dist_le (h : BeltTerms dst P Q E k Sp κ r₀ b) {v : W}
    (hv : v ∈ crossSites E Sp P) : ∃ w, w ∉ P ∧ w ∉ Q ∧ dst v w ≤ r₀ := by
  obtain ⟨hvP, e, he, hve, h1⟩ := mem_crossSites.mp hv
  have h2 : Disjoint (Sp e) Q := (h.ends e he).resolve_left (Finset.not_disjoint_iff.mpr ⟨v, hve, hvP⟩)
  obtain ⟨w, hw, hwP⟩ := Finset.not_subset.mp h1
  have h3 := Finset.disjoint_left.mp h2 hw
  exact ⟨w, hwP, h3, h.diam e he (fun h4 => (mem_union.mp (h4 hw)).elim hwP h3) v hve w hw⟩

/-- The terms marked by `ord` in the first of two lists. -/
def onLeft (ord : ι → Prop) : ι ⊕ ι' → Prop := Sum.elim ord fun _ => False

instance (ord : ι → Prop) [DecidablePred ord] : DecidablePred (onLeft (ι' := ι') ord)
  | .inl e => inferInstanceAs (Decidable (ord e))
  | .inr _ => inferInstanceAs (Decidable False)

/-- Large terms can be added to a Hamiltonian. -/
theorem OrdinaryTerms.addLarge {ord : ι → Prop} [DecidablePred ord]
    (h : OrdinaryTerms dst E k Sp ord κ r₀ b) {E' : Finset ι'} {k' : ι' → Op W q} {Sp' : ι' → Finset W}
    (herm : ∀ e ∈ E', (k' e).IsHermitian) (hsupp : ∀ e ∈ E', SupportedOn (Sp' e) (k' e)) :
    OrdinaryTerms dst (E.disjSum E') (Sum.elim k k') (Sum.elim Sp Sp') (onLeft ord) κ r₀ b where
  herm o ho := by
    rcases o with e | e
    exacts [h.herm e (inl_mem_disjSum.mp ho), herm e (inr_mem_disjSum.mp ho)]
  supp o ho := by
    rcases o with e | e
    exacts [h.supp e (inl_mem_disjSum.mp ho), hsupp e (inr_mem_disjSum.mp ho)]
  nonneg := h.nonneg
  triangle := h.triangle
  card o ho hn := by
    rcases o with e | e
    exacts [h.card e (inl_mem_disjSum.mp ho) hn, (hn : False).elim]
  diam o ho hn := by
    rcases o with e | e
    exacts [h.diam e (inl_mem_disjSum.mp ho) hn, (hn : False).elim]
  incident v := by
    refine le_trans (le_of_eq ?_) (h.incident v)
    rw [sum_filter, sum_disjSum, sum_filter]
    refine (add_eq_left.mpr (sum_eq_zero fun e _ => if_neg fun h1 => h1.1)).trans ?_
    exact sum_congr rfl fun e _ => if_congr Iff.rfl rfl rfl

/-- The terms of an interaction on the torus are ordinary. The set `F` may contain any supports of diameter at
most `r₀`. -/
theorem _root_.GibbsDepth.Interaction.ordinaryTerms {L q r₀ : ℕ} [NeZero L] {J β : ℝ}
    (H : Interaction L q r₀ J) (hβ : 0 ≤ β) {F : Finset (Finset (Site L))} (hF : ∀ Z ∈ F, DiamLE Z r₀) :
    OrdinaryTerms Site.dist F (fun Z => (β : ℂ) • H.term Z) id (fun _ => True) ((2 * r₀ + 1) ^ 2) r₀
      (β * J) where
  herm Z _ := by
    rw [IsHermitian, conjTranspose_smul, (H.hermitian Z).eq, Complex.star_def, Complex.conj_ofReal]
  supp Z _ := (H.support Z).smul _
  nonneg := mul_nonneg hβ ((sum_nonneg fun _ _ => norm_nonneg _).trans (H.strength 0))
  triangle := EvoAux.site_dist_triangle
  card Z hZ _ := EvoAux.card_le_of_diamLE (hF Z hZ)
  diam Z hZ _ := hF Z hZ
  incident v := by
    simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ, ← mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (H.strength v)) hβ
    exact sum_le_sum_of_subset_of_nonneg (fun Z hZ => by simp at hZ ⊢; exact hZ.2)
      fun _ _ _ => norm_nonneg _

end Checks

end Reg

/-! ### Sources of the pressure estimate, and fields inside one end -/

namespace GibbsMarkov
open Reg Registers
open Gibbs (State)
open JointAreaLaws (left right)
open BufferDecay (buffer spinTri SpinTerms SpinConnects decayConst decayRate)

section Sources
variable {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} {ι : Type*} {E : Finset ι} {k : ι → Op W q}
  {Sp : ι → Finset W} {κ : ℕ} {b : ℝ} {P Q N N' : Finset W} {K : Op W q} {η : ℝ}

theorem spinTerms_symm (h : SpinTerms P Q E k Sp κ b) : SpinTerms Q P E k Sp κ b :=
  ⟨h.herm, h.supp, fun e he => (h.ends e he).symm, fun e he hn => h.card e he (by rwa [union_comm]),
    fun v h1 h2 => h.incident v h2 h1⟩

theorem lossBound_of_spinTerms [NeZero q] (hPQ : Disjoint P Q) (h : SpinTerms P Q E k Sp κ b)
    (hb : 0 ≤ b) {r : ι → ℕ} (hr : ∀ e ∈ E, ¬ Disjoint (Sp e) P → ¬ Sp e ⊆ P → ∀ l : List ι,
      (∀ f ∈ l, f ∈ E) → SpinConnects Sp P Q (Sp e \ P) l → r e ≤ l.length) :
    LossBound (∑ e ∈ E, k e) hPQ (decayConst q κ * (1 + b) *
      ∑ e ∈ E with ¬ Disjoint (Sp e) P ∧ ¬ Sp e ⊆ P,
        ‖k e‖ * Real.exp (-(decayRate q κ * (r e / (1 + b))))) :=
  fun _ _ hL hR hK X Y hXY => buffer_decay hPQ h hb hr hL hR hK X Y hXY

theorem buffer_compl (N N' : Finset W) : buffer N N'ᶜ = N' \ N := by
  ext v
  simp only [mem_compl, mem_union, mem_sdiff]
  tauto

theorem buffer_compl' (N N' : Finset W) : buffer N'ᶜ N = N' \ N := by
  ext v
  simp only [mem_compl, mem_union, mem_sdiff]
  tauto

/-- The information of a Gibbs state across a belt, in both languages. -/
theorem bufferInfo_le_of_state [NeZero q] (hK : K.IsHermitian) (hPQ : Disjoint N N'ᶜ)
    (h : ∀ σ : State (Word W q), σ.mat = gibbsState K →
      ThermalSeparability.conditional (σ.relabel (spinTri N N'ᶜ hPQ q)) ≤ η) :
    bufferInfo (R := fun _ : W => Fin q) (gibbsState K) N N' ≤ η := by
  have hd : IsDensity (gibbsState K) := isDensity_gibbsState hK
  have h1 := h (State.ofMatrix _ hd.psd hd.tr) (State.ofMatrix_mat _ _ _)
  rw [conditional_spinTri, State.ofMatrix_mat, buffer_compl] at h1
  exact h1

/-- The same with the ends exchanged. -/
theorem bufferInfo_le_of_state' [NeZero q] (hK : K.IsHermitian) (hPQ : Disjoint N'ᶜ N)
    (h : ∀ σ : State (Word W q), σ.mat = gibbsState K →
      ThermalSeparability.conditional (σ.relabel (spinTri N'ᶜ N hPQ q)) ≤ η) :
    bufferInfo (R := fun _ : W => Fin q) (gibbsState K) N N' ≤ η := by
  have hd : IsDensity (gibbsState K) := isDensity_gibbsState hK
  have h1 := h (State.ofMatrix _ hd.psd hd.tr) (State.ofMatrix_mat _ _ _)
  rw [conditional_spinTri, State.ofMatrix_mat, buffer_compl', cmi_comm] at h1
  exact h1

omit [Fintype W] in
/-- A chain of terms from the end `P` to the end `Q` covers their distance. -/
theorem chain_dist {dst : W → W → ℕ} {r₀ : ℕ} (htri : ∀ u v w, dst u w ≤ dst u v + dst v w)
    (hdiam : ∀ e ∈ E, ¬ Sp e ⊆ P ∪ Q → ∀ v ∈ Sp e, ∀ w ∈ Sp e, dst v w ≤ r₀) (l : List ι) :
    ∀ T : Finset W, (∀ f ∈ l, f ∈ E) → (∀ u ∈ T, ∀ w ∈ T, dst u w ≤ r₀) →
      SpinConnects Sp P Q (T \ P) l → ∀ u ∈ T, ∃ w ∈ Q, dst u w ≤ (l.length + 1) * r₀ := by
  induction l with
  | nil =>
    intro T _ hT hc u hu
    obtain ⟨w, hw, hwQ⟩ := Finset.not_disjoint_iff.mp (hc : ¬ Disjoint (T \ P) Q)
    exact ⟨w, hwQ, by simpa using hT u hu w (mem_sdiff.mp hw).1⟩
  | cons f l ih =>
    intro T hl hT hc u hu
    obtain ⟨h1, h2, h3⟩ := (hc : Disjoint (Sp f) P ∧ ¬ Disjoint (T \ P) (Sp f) ∧
      SpinConnects Sp P Q (Sp f) l)
    obtain ⟨x, hx, hxf⟩ := Finset.not_disjoint_iff.mp h2
    obtain ⟨hxT, hxP⟩ := mem_sdiff.mp hx
    have h4 := hT u hu x hxT
    by_cases hxQ : x ∈ Q
    · refine ⟨x, hxQ, h4.trans ?_⟩
      rw [List.length_cons]
      exact Nat.le_mul_of_pos_left r₀ (by omega)
    · have h5 := hdiam f (hl f List.mem_cons_self) fun h6 => (mem_union.mp (h6 hxf)).elim hxP hxQ
      obtain ⟨w, hw, h6⟩ := ih (Sp f) (fun f hf => hl f (List.mem_cons_of_mem _ hf)) h5
        (by rwa [sdiff_eq_self_of_disjoint h1]) x hxf
      refine ⟨w, hw, (htri u x w).trans ?_⟩
      rw [List.length_cons]
      calc dst u x + dst x w ≤ r₀ + (l.length + 1) * r₀ := add_le_add h4 h6
        _ = (l.length + 1 + 1) * r₀ := by ring

theorem decayRate_le_one (q κ : ℕ) [NeZero q] : decayRate q κ ≤ 1 := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ (2 * κ) := one_le_pow₀ hq
  have h2 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  rw [decayRate, div_le_one (by positivity)]
  nlinarith

/-- **The sum over the crossing terms, in terms of distances.** -/
theorem exists_steps [NeZero q] {dst : W → W → ℕ} {r₀ : ℕ} (hb : 0 ≤ b)
    (htri : ∀ u v w, dst u w ≤ dst u v + dst v w)
    (hends : ∀ e ∈ E, Disjoint (Sp e) P ∨ Disjoint (Sp e) Q)
    (hdiam : ∀ e ∈ E, ¬ Sp e ⊆ P ∪ Q → ∀ v ∈ Sp e, ∀ w ∈ Sp e, dst v w ≤ r₀)
    (hedge : ∀ v ∈ P, ∑ e ∈ E with v ∈ Sp e ∧ ¬ Sp e ⊆ P, ‖k e‖ ≤ b) {g : W → ℝ}
    (hg : ∀ v ∈ crossSites E Sp P, ∀ w ∈ Q, g v ≤ dst v w) :
    ∃ r : ι → ℕ, (∀ e ∈ E, ¬ Disjoint (Sp e) P → ¬ Sp e ⊆ P → ∀ l : List ι, (∀ f ∈ l, f ∈ E) →
        SpinConnects Sp P Q (Sp e \ P) l → r e ≤ l.length) ∧
      decayConst q κ * (1 + b) * ∑ e ∈ E with ¬ Disjoint (Sp e) P ∧ ¬ Sp e ⊆ P,
          ‖k e‖ * Real.exp (-(decayRate q κ * (r e / (1 + b)))) ≤
        beltConst q κ * (1 + b) ^ 2 * ∑ v ∈ crossSites E Sp P,
          Real.exp (-(beltRate q κ r₀ * g v / (1 + b))) := by
  have hr0 : (0 : ℝ) < r₀ + 1 := by positivity
  refine ⟨fun e => (Sp e ∩ P).sup fun v => ⌈g v / (r₀ + 1) - 1⌉₊, fun e he h1 h2 l hl hc => ?_, ?_⟩
  · refine Finset.sup_le fun v hv => Nat.ceil_le.mpr ?_
    obtain ⟨hv1, hv2⟩ := mem_inter.mp hv
    have h3 : Disjoint (Sp e) Q := (hends e he).resolve_left h1
    have h4 : ¬ Sp e ⊆ P ∪ Q := fun h5 => h2 fun x hx =>
      (mem_union.mp (h5 hx)).resolve_right (Finset.disjoint_left.mp h3 hx)
    obtain ⟨w, hw, h5⟩ := chain_dist htri hdiam l (Sp e) hl (hdiam e he h4) hc v hv1
    have h6 := hg v (mem_crossSites.mpr ⟨hv2, e, he, hv1, h2⟩) w hw
    have h7 : (dst v w : ℝ) ≤ (l.length + 1) * r₀ := by exact_mod_cast h5
    rw [sub_le_iff_le_add, div_le_iff₀ hr0]
    have h8 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    nlinarith
  · set F : W → ℝ := fun v => Real.exp (-(beltRate q κ r₀ * g v / (1 + b))) with hF
    have hF0 : ∀ v, 0 < F v := fun v => Real.exp_pos _
    set c := decayRate q κ with hc
    have hc0 : 0 < c := BufferDecay.decayRate_pos q κ
    have hc1 : c ≤ 1 := decayRate_le_one q κ
    have h1b : 0 < 1 + b := by linarith
    -- one term
    have h1 : ∀ e ∈ E.filter (fun e => ¬ Disjoint (Sp e) P ∧ ¬ Sp e ⊆ P),
        ‖k e‖ * Real.exp (-(c * ((((Sp e ∩ P).sup fun v => ⌈g v / (r₀ + 1) - 1⌉₊ : ℕ) : ℝ) / (1 + b)))) ≤
          ∑ v ∈ Sp e ∩ P, ‖k e‖ * (3 * F v) := by
      intro e he
      obtain ⟨-, h2, -⟩ := mem_filter.mp he
      obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp h2
      have hv := mem_inter.mpr ⟨hv1, hv2⟩
      refine le_trans ?_ (single_le_sum (fun v _ => mul_nonneg (norm_nonneg _)
        (mul_nonneg three_pos.le (hF0 v).le)) hv)
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h3 : g v / (r₀ + 1) - 1 ≤ (((Sp e ∩ P).sup fun v => ⌈g v / (r₀ + 1) - 1⌉₊ : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by
          exact_mod_cast Finset.le_sup (f := fun v => ⌈g v / (r₀ + 1) - 1⌉₊) hv)
      have h4 : -(c * ((((Sp e ∩ P).sup fun v => ⌈g v / (r₀ + 1) - 1⌉₊ : ℕ) : ℝ) / (1 + b))) ≤
          1 + -(beltRate q κ r₀ * g v / (1 + b)) := by
        have h5 : c * ((g v / (r₀ + 1) - 1) / (1 + b)) ≤
            c * ((((Sp e ∩ P).sup fun v => ⌈g v / (r₀ + 1) - 1⌉₊ : ℕ) : ℝ) / (1 + b)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 h1b.le) hc0.le
        have h6 : c * ((g v / (r₀ + 1) - 1) / (1 + b)) = beltRate q κ r₀ * g v / (1 + b) - c / (1 + b) := by
          rw [beltRate, ← hc]
          field_simp
        have h7 : c / (1 + b) ≤ 1 := (div_le_one h1b).mpr (by linarith)
        linarith
      refine (Real.exp_le_exp.mpr h4).trans ?_
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (hF0 v).le
    -- exchange the sums
    have h2 : ∑ e ∈ E with ¬ Disjoint (Sp e) P ∧ ¬ Sp e ⊆ P, ∑ v ∈ Sp e ∩ P, ‖k e‖ * (3 * F v) ≤
        ∑ v ∈ crossSites E Sp P, b * (3 * F v) := by
      have h3 : ∑ e ∈ E with ¬ Disjoint (Sp e) P ∧ ¬ Sp e ⊆ P, ∑ v ∈ Sp e ∩ P, ‖k e‖ * (3 * F v) =
          ∑ v ∈ crossSites E Sp P, ∑ e ∈ E with v ∈ Sp e ∧ ¬ Sp e ⊆ P, ‖k e‖ * (3 * F v) := by
        refine sum_comm' fun e v => ?_
        simp only [mem_filter, mem_inter, mem_crossSites]
        constructor
        · rintro ⟨⟨he, -, h5⟩, hv1, hv2⟩
          exact ⟨⟨he, hv1, h5⟩, hv2, e, he, hv1, h5⟩
        · rintro ⟨⟨he, hv1, h5⟩, hv2, -⟩
          exact ⟨⟨he, Finset.not_disjoint_iff.mpr ⟨v, hv1, hv2⟩, h5⟩, hv1, hv2⟩
      rw [h3]
      refine sum_le_sum fun v hv => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hedge v (crossSites_subset E Sp P hv))
        (mul_nonneg three_pos.le (hF0 v).le)
    have hD := BufferDecay.decayConst_pos q κ
    have h3 : 0 ≤ ∑ v ∈ crossSites E Sp P, F v := sum_nonneg fun v _ => (hF0 v).le
    calc decayConst q κ * (1 + b) * ∑ e ∈ E with ¬ Disjoint (Sp e) P ∧ ¬ Sp e ⊆ P, ‖k e‖ *
            Real.exp (-(c * ((((Sp e ∩ P).sup fun v => ⌈g v / (r₀ + 1) - 1⌉₊ : ℕ) : ℝ) / (1 + b))))
        ≤ decayConst q κ * (1 + b) * ∑ v ∈ crossSites E Sp P, b * (3 * F v) :=
          mul_le_mul_of_nonneg_left ((sum_le_sum h1).trans h2) (by positivity)
      _ = 3 * decayConst q κ * ((1 + b) * b) * ∑ v ∈ crossSites E Sp P, F v := by
          rw [← mul_sum, ← mul_sum]; ring
      _ ≤ 3 * decayConst q κ * (1 + b) ^ 2 * ∑ v ∈ crossSites E Sp P, F v := by
          gcongr
          nlinarith

end Sources

section Field
variable {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} {ι : Type*} {E : Finset ι} {k : ι → Op W q}
  {Sp : ι → Finset W} {κ : ℕ} {b : ℝ} {P Q J : Finset W} {B : Op W q}

/-- The terms `k` together with the operator `B`. -/
def addTerm (B : Op W q) (k : ι → Op W q) (o : Option ι) : Op W q := o.elim B k

/-- The supports of the terms in `addTerm`. -/
def addSupp (J : Finset W) (Sp : ι → Finset W) (o : Option ι) : Finset W := o.elim J Sp

omit [Fintype W] in
theorem sum_insertNone_filter {M : Type*} [AddCommMonoid M] (p : Option ι → Prop) [DecidablePred p]
    (f : Option ι → M) (h : ¬ p none) :
    ∑ o ∈ insertNone E with p o, f o = ∑ e ∈ E with p (some e), f (some e) := by
  rw [sum_filter, sum_insertNone, if_neg h, zero_add, sum_filter]

theorem spinTerms_addTerm (h : SpinTerms P Q E k Sp κ b) (hPQ : Disjoint P Q) (hJ : J ⊆ P ∨ J ⊆ Q)
    (hB : B.IsHermitian) (hBs : SupportedOn J B) :
    SpinTerms P Q (insertNone E) (addTerm B k) (addSupp J Sp) κ b where
  herm o ho := by
    rcases o with _ | e
    exacts [hB, h.herm e (some_mem_insertNone.mp ho)]
  supp o ho := by
    rcases o with _ | e
    exacts [hBs, h.supp e (some_mem_insertNone.mp ho)]
  ends o ho := by
    rcases o with _ | e
    · exact hJ.elim (fun h1 => Or.inr (hPQ.mono_left h1)) fun h1 => Or.inl (hPQ.symm.mono_left h1)
    · exact h.ends e (some_mem_insertNone.mp ho)
  card o ho hn := by
    rcases o with _ | e
    · exact absurd (hJ.elim (fun h1 => h1.trans subset_union_left) fun h1 => h1.trans subset_union_right) hn
    · exact h.card e (some_mem_insertNone.mp ho) hn
  incident v hvP hvQ := by
    rw [sum_insertNone_filter (fun o => v ∈ addSupp J Sp o) (fun o => ‖addTerm B k o‖)
      fun h1 => hJ.elim (fun h2 => hvP (h2 h1)) fun h2 => hvQ (h2 h1)]
    exact h.incident v hvP hvQ

omit [Fintype W] [DecidableEq W] in
/-- The added operator does not shorten the chains from one end to the other. -/
theorem exists_chain_of_addTerm (hJ : J ⊆ P ∨ J ⊆ Q) (l : List (Option ι)) :
    ∀ T : Finset W, (∀ f ∈ l, f ∈ insertNone E) → SpinConnects (addSupp J Sp) P Q T l →
      ∃ l' : List ι, l'.length ≤ l.length ∧ (∀ f ∈ l', f ∈ E) ∧ SpinConnects Sp P Q T l' := by
  induction l with
  | nil => exact fun T _ h => ⟨[], le_rfl, by simp, h⟩
  | cons o l ih =>
    intro T hl hc
    obtain ⟨h1, h2, h3⟩ := (hc : Disjoint (addSupp J Sp o) P ∧ ¬ Disjoint T (addSupp J Sp o) ∧
      SpinConnects (addSupp J Sp) P Q (addSupp J Sp o) l)
    rcases o with _ | e
    · obtain ⟨x, hx, hxJ⟩ := Finset.not_disjoint_iff.mp h2
      rcases hJ with h4 | h4
      · exact absurd (h4 hxJ) (Finset.disjoint_left.mp h1 hxJ)
      · exact ⟨[], Nat.zero_le _, by simp, Finset.not_disjoint_iff.mpr ⟨x, hx, h4 hxJ⟩⟩
    · obtain ⟨l', h4, h5, h6⟩ := ih _ (fun f hf => hl f (List.mem_cons_of_mem _ hf)) h3
      refine ⟨e :: l', by simpa using h4, fun f hf => ?_, h1, h2, h6⟩
      rcases List.mem_cons.mp hf with rfl | hf
      exacts [some_mem_insertNone.mp (hl _ List.mem_cons_self), h5 f hf]

variable {A C : Finset W} {KA : Op A q} {KC : Op C q}

/-- The Hamiltonian with a field, as a sum of terms. -/
theorem sum_addTerm
    (hK : place (R := fun _ : W => Fin q) A KA + place (R := fun _ : W => Fin q) C KC = ∑ e ∈ E, k e)
    (hJ : J ⊆ A) (F : Op J q) :
    place (R := fun _ : W => Fin q) A (KA - placeSub (R := fun _ : W => Fin q) hJ F) +
        place (R := fun _ : W => Fin q) C KC =
      ∑ o ∈ insertNone E, addTerm (-place (R := fun _ : W => Fin q) J F) k o := by
  have h1 : ∑ o ∈ insertNone E, addTerm (-place (R := fun _ : W => Fin q) J F) k o =
      -place (R := fun _ : W => Fin q) J F + ∑ e ∈ E, k e := sum_insertNone _ _
  have h2 : place (R := fun _ : W => Fin q) A (KA - placeSub (R := fun _ : W => Fin q) hJ F) =
      place (R := fun _ : W => Fin q) A KA - place (R := fun _ : W => Fin q) J F := by
    rw [map_sub, place_placeSub]
  rw [h1, h2, ← hK]
  abel

theorem isHermitian_field {F : Op J q} (hF : F.IsHermitian) :
    (-place (R := fun _ : W => Fin q) J F).IsHermitian :=
  (Separation.isHermitian_place (R := fun _ : W => Fin q) hF).neg

end Field

/-! #### The parts of a sum of terms on the two sides of a strip -/

section Split
variable {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {ι : Type*} {E : Finset ι}
  {k : ι → Op W q} {Sp : ι → Finset W} {C M C' J D₀ : Finset W} {Kc : Op C q} {η' H₀ Λ Λ₀ : ℝ}

/-- Everything in `StripSplit` except the pressure estimate, for a sum of terms. -/
theorem stripSplit_of_joint (hM : M ⊆ C) (hC' : C' ⊆ C) (hJ : J ⊆ M)
    (hcover : C ⊆ M ∪ C') (havoid : Disjoint (M ∩ C') (J ∪ D₀)) (herm : ∀ e ∈ E, (k e).IsHermitian)
    (hsupp : ∀ e ∈ E, SupportedOn (Sp e) (k e)) (hinside : ∀ e ∈ E, Sp e ⊆ M ∨ Sp e ⊆ C')
    (hK : place (R := fun _ : W => Fin q) C Kc = ∑ e ∈ E, k e)
    (hnorm : ∑ e ∈ E, ‖k e‖ ≤ Λ) (hnear : ∑ e ∈ E with ¬ Disjoint (Sp e) D₀, ‖k e‖ ≤ Λ₀)
    (hdim : #C * Real.log q ≤ Λ) (hdim₀ : #D₀ * Real.log q ≤ Λ₀)
    (joint : ∀ F : Op J q, F.IsHermitian → CompatiblePressure (R := fun _ : W => Fin q)
      (restrict M (∑ e ∈ E with Sp e ⊆ M, k e) - placeSub (R := fun _ : W => Fin q) hJ F)
      (restrict C' (∑ e ∈ E with ¬ Sp e ⊆ M, k e)) η') :
    StripSplit (R := fun _ : W => Fin q) hM hC' hJ D₀ Kc (restrict M (∑ e ∈ E with Sp e ⊆ M, k e))
      (restrict C' (∑ e ∈ E with ¬ Sp e ⊆ M, k e)) η' H₀ Λ Λ₀ := by
  have hle : ∀ (Z : Finset W) (p : ι → Prop) [DecidablePred p],
      ‖restrict Z (∑ e ∈ E with p e, k e)‖ ≤ Λ := fun Z p _ =>
    (norm_restrict_sum_le Z).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => norm_nonneg _).trans hnorm)
  have hherm : ∀ (Z : Finset W) (p : ι → Prop) [DecidablePred p],
      (restrict Z (∑ e ∈ E with p e, k e)).IsHermitian := fun Z p _ =>
    isHermitian_restrict_sum Z fun e he => herm e (mem_filter.mp he).1
  have hS₁ : SupportedOn M (∑ e ∈ E with Sp e ⊆ M, k e) := SupportedOn.sum fun e he =>
    (hsupp e (mem_filter.mp he).1).mono (mem_filter.mp he).2
  have hS₂ : SupportedOn C' (∑ e ∈ E with ¬ Sp e ⊆ M, k e) := SupportedOn.sum fun e he =>
    (hsupp e (mem_filter.mp he).1).mono ((hinside e (mem_filter.mp he).1).resolve_left (mem_filter.mp he).2)
  have hS₃ : SupportedOn (M \ D₀) (∑ e ∈ E with Sp e ⊆ M ∧ Disjoint (Sp e) D₀, k e) :=
    SupportedOn.sum fun e he => by
      obtain ⟨h1, h2, h3⟩ := mem_filter.mp he
      exact (hsupp e h1).mono (subset_sdiff.mpr ⟨h2, h3⟩)
  have hlog : ∀ Z : Finset W, ∑ i ∈ Z, Real.log (Fintype.card ((fun _ : W => Fin q) i)) =
      #Z * Real.log q := fun Z => by simp
  refine ⟨hcover, havoid, hherm M _, hherm C' _, ?_, fun F hF _ => joint F hF,
    ⟨restrict (M \ D₀) (∑ e ∈ E with Sp e ⊆ M ∧ Disjoint (Sp e) D₀, k e), hherm _ _, hle _ _, ?_⟩,
    hle M _, hle C' _, (hlog C).trans_le hdim, (hlog D₀).trans_le hdim₀⟩
  · refine place_injective (R := fun _ : W => Fin q) C ?_
    rw [map_add, place_placeSub, place_placeSub, place_restrict hS₁, place_restrict hS₂, hK]
    exact (sum_filter_add_sum_filter_not E (fun e => Sp e ⊆ M) k).symm
  · have h1 : ∑ e ∈ E with Sp e ⊆ M, k e - ∑ e ∈ E with Sp e ⊆ M ∧ Disjoint (Sp e) D₀, k e =
        ∑ e ∈ E with Sp e ⊆ M ∧ ¬ Disjoint (Sp e) D₀, k e := by
      rw [sub_eq_iff_eq_add, ← filter_filter, ← filter_filter, add_comm]
      exact (sum_filter_add_sum_filter_not _ (fun e => Disjoint (Sp e) D₀) k).symm
    rw [placeSub_restrict sdiff_subset hS₃, ← map_sub, h1]
    refine (norm_restrict_sum_le M).trans (le_trans ?_ hnear)
    exact sum_le_sum_of_subset_of_nonneg (fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1,
      (mem_filter.mp he).2.2⟩) fun _ _ _ => norm_nonneg _

omit [Fintype W] [NeZero q] in
theorem disjoint_of_avoid (hJ : J ⊆ M) (h : Disjoint (M ∩ C') (J ∪ D₀)) :
    Disjoint J C' := Finset.disjoint_left.mpr fun _ hx hx' =>
  Finset.disjoint_left.mp h (mem_inter.mpr ⟨hJ hx, hx'⟩) (mem_union_left _ hx)

omit [Fintype W] [NeZero q] in
/-- A term in `M ∪ C'` that does not meet both `M \ C'` and `C' \ M` lies in `M` or in `C'`. -/
theorem inside_of_ends (hcover : C ⊆ M ∪ C') (hsub : ∀ e ∈ E, Sp e ⊆ C)
    (hends : ∀ e ∈ E, Disjoint (Sp e) (M \ C') ∨ Disjoint (Sp e) (C' \ M)) :
    ∀ e ∈ E, Sp e ⊆ M ∨ Sp e ⊆ C' := by
  intro e he
  rcases hends e he with h | h
  · refine Or.inr fun v hv => ?_
    by_contra h1
    exact Finset.disjoint_left.mp h hv (mem_sdiff.mpr
      ⟨(mem_union.mp (hcover (hsub e he hv))).resolve_right h1, h1⟩)
  · refine Or.inl fun v hv => ?_
    by_contra h1
    exact Finset.disjoint_left.mp h hv (mem_sdiff.mpr
      ⟨(mem_union.mp (hcover (hsub e he hv))).resolve_left h1, h1⟩)

end Split

end GibbsMarkov

namespace Reg
open GibbsMarkov
open BufferDecay (SpinTerms SpinConnects decayConst decayRate)

section Lemma8
variable {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {ι : Type*} {E : Finset ι}
  {k : ι → Op W q} {Sp : ι → Finset W} {κ r₀ : ℕ} {b : ℝ} {N N' A C J : Finset W} {K : Op W q}
  {KA : Op A q} {KC : Op C q} {dst : W → W → ℕ} {g : W → ℝ}

/-! ### Lemma 8: the information across a belt -/

/-- **Lemma 8 for registers.** Let `N ⊆ N'` and let `K` be a sum of terms such that no term meets both `N` and
the outside of `N'`. The terms that meet the belt `N' \ N` act on at most `κ` registers and have total norm at
most `b` at every register of the belt. All other terms are arbitrary. The sum runs over the terms that
cross the inner boundary, from `N` into the belt, and `r e` is at most the number of steps from `e` to the
outside. -/
theorem bufferInfo_le_of_terms (hN : N ⊆ N') (hK : K = ∑ e ∈ E, k e) (h : SpinTerms N N'ᶜ E k Sp κ b)
    (hb : 0 ≤ b) {r : ι → ℕ} (hr : ∀ e ∈ E, ¬ Disjoint (Sp e) N → ¬ Sp e ⊆ N → ∀ l : List ι,
      (∀ f ∈ l, f ∈ E) → SpinConnects Sp N N'ᶜ (Sp e \ N) l → r e ≤ l.length) :
    bufferInfo (R := fun _ : W => Fin q) (gibbsState K) N N' ≤
      decayConst q κ * (1 + b) * ∑ e ∈ E with ¬ Disjoint (Sp e) N ∧ ¬ Sp e ⊆ N,
        ‖k e‖ * Real.exp (-(decayRate q κ * (r e / (1 + b)))) := by
  subst hK
  exact bufferInfo_le_of_state (EvoAux.isHermitian_sum h.herm) (disjoint_compl_right.mono_left hN) fun σ hσ =>
    buffer_cmi_decay _ h hb hr σ hσ

/-- **Lemma 8 for registers, with the ends exchanged.** The sum runs over the terms that cross the outer
boundary, from the outside of `N'` into the belt. -/
theorem bufferInfo_le_of_terms' (hN : N ⊆ N') (hK : K = ∑ e ∈ E, k e) (h : SpinTerms N N'ᶜ E k Sp κ b)
    (hb : 0 ≤ b) {r : ι → ℕ} (hr : ∀ e ∈ E, ¬ Disjoint (Sp e) N'ᶜ → ¬ Sp e ⊆ N'ᶜ → ∀ l : List ι,
      (∀ f ∈ l, f ∈ E) → SpinConnects Sp N'ᶜ N (Sp e \ N'ᶜ) l → r e ≤ l.length) :
    bufferInfo (R := fun _ : W => Fin q) (gibbsState K) N N' ≤
      decayConst q κ * (1 + b) * ∑ e ∈ E with ¬ Disjoint (Sp e) N'ᶜ ∧ ¬ Sp e ⊆ N'ᶜ,
        ‖k e‖ * Real.exp (-(decayRate q κ * (r e / (1 + b)))) := by
  subst hK
  exact bufferInfo_le_of_state' (EvoAux.isHermitian_sum h.herm) (disjoint_compl_right.mono_left hN).symm
    fun σ hσ => buffer_cmi_decay _ (spinTerms_symm h) hb hr σ hσ

/-- **Lemma 8 for registers, metric form.** The number `g v` is at most the distance of `v` from the outside
of `N'`. The sum runs over the registers `v` of `N` that lie in a term which is not contained in `N`. The
constants depend only on `q`, `κ` and `r₀`. -/
theorem bufferInfo_le_of_dist (hN : N ⊆ N') (hK : K = ∑ e ∈ E, k e)
    (h : BeltTerms dst N N'ᶜ E k Sp κ r₀ b) (hg : ∀ v ∈ crossSites E Sp N, ∀ w ∉ N', g v ≤ dst v w) :
    bufferInfo (R := fun _ : W => Fin q) (gibbsState K) N N' ≤ beltConst q κ * (1 + b) ^ 2 *
      ∑ v ∈ crossSites E Sp N, Real.exp (-(beltRate q κ r₀ * g v / (1 + b))) := by
  obtain ⟨r, h1, h2⟩ := exists_steps h.nonneg h.triangle h.ends h.diam h.edge
    fun v hv w hw => hg v hv w (mem_compl.mp hw)
  exact (bufferInfo_le_of_terms hN hK h.toSpinTerms h.nonneg h1).trans h2

/-- **Lemma 8 for registers, metric form, with the ends exchanged.** The number `g v` is at most the distance
of `v` from `N`. The sum runs over the registers `v` outside of `N'` that lie in a term which meets `N'`. -/
theorem bufferInfo_le_of_dist' (hN : N ⊆ N') (hK : K = ∑ e ∈ E, k e)
    (h : BeltTerms dst N'ᶜ N E k Sp κ r₀ b) (hg : ∀ v ∈ crossSites E Sp N'ᶜ, ∀ w ∈ N, g v ≤ dst v w) :
    bufferInfo (R := fun _ : W => Fin q) (gibbsState K) N N' ≤ beltConst q κ * (1 + b) ^ 2 *
      ∑ v ∈ crossSites E Sp N'ᶜ, Real.exp (-(beltRate q κ r₀ * g v / (1 + b))) := by
  obtain ⟨r, h1, h2⟩ := exists_steps h.nonneg h.triangle h.ends h.diam h.edge hg
  exact (bufferInfo_le_of_terms' hN hK (spinTerms_symm h.toSpinTerms) h.nonneg h1).trans h2

/-! ### Lemma 8: compatible pressures -/

/-- **Lemma 8 as a pressure estimate for registers, Eq. (311).** The Hamiltonians `KA` on `A` and `KC` on `C`
add up to a sum of terms, the ends are `A \ C` and `C \ A`, and the belt is the overlap `A ∩ C`. Terms inside
one end are arbitrary, and no term meets both ends. Registers outside `A ∪ C` are allowed. The sum runs over
the terms that cross from `A \ C` into the overlap. -/
theorem compatiblePressure_of_terms (hA : KA.IsHermitian) (hC : KC.IsHermitian)
    (hK : place (R := fun _ : W => Fin q) A KA + place (R := fun _ : W => Fin q) C KC = ∑ e ∈ E, k e)
    (h : SpinTerms (A \ C) (C \ A) E k Sp κ b) (hb : 0 ≤ b) {r : ι → ℕ}
    (hr : ∀ e ∈ E, ¬ Disjoint (Sp e) (A \ C) → ¬ Sp e ⊆ A \ C → ∀ l : List ι, (∀ f ∈ l, f ∈ E) →
      SpinConnects Sp (A \ C) (C \ A) (Sp e \ (A \ C)) l → r e ≤ l.length) :
    CompatiblePressure (R := fun _ : W => Fin q) KA KC (decayConst q κ * (1 + b) *
      ∑ e ∈ E with ¬ Disjoint (Sp e) (A \ C) ∧ ¬ Sp e ⊆ A \ C,
        ‖k e‖ * Real.exp (-(decayRate q κ * (r e / (1 + b))))) :=
  (lossBound_of_spinTerms disjoint_sdiff_sdiff h hb hr).compatiblePressure Subset.rfl Subset.rfl
    sdiff_disjoint sdiff_disjoint hA hC hK

/-- `compatiblePressure_of_terms` with the sum over the terms that cross from `C \ A` into the overlap. -/
theorem compatiblePressure_of_terms' (hA : KA.IsHermitian) (hC : KC.IsHermitian)
    (hK : place (R := fun _ : W => Fin q) A KA + place (R := fun _ : W => Fin q) C KC = ∑ e ∈ E, k e)
    (h : SpinTerms (A \ C) (C \ A) E k Sp κ b) (hb : 0 ≤ b) {r : ι → ℕ}
    (hr : ∀ e ∈ E, ¬ Disjoint (Sp e) (C \ A) → ¬ Sp e ⊆ C \ A → ∀ l : List ι, (∀ f ∈ l, f ∈ E) →
      SpinConnects Sp (C \ A) (A \ C) (Sp e \ (C \ A)) l → r e ≤ l.length) :
    CompatiblePressure (R := fun _ : W => Fin q) KA KC (decayConst q κ * (1 + b) *
      ∑ e ∈ E with ¬ Disjoint (Sp e) (C \ A) ∧ ¬ Sp e ⊆ C \ A,
        ‖k e‖ * Real.exp (-(decayRate q κ * (r e / (1 + b))))) :=
  (compatiblePressure_of_terms hC hA (by rw [add_comm, hK]) (spinTerms_symm h) hb hr).symm

/-- **The pressure estimate in metric form.** The number `g v` is at most the distance of `v` from `C \ A`.
The sum runs over the registers of `A \ C` in terms that are not contained in `A \ C`. -/
theorem compatiblePressure_of_dist (hA : KA.IsHermitian) (hC : KC.IsHermitian)
    (hK : place (R := fun _ : W => Fin q) A KA + place (R := fun _ : W => Fin q) C KC = ∑ e ∈ E, k e)
    (h : BeltTerms dst (A \ C) (C \ A) E k Sp κ r₀ b)
    (hg : ∀ v ∈ crossSites E Sp (A \ C), ∀ w ∈ C \ A, g v ≤ dst v w) :
    CompatiblePressure (R := fun _ : W => Fin q) KA KC (beltConst q κ * (1 + b) ^ 2 *
      ∑ v ∈ crossSites E Sp (A \ C), Real.exp (-(beltRate q κ r₀ * g v / (1 + b)))) := by
  obtain ⟨r, h1, h2⟩ := exists_steps h.nonneg h.triangle h.ends h.diam h.edge hg
  exact (compatiblePressure_of_terms hA hC hK h.toSpinTerms h.nonneg h1).mono h2

/-- `compatiblePressure_of_dist` with the sum over the registers of `C \ A`. The number `g v` is at most the
distance of `v` from `A \ C`. -/
theorem compatiblePressure_of_dist' (hA : KA.IsHermitian) (hC : KC.IsHermitian)
    (hK : place (R := fun _ : W => Fin q) A KA + place (R := fun _ : W => Fin q) C KC = ∑ e ∈ E, k e)
    (h : BeltTerms dst (C \ A) (A \ C) E k Sp κ r₀ b)
    (hg : ∀ v ∈ crossSites E Sp (C \ A), ∀ w ∈ A \ C, g v ≤ dst v w) :
    CompatiblePressure (R := fun _ : W => Fin q) KA KC (beltConst q κ * (1 + b) ^ 2 *
      ∑ v ∈ crossSites E Sp (C \ A), Real.exp (-(beltRate q κ r₀ * g v / (1 + b)))) :=
  (compatiblePressure_of_dist hC hA (by rw [add_comm, hK]) h hg).symm

/-! ### Lemma 8 with a field inside one end -/

/-- **The pressure estimate with a field inside one end.** In the situation of `compatiblePressure_of_terms`
an arbitrary field `F` on registers `J` in `A \ C` may be added to `KA`. The bound does not depend on the
field. In `StripSplit.joint` the ends are `M \ C'` and `C' \ M`, and `J` is the overlap with the outside. -/
theorem compatiblePressure_field_of_terms (hA : KA.IsHermitian) (hC : KC.IsHermitian)
    (hK : place (R := fun _ : W => Fin q) A KA + place (R := fun _ : W => Fin q) C KC = ∑ e ∈ E, k e)
    (h : SpinTerms (A \ C) (C \ A) E k Sp κ b) (hb : 0 ≤ b) {r : ι → ℕ}
    (hr : ∀ e ∈ E, ¬ Disjoint (Sp e) (A \ C) → ¬ Sp e ⊆ A \ C → ∀ l : List ι, (∀ f ∈ l, f ∈ E) →
      SpinConnects Sp (A \ C) (C \ A) (Sp e \ (A \ C)) l → r e ≤ l.length)
    (hJ : J ⊆ A) (hJC : Disjoint J C) {F : Op J q} (hF : F.IsHermitian) :
    CompatiblePressure (R := fun _ : W => Fin q) (KA - placeSub (R := fun _ : W => Fin q) hJ F) KC
      (decayConst q κ * (1 + b) * ∑ e ∈ E with ¬ Disjoint (Sp e) (A \ C) ∧ ¬ Sp e ⊆ A \ C,
        ‖k e‖ * Real.exp (-(decayRate q κ * (r e / (1 + b))))) := by
  have hJP : J ⊆ A \ C := subset_sdiff.mpr ⟨hJ, hJC⟩
  have h1 := compatiblePressure_of_terms (r := fun o => o.elim 0 r)
    (hA.sub (FieldsToPressure.placeSub_isHermitian (R := fun _ : W => Fin q) hJ hF)) hC
    (sum_addTerm hK hJ F) (spinTerms_addTerm h disjoint_sdiff_sdiff (Or.inl hJP) (isHermitian_field hF)
      (supportedOn_place J F).neg) hb (fun o ho h2 h3 l hl hc => by
        rcases o with _ | e
        · exact Nat.zero_le _
        · obtain ⟨l', h4, h5, h6⟩ := exists_chain_of_addTerm (Or.inl hJP) l _ hl hc
          exact (hr e (some_mem_insertNone.mp ho) h2 h3 l' h5 h6).trans h4)
  rw [sum_insertNone_filter (fun o => ¬ Disjoint (addSupp J Sp o) (A \ C) ∧ ¬ addSupp J Sp o ⊆ A \ C) _
    fun h2 => h2.2 hJP] at h1
  exact h1

/-- `compatiblePressure_field_of_terms` with the sum over the terms that cross from `C \ A` into the
overlap. -/
theorem compatiblePressure_field_of_terms' (hA : KA.IsHermitian) (hC : KC.IsHermitian)
    (hK : place (R := fun _ : W => Fin q) A KA + place (R := fun _ : W => Fin q) C KC = ∑ e ∈ E, k e)
    (h : SpinTerms (A \ C) (C \ A) E k Sp κ b) (hb : 0 ≤ b) {r : ι → ℕ}
    (hr : ∀ e ∈ E, ¬ Disjoint (Sp e) (C \ A) → ¬ Sp e ⊆ C \ A → ∀ l : List ι, (∀ f ∈ l, f ∈ E) →
      SpinConnects Sp (C \ A) (A \ C) (Sp e \ (C \ A)) l → r e ≤ l.length)
    (hJ : J ⊆ A) (hJC : Disjoint J C) {F : Op J q} (hF : F.IsHermitian) :
    CompatiblePressure (R := fun _ : W => Fin q) (KA - placeSub (R := fun _ : W => Fin q) hJ F) KC
      (decayConst q κ * (1 + b) * ∑ e ∈ E with ¬ Disjoint (Sp e) (C \ A) ∧ ¬ Sp e ⊆ C \ A,
        ‖k e‖ * Real.exp (-(decayRate q κ * (r e / (1 + b))))) := by
  have hJP : J ⊆ A \ C := subset_sdiff.mpr ⟨hJ, hJC⟩
  have h1 := compatiblePressure_of_terms' (r := fun o => o.elim 0 r)
    (hA.sub (FieldsToPressure.placeSub_isHermitian (R := fun _ : W => Fin q) hJ hF)) hC
    (sum_addTerm hK hJ F) (spinTerms_addTerm h disjoint_sdiff_sdiff (Or.inl hJP) (isHermitian_field hF)
      (supportedOn_place J F).neg) hb (fun o ho h2 h3 l hl hc => by
        rcases o with _ | e
        · exact Nat.zero_le _
        · obtain ⟨l', h4, h5, h6⟩ := exists_chain_of_addTerm (Or.inr hJP) l _ hl hc
          exact (hr e (some_mem_insertNone.mp ho) h2 h3 l' h5 h6).trans h4)
  rw [sum_insertNone_filter (fun o => ¬ Disjoint (addSupp J Sp o) (C \ A) ∧ ¬ addSupp J Sp o ⊆ C \ A) _
    fun h2 => h2.1 (disjoint_sdiff_sdiff.mono_left hJP)] at h1
  exact h1

/-- **The pressure estimate with a field, in metric form.** -/
theorem compatiblePressure_field_of_dist (hA : KA.IsHermitian) (hC : KC.IsHermitian)
    (hK : place (R := fun _ : W => Fin q) A KA + place (R := fun _ : W => Fin q) C KC = ∑ e ∈ E, k e)
    (h : BeltTerms dst (A \ C) (C \ A) E k Sp κ r₀ b)
    (hg : ∀ v ∈ crossSites E Sp (A \ C), ∀ w ∈ C \ A, g v ≤ dst v w)
    (hJ : J ⊆ A) (hJC : Disjoint J C) {F : Op J q} (hF : F.IsHermitian) :
    CompatiblePressure (R := fun _ : W => Fin q) (KA - placeSub (R := fun _ : W => Fin q) hJ F) KC
      (beltConst q κ * (1 + b) ^ 2 *
        ∑ v ∈ crossSites E Sp (A \ C), Real.exp (-(beltRate q κ r₀ * g v / (1 + b)))) := by
  obtain ⟨r, h1, h2⟩ := exists_steps h.nonneg h.triangle h.ends h.diam h.edge hg
  exact (compatiblePressure_field_of_terms hA hC hK h.toSpinTerms h.nonneg h1 hJ hJC hF).mono h2

/-- `compatiblePressure_field_of_dist` with the sum over the registers of `C \ A`. -/
theorem compatiblePressure_field_of_dist' (hA : KA.IsHermitian) (hC : KC.IsHermitian)
    (hK : place (R := fun _ : W => Fin q) A KA + place (R := fun _ : W => Fin q) C KC = ∑ e ∈ E, k e)
    (h : BeltTerms dst (C \ A) (A \ C) E k Sp κ r₀ b)
    (hg : ∀ v ∈ crossSites E Sp (C \ A), ∀ w ∈ A \ C, g v ≤ dst v w)
    (hJ : J ⊆ A) (hJC : Disjoint J C) {F : Op J q} (hF : F.IsHermitian) :
    CompatiblePressure (R := fun _ : W => Fin q) (KA - placeSub (R := fun _ : W => Fin q) hJ F) KC
      (beltConst q κ * (1 + b) ^ 2 *
        ∑ v ∈ crossSites E Sp (C \ A), Real.exp (-(beltRate q κ r₀ * g v / (1 + b)))) := by
  obtain ⟨r, h1, h2⟩ := exists_steps h.nonneg h.triangle h.ends h.diam h.edge hg
  exact (compatiblePressure_field_of_terms' hA hC hK (spinTerms_symm h.toSpinTerms) h.nonneg h1 hJ hJC
    hF).mono h2

end Lemma8

/-! ### The data of Lemma 20 -/

section Split
variable {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {ι : Type*} {E : Finset ι}
  {k : ι → Op W q} {Sp : ι → Finset W} {κ r₀ : ℕ} {b : ℝ} {C M C' J D₀ : Finset W} {Kc : Op C q}
  {dst : W → W → ℕ} {g : W → ℝ} {η' H₀ Λ Λ₀ : ℝ}

/-- **The data of Lemma 20 from a sum of terms.** The Hamiltonian `Kc` on `C = M ∪ C'` is a sum of terms in
`C`, and no term meets both sides of the strip `M ∩ C'`, so every term lies in `M` or in `C'`. The terms that
meet the strip are ordinary. The strip avoids the overlap `J` and the few registers `D₀`, and `g v` is at most
the distance of `v` from the other side of the strip. The terms in `M` form `KM`, and the others form `K'`.
The sum in the loss runs over the side `M \ C'`. -/
theorem stripSplit_of_dist (hM : M ⊆ C) (hC' : C' ⊆ C) (hJ : J ⊆ M) (hcover : C ⊆ M ∪ C')
    (havoid : Disjoint (M ∩ C') (J ∪ D₀)) (hsub : ∀ e ∈ E, Sp e ⊆ C)
    (hK : place (R := fun _ : W => Fin q) C Kc = ∑ e ∈ E, k e)
    (h : BeltTerms dst (M \ C') (C' \ M) E k Sp κ r₀ b)
    (hg : ∀ v ∈ crossSites E Sp (M \ C'), ∀ w ∈ C' \ M, g v ≤ dst v w)
    (hη : beltConst q κ * (1 + b) ^ 2 *
      ∑ v ∈ crossSites E Sp (M \ C'), Real.exp (-(beltRate q κ r₀ * g v / (1 + b))) ≤ η')
    (hnorm : ∑ e ∈ E, ‖k e‖ ≤ Λ) (hnear : ∑ e ∈ E with ¬ Disjoint (Sp e) D₀, ‖k e‖ ≤ Λ₀)
    (hdim : #C * Real.log q ≤ Λ) (hdim₀ : #D₀ * Real.log q ≤ Λ₀) :
    StripSplit (R := fun _ : W => Fin q) hM hC' hJ D₀ Kc (restrict M (∑ e ∈ E with Sp e ⊆ M, k e))
      (restrict C' (∑ e ∈ E with ¬ Sp e ⊆ M, k e)) η' H₀ Λ Λ₀ := by
  have hinside := inside_of_ends hcover hsub h.ends
  refine stripSplit_of_joint hM hC' hJ hcover havoid h.herm h.supp hinside hK hnorm hnear hdim hdim₀
    fun F hF => (compatiblePressure_field_of_dist (isHermitian_restrict_sum M fun e he =>
      h.herm e (mem_filter.mp he).1) (isHermitian_restrict_sum C' fun e he => h.herm e (mem_filter.mp he).1)
      ?_ h hg hJ (disjoint_of_avoid hJ havoid) hF).mono hη
  rw [place_restrict_sum (fun e he => h.supp e (mem_filter.mp he).1) fun e he => (mem_filter.mp he).2,
    place_restrict_sum (fun e he => h.supp e (mem_filter.mp he).1) fun e he =>
      (hinside e (mem_filter.mp he).1).resolve_left (mem_filter.mp he).2]
  exact sum_filter_add_sum_filter_not E (fun e => Sp e ⊆ M) k

/-- `stripSplit_of_dist` with the sum in the loss over the side `C' \ M`. -/
theorem stripSplit_of_dist' (hM : M ⊆ C) (hC' : C' ⊆ C) (hJ : J ⊆ M) (hcover : C ⊆ M ∪ C')
    (havoid : Disjoint (M ∩ C') (J ∪ D₀)) (hsub : ∀ e ∈ E, Sp e ⊆ C)
    (hK : place (R := fun _ : W => Fin q) C Kc = ∑ e ∈ E, k e)
    (h : BeltTerms dst (C' \ M) (M \ C') E k Sp κ r₀ b)
    (hg : ∀ v ∈ crossSites E Sp (C' \ M), ∀ w ∈ M \ C', g v ≤ dst v w)
    (hη : beltConst q κ * (1 + b) ^ 2 *
      ∑ v ∈ crossSites E Sp (C' \ M), Real.exp (-(beltRate q κ r₀ * g v / (1 + b))) ≤ η')
    (hnorm : ∑ e ∈ E, ‖k e‖ ≤ Λ) (hnear : ∑ e ∈ E with ¬ Disjoint (Sp e) D₀, ‖k e‖ ≤ Λ₀)
    (hdim : #C * Real.log q ≤ Λ) (hdim₀ : #D₀ * Real.log q ≤ Λ₀) :
    StripSplit (R := fun _ : W => Fin q) hM hC' hJ D₀ Kc (restrict M (∑ e ∈ E with Sp e ⊆ M, k e))
      (restrict C' (∑ e ∈ E with ¬ Sp e ⊆ M, k e)) η' H₀ Λ Λ₀ := by
  have hinside := inside_of_ends hcover hsub fun e he => (h.ends e he).symm
  refine stripSplit_of_joint hM hC' hJ hcover havoid h.herm h.supp hinside hK hnorm hnear hdim hdim₀
    fun F hF => (compatiblePressure_field_of_dist' (isHermitian_restrict_sum M fun e he =>
      h.herm e (mem_filter.mp he).1) (isHermitian_restrict_sum C' fun e he => h.herm e (mem_filter.mp he).1)
      ?_ h hg hJ (disjoint_of_avoid hJ havoid) hF).mono hη
  rw [place_restrict_sum (fun e he => h.supp e (mem_filter.mp he).1) fun e he => (mem_filter.mp he).2,
    place_restrict_sum (fun e he => h.supp e (mem_filter.mp he).1) fun e he =>
      (hinside e (mem_filter.mp he).1).resolve_left (mem_filter.mp he).2]
  exact sum_filter_add_sum_filter_not E (fun e => Sp e ⊆ M) k

end Split

/-! ### Lemma 22 for registers -/

section Strips
variable {W : Type} {ι I : Type*} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {E : Finset ι}
  {k : ι → Op W q} {Sp : ι → Finset W} {ord exc : ι → Prop} [DecidablePred ord] [DecidablePred exc]
  {B : I → Finset W} {big : I → Prop} {ch : W → ℕ} {κ m h H : ℕ} {d tot βh βH C₀ C₁ c : ℝ}
  {N N' A C P Q : Finset W} {K : Op W q} {KA : Op A q} {KC : Op C q}

open ManyStrips (StripSystem stripConst)

/-- **Lemma 22 for registers.** The strips form the belt `N' \ N`, and the left end of the system of strips is
`N`. -/
theorem bufferInfo_le_of_strips (hs : StripSystem N N'ᶜ E k Sp ord exc B big ch κ m h H d tot βh βH)
    (hK : K = ∑ e ∈ E, k e) (hc : 0 < c) (hd : 1 ≤ d) (hh : c * d ^ 8 ≤ h) (hH : c * d ^ 20 ≤ H)
    (hm : c * d ^ 32 ≤ m) (htot : tot ≤ Real.exp (C₀ * d ^ 4)) (hβh : βh ≤ C₁ * d ^ 9)
    (hβH : βH ≤ C₁ * d ^ 21) :
    bufferInfo (R := fun _ : W => Fin q) (gibbsState K) N N' ≤
      stripConst q κ C₀ C₁ c * Real.exp (-(d ^ 5 / 2)) := by
  subst hK
  exact bufferInfo_le_of_state (EvoAux.isHermitian_sum hs.herm) hs.disj_ends fun σ hσ =>
    many_strips_cmi_decay hs hc hd hh hH hm htot hβh hβH σ hσ

/-- **Lemma 22 for registers, with the ends exchanged.** The strips form the belt `N' \ N`, and the left end
of the system of strips is the outside of `N'`. -/
theorem bufferInfo_le_of_strips' (hs : StripSystem N'ᶜ N E k Sp ord exc B big ch κ m h H d tot βh βH)
    (hK : K = ∑ e ∈ E, k e) (hc : 0 < c) (hd : 1 ≤ d) (hh : c * d ^ 8 ≤ h) (hH : c * d ^ 20 ≤ H)
    (hm : c * d ^ 32 ≤ m) (htot : tot ≤ Real.exp (C₀ * d ^ 4)) (hβh : βh ≤ C₁ * d ^ 9)
    (hβH : βH ≤ C₁ * d ^ 21) :
    bufferInfo (R := fun _ : W => Fin q) (gibbsState K) N N' ≤
      stripConst q κ C₀ C₁ c * Real.exp (-(d ^ 5 / 2)) := by
  subst hK
  exact bufferInfo_le_of_state' (EvoAux.isHermitian_sum hs.herm) hs.disj_ends fun σ hσ =>
    many_strips_cmi_decay hs hc hd hh hH hm htot hβh hβH σ hσ

/-- **Lemma 22 as a pressure estimate for registers, Eq. (311).** The ends `P` and `Q` of the system of strips
contain `A \ C` and `C \ A`. They may contain registers outside `A ∪ C`, which are not used. The strips form
the overlap `A ∩ C`. -/
theorem compatiblePressure_of_stripSystem
    (hs : StripSystem P Q E k Sp ord exc B big ch κ m h H d tot βh βH) (hP : A \ C ⊆ P) (hQ : C \ A ⊆ Q)
    (hPC : Disjoint P C) (hQA : Disjoint Q A) (hA : KA.IsHermitian) (hC : KC.IsHermitian)
    (hK : place (R := fun _ : W => Fin q) A KA + place (R := fun _ : W => Fin q) C KC = ∑ e ∈ E, k e)
    (hc : 0 < c) (hd : 1 ≤ d) (hh : c * d ^ 8 ≤ h) (hH : c * d ^ 20 ≤ H) (hm : c * d ^ 32 ≤ m)
    (htot : tot ≤ Real.exp (C₀ * d ^ 4)) (hβh : βh ≤ C₁ * d ^ 9) (hβH : βH ≤ C₁ * d ^ 21) :
    CompatiblePressure (R := fun _ : W => Fin q) KA KC
      (stripConst q κ C₀ C₁ c * Real.exp (-(d ^ 5 / 2))) :=
  LossBound.compatiblePressure (hPQ := hs.disj_ends) (fun _ _ hL hR hK X Y hXY =>
    many_strips_decay hs hc hd hh hH hm htot hβh hβH hL hR hK X Y hXY) hP hQ hPC hQA hA hC hK

/-- **Lemma 22 for the ends `A \ C` and `C \ A`.** The strips form the overlap `A ∩ C`. -/
theorem compatiblePressure_of_strips
    (hs : StripSystem (A \ C) (C \ A) E k Sp ord exc B big ch κ m h H d tot βh βH)
    (hA : KA.IsHermitian) (hC : KC.IsHermitian)
    (hK : place (R := fun _ : W => Fin q) A KA + place (R := fun _ : W => Fin q) C KC = ∑ e ∈ E, k e)
    (hc : 0 < c) (hd : 1 ≤ d) (hh : c * d ^ 8 ≤ h) (hH : c * d ^ 20 ≤ H) (hm : c * d ^ 32 ≤ m)
    (htot : tot ≤ Real.exp (C₀ * d ^ 4)) (hβh : βh ≤ C₁ * d ^ 9) (hβH : βH ≤ C₁ * d ^ 21) :
    CompatiblePressure (R := fun _ : W => Fin q) KA KC
      (stripConst q κ C₀ C₁ c * Real.exp (-(d ^ 5 / 2))) :=
  compatiblePressure_of_stripSystem hs Subset.rfl Subset.rfl sdiff_disjoint sdiff_disjoint hA hC hK hc hd
    hh hH hm htot hβh hβH

/-- **Lemma 22 for the ends `C \ A` and `A \ C`**, where the left end of the system of strips is `C \ A`. -/
theorem compatiblePressure_of_strips'
    (hs : StripSystem (C \ A) (A \ C) E k Sp ord exc B big ch κ m h H d tot βh βH)
    (hA : KA.IsHermitian) (hC : KC.IsHermitian)
    (hK : place (R := fun _ : W => Fin q) A KA + place (R := fun _ : W => Fin q) C KC = ∑ e ∈ E, k e)
    (hc : 0 < c) (hd : 1 ≤ d) (hh : c * d ^ 8 ≤ h) (hH : c * d ^ 20 ≤ H) (hm : c * d ^ 32 ≤ m)
    (htot : tot ≤ Real.exp (C₀ * d ^ 4)) (hβh : βh ≤ C₁ * d ^ 9) (hβH : βH ≤ C₁ * d ^ 21) :
    CompatiblePressure (R := fun _ : W => Fin q) KA KC
      (stripConst q κ C₀ C₁ c * Real.exp (-(d ^ 5 / 2))) :=
  (compatiblePressure_of_strips hs hC hA (by rw [add_comm, hK]) hc hd hh hH hm htot hβh hβH).symm

end Strips

end Reg

namespace Reg
open GibbsMarkov Registers

/-! ### Unused registers and changes of the register set -/

section Push
variable {W W' W'' : Type*} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] [Fintype W'']
  [DecidableEq W''] {q : ℕ} {A B : Finset W} {η : ℝ}

/-- Words on `W` as pairs of a word on `W'`, read along `φ`, and a word on the other registers. -/
def wordSplit (φ : W' ↪ W) (q : ℕ) : Word W' q × Word ((univ.map φ)ᶜ : Finset W) q ≃ Word W q :=
  (((univEquiv (R := fun _ : W' => Fin q)).symm.trans
    (mapPart (R := fun _ : W => Fin q) φ rfl)).prodCongr (Equiv.refl _)).trans
      (glue (R := fun _ : W => Fin q) (univ.map φ))

/-- **The image of an operator under an injection of registers.** The operator `push φ K` acts as `K` on the
registers `φ x` and as the identity on all others. -/
def push (φ : W' ↪ W) : Op W' q →⋆ₐ[ℂ] Op W q := amp (wordSplit φ q)

theorem push_apply (φ : W' ↪ W) (K : Op W' q) (i j : Word W q) : push φ K i j =
    if ∀ x, x ∉ univ.map φ → i x = j x then K (fun y => i (φ y)) fun y => j (φ y) else 0 := by
  have h1 : ∀ i : Word W q, ((wordSplit φ q).symm i).1 = fun y => i (φ y) := fun i => funext fun y =>
    Separation.mapPart_symm_apply (R := fun _ : W => Fin q) φ rfl
      ((univ.map φ).restrict (π := fun _ : W => Fin q) i) (mem_univ y) (mem_map_of_mem φ (mem_univ y))
  change (if ((wordSplit φ q).symm i).2 = ((wordSplit φ q).symm j).2 then
    K ((wordSplit φ q).symm i).1 ((wordSplit φ q).symm j).1 else 0) = _
  rw [h1, h1]
  exact if_congr ⟨fun h x hx => congrFun h ⟨x, mem_compl.mpr hx⟩,
    fun h => funext fun x => h x (mem_compl.mp x.2)⟩ rfl rfl

theorem push_isHermitian (φ : W' ↪ W) {K : Op W' q} (hK : K.IsHermitian) : (push φ K).IsHermitian :=
  amp_isHermitian _ hK

theorem norm_push [NeZero q] (φ : W' ↪ W) (K : Op W' q) : ‖push φ K‖ = ‖K‖ := norm_amp _ K

/-- Operators can be moved in stages. -/
theorem push_push (φ : W' ↪ W) (ψ : W'' ↪ W') (K : Op W'' q) : push φ (push ψ K) = push (ψ.trans φ) K := by
  ext i j
  rw [push_apply, push_apply, push_apply, ← ite_and]
  refine if_congr ⟨fun h x hx => ?_, fun h => ⟨fun x hx => h x fun h1 => hx ?_, fun y hy =>
    h (φ y) fun h1 => hy ?_⟩⟩ rfl rfl
  · by_cases h1 : x ∈ univ.map φ
    · obtain ⟨y, -, rfl⟩ := mem_map.mp h1
      refine h.2 y fun h2 => hx ?_
      obtain ⟨z, -, rfl⟩ := mem_map.mp h2
      exact mem_map.mpr ⟨z, mem_univ z, rfl⟩
    · exact h.1 x h1
  · obtain ⟨z, -, rfl⟩ := mem_map.mp h1
    exact mem_map_of_mem φ (mem_univ _)
  · obtain ⟨z, -, hz⟩ := mem_map.mp h1
    exact mem_map.mpr ⟨z, mem_univ z, φ.injective hz⟩

theorem supportedOn_push (φ : W' ↪ W) {Z : Finset W'} {K : Op W' q} (hK : SupportedOn Z K) :
    SupportedOn (Z.map φ) (push φ K) := by
  have key : ∀ i j : Word W q, AgreeOff (Z.map φ) i j ↔
      (∀ x, x ∉ univ.map φ → i x = j x) ∧ AgreeOff Z (fun y => i (φ y)) fun y => j (φ y) := by
    intro i j
    refine ⟨fun h => ⟨fun x hx => h x fun h1 => hx (map_subset_map.mpr (subset_univ Z) h1),
      fun y hy => h (φ y) fun h1 => hy ((mem_map' φ).mp h1)⟩, fun h x hx => ?_⟩
    by_cases h1 : x ∈ univ.map φ
    · obtain ⟨y, -, rfl⟩ := mem_map.mp h1
      exact h.2 y fun h2 => hx (mem_map_of_mem φ h2)
    · exact h.1 x h1
  refine ⟨fun i j hij => ?_, fun i j i' j' hij hij' hi hj => ?_⟩
  · rw [push_apply]
    split_ifs with h1
    · exact hK.zero _ _ fun h2 => hij ((key i j).mpr ⟨h1, h2⟩)
    · rfl
  · rw [push_apply, push_apply, if_pos ((key i j).mp hij).1, if_pos ((key i' j').mp hij').1]
    exact hK.same _ _ _ _ ((key i j).mp hij).2 ((key i' j').mp hij').2
      (fun y hy => hi _ (mem_map_of_mem φ hy)) fun y hy => hj _ (mem_map_of_mem φ hy)

/-- Every operator on the registers `φ x` is an image. -/
theorem exists_push_eq (φ : W' ↪ W) {K : Op W q} (hK : SupportedOn (univ.map φ) K) :
    ∃ K' : Op W' q, push φ K' = K := by
  refine ⟨(restrict (univ.map φ) K).submatrix
    ((univEquiv (R := fun _ : W' => Fin q)).symm.trans (mapPart (R := fun _ : W => Fin q) φ rfl))
    ((univEquiv (R := fun _ : W' => Fin q)).symm.trans (mapPart (R := fun _ : W => Fin q) φ rfl)), ?_⟩
  have h1 : ∀ i : Word W q, ((univEquiv (R := fun _ : W' => Fin q)).symm.trans
      (mapPart (R := fun _ : W => Fin q) φ rfl)) (fun y => i (φ y)) = (univ.map φ).restrict i := by
    intro i
    funext ⟨x, hx⟩
    obtain ⟨y, -, rfl⟩ := mem_map.mp hx
    exact mapPart_apply (R := fun _ : W => Fin q) φ rfl _ (mem_univ y) hx
  conv_rhs => rw [← embed_restrict hK]
  ext i j
  rw [push_apply, embed_apply, submatrix_apply, h1, h1]
  rfl

/-- **Unused registers.** If `K` acts only on the registers `φ x`, then every other register contributes
`log q` to the pressure. -/
theorem pressure_push [NeZero q] (φ : W' ↪ W) {K : Op W' q} (hK : K.IsHermitian) :
    pressure (push φ K) = pressure K +
      ((Fintype.card W : ℝ) - Fintype.card W') * Real.log q := by
  have h1 : (#(univ.map φ)ᶜ : ℝ) = (Fintype.card W : ℝ) - Fintype.card W' := by
    have h2 := card_compl_add_card (univ.map φ)
    rw [card_map, card_univ] at h2
    rw [← h2]
    push_cast
    ring
  rw [← h1, ← log_card_word (q := q) (univ.map φ)ᶜ]
  exact pressure_amp (wordSplit φ q) hK

/-- The image of an operator is dual to the state of a subfamily of registers. -/
theorem trace_pull_mul (φ : W' ↪ W) (ρ : Op W q) (K : Op W' q) :
    (pull (R := fun _ : W => Fin q) φ ρ * K).trace = (ρ * push φ K).trace :=
  trace_ptr_mul (wordSplit φ q) ρ K

/-- `pressure_push` for the registers of a region of another family. -/
theorem pressure_push_coe {ι : Type*} [DecidableEq ι] [NeZero q] {T : Finset ι} (ψ : T ↪ W) {K : Op T q}
    (hK : K.IsHermitian) :
    pressure (push ψ K) = pressure K + ((Fintype.card W : ℝ) - #T) * Real.log q := by
  rw [pressure_push ψ hK, Fintype.card_coe]

/-- Comparisons of two pressures are the same on `W'` and on `W`. -/
theorem pressure_push_le_iff [NeZero q] (φ : W' ↪ W) {K L : Op W' q} (hK : K.IsHermitian)
    (hL : L.IsHermitian) : pressure (push φ K) - η ≤ pressure (push φ L) ↔ pressure K - η ≤ pressure L := by
  rw [pressure_push φ hK, pressure_push φ hL]
  constructor <;> intro h <;> linarith

/-- The operators placed on a region are images under the inclusion. -/
theorem place_eq_push (A : Finset W) (X : Op A q) :
    place (R := fun _ : W => Fin q) A X = push (Function.Embedding.subtype (· ∈ A)) X := by
  ext i j
  rw [place_apply, push_apply]
  have h1 : ∀ x, x ∈ (univ : Finset A).map (Function.Embedding.subtype (· ∈ A)) ↔ x ∈ A := fun x => by
    simp
  exact if_congr (forall_congr' fun x => by rw [h1]) rfl rfl

theorem pressure_place [NeZero q] {X : Op A q} (hX : X.IsHermitian) :
    pressure (place (R := fun _ : W => Fin q) A X) = pressure X +
      ((Fintype.card W : ℝ) - #A) * Real.log q := by
  rw [place_eq_push, pressure_push _ hX, Fintype.card_coe]

/-- **Unused registers**, for an operator supported on `A` and its restriction to `A`. -/
theorem pressure_eq_restrict [NeZero q] {K : Op W q} (hK : K.IsHermitian) (hA : SupportedOn A K) :
    pressure K = pressure (restrict A K) + ((Fintype.card W : ℝ) - #A) * Real.log q := by
  rw [← pressure_place (restrict_isHermitian A hK), place_restrict hA]

/-- Comparisons of two pressures are the same for operators supported on `A` and for their restrictions. -/
theorem pressure_restrict_le_iff [NeZero q] {K L : Op W q} (hK : K.IsHermitian) (hL : L.IsHermitian)
    (hKA : SupportedOn A K) (hLA : SupportedOn A L) :
    pressure (restrict A K) - η ≤ pressure (restrict A L) ↔ pressure K - η ≤ pressure L := by
  rw [pressure_eq_restrict hK hKA, pressure_eq_restrict hL hLA]
  constructor <;> intro h <;> linarith

/-- An operator on a smaller region is moved along the restriction of the injection. -/
theorem push_placeSub {ι : Type*} [DecidableEq ι] {A B : Finset ι} (ψ : B ↪ W) (h : A ⊆ B) (X : Op A q) :
    push ψ (placeSub (R := fun _ : ι => Fin q) h X) =
      push ((Subtype.impEmbedding (· ∈ A) (· ∈ B) fun _ hx => h hx).trans ψ) X := by
  rw [← push_push]
  congr 1
  ext i j
  rw [FieldsToPressure.placeSub_apply, push_apply]
  have h1 : ∀ x : B, x ∈ (univ : Finset A).map (Subtype.impEmbedding (· ∈ A) (· ∈ B) fun _ hx => h hx) ↔
      (x : ι) ∈ A := by
    intro x
    rw [mem_map]
    constructor
    · rintro ⟨y, -, rfl⟩
      exact y.2
    · exact fun hx => ⟨⟨x, hx⟩, mem_univ _, rfl⟩
  exact if_congr (forall_congr' fun x => by rw [h1]) rfl rfl

/-- An operator on a relabelled region is moved along the composition. -/
theorem push_lift {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι'] (φ : ι' ↪ ι) {A : Finset ι'} {S : Finset ι}
    (hS : A.map φ = S) (ψ : S ↪ W) (χ : A ↪ W) (hχ : ∀ x : A, χ x = ψ ⟨φ x, hS ▸ mem_map_of_mem φ x.2⟩)
    (X : Op A q) : push ψ (Separation.lift (R := fun _ : ι => Fin q) φ hS X) = push χ X := by
  ext i j
  rw [push_apply, push_apply]
  have h1 : ∀ x, x ∈ univ.map ψ ↔ x ∈ univ.map χ := by
    intro x
    rw [mem_map, mem_map]
    constructor
    · rintro ⟨⟨s, hs⟩, -, rfl⟩
      obtain ⟨a, ha, rfl⟩ := mem_map.mp (hS.symm ▸ hs)
      exact ⟨⟨a, ha⟩, mem_univ _, hχ _⟩
    · rintro ⟨a, -, rfl⟩
      exact ⟨_, mem_univ _, (hχ a).symm⟩
  refine if_congr (forall_congr' fun x => by rw [h1]) ?_ rfl
  have h2 : ∀ i : Word W q, (mapPart (R := fun _ : ι => Fin q) φ hS).symm (fun y => i (ψ y)) =
      fun y => i (χ y) := by
    intro i
    funext ⟨a, ha⟩
    refine (Separation.mapPart_symm_apply (R := fun _ : ι => Fin q) φ hS _ ha
      (hS ▸ mem_map_of_mem φ ha)).trans ?_
    exact congrArg i (hχ ⟨a, ha⟩).symm
  rw [Separation.lift, submatrix_apply, h2, h2]

end Push

end Reg

namespace Sectors
open Reg GibbsMarkov

section Storage
variable {W 𝒥 V : Type*} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] [Fintype V] [DecidableEq V]
  {q : ℕ} (g : Sectors W 𝒥)

/-- The place of the sites of `K_A`, when the registers of the replacements are stored in `V`. -/
def siteEmb (ψ : g.replRegs ↪ V) : g.A ↪ V where
  toFun x := ψ ⟨(x, false), g.orig_A_subset (mem_map_of_mem (side false) x.2)⟩
  inj' x y h := by
    have h1 := congrArg Subtype.val (ψ.injective h)
    exact Subtype.ext (congrArg Prod.fst h1)

/-- The place of the registers of the field on the sector `i`. -/
def fieldEmb (ψ : g.replRegs ↪ V) (i : 𝒥) : g.fieldRegs i ↪ V :=
  (Subtype.impEmbedding (· ∈ g.fieldRegs i) (· ∈ g.replRegs) fun _ hp => g.fieldRegs_subset i hp).trans ψ

/-- **The replacements of Eq. (320) with all registers stored in `V`.** -/
theorem push_replaced (ψ : g.replRegs ↪ V) (K : Op g.A q) (P : ∀ i, Op (g.fieldRegs i) q) :
    push ψ (g.replaced (S := fun _ : W => Fin q) K P) =
      push (g.siteEmb ψ) K - ∑ i, push (g.fieldEmb ψ i) (P i) := by
  have h1 : push ψ (placeSub (R := Doubled fun _ : W => Fin q) g.orig_A_subset
      (onOrig (S := fun _ : W => Fin q) K)) = push (g.siteEmb ψ) K := by
    refine (push_placeSub ψ g.orig_A_subset (onOrig (S := fun _ : W => Fin q) K)).trans ?_
    exact push_lift (side false) rfl _ (g.siteEmb ψ) (fun x => rfl) K
  have h2 : ∀ i, push ψ (placeSub (R := Doubled fun _ : W => Fin q) (g.fieldRegs_subset i) (P i)) =
      push (g.fieldEmb ψ i) (P i) := fun i => push_placeSub ψ (g.fieldRegs_subset i) (P i)
  rw [Sectors.replaced, map_sub, map_sum, h1, sum_congr rfl fun i _ => h2 i]

theorem isHermitian_replaced {K : Op g.A q} (hK : K.IsHermitian) {P : ∀ i, Op (g.fieldRegs i) q}
    (hP : ∀ i, (P i).IsHermitian) : (g.replaced (S := fun _ : W => Fin q) K P).IsHermitian :=
  (FieldsToPressure.placeSub_isHermitian (R := Doubled fun _ : W => Fin q) g.orig_A_subset
    (hK.submatrix _)).sub (EvoAux.isHermitian_sum fun i _ =>
      FieldsToPressure.placeSub_isHermitian (R := Doubled fun _ : W => Fin q) (g.fieldRegs_subset i) (hP i))

/-- **The comparison of Eq. (320) does not depend on the place of the registers.** -/
theorem pressure_replaced_le_iff [NeZero q] (ψ : g.replRegs ↪ V) {Kp Km : Op g.A q} (hp : Kp.IsHermitian)
    (hm : Km.IsHermitian) {P : ∀ i, Op (g.fieldRegs i) q} (hP : ∀ i, (P i).IsHermitian) {η₀ : ℝ} :
    Reg.pressure (g.replaced (S := fun _ : W => Fin q) Km P) - η₀ ≤
        Reg.pressure (g.replaced (S := fun _ : W => Fin q) Kp P) ↔
      Reg.pressure (push (g.siteEmb ψ) Km - ∑ i, push (g.fieldEmb ψ i) (P i)) - η₀ ≤
        Reg.pressure (push (g.siteEmb ψ) Kp - ∑ i, push (g.fieldEmb ψ i) (P i)) := by
  rw [← push_replaced, ← push_replaced]
  exact (pressure_push_le_iff ψ (g.isHermitian_replaced hm hP) (g.isHermitian_replaced hp hP)).symm

/-- The registers of the replacements, with the copy of the site `x` at the site `store x`. -/
def storeEmb (store : W → W) (hinj : Set.InjOn store {x | -6 ≤ g.lev x ∧ g.lev x ≤ 6})
    (hfar : ∀ x, -6 ≤ g.lev x → g.lev x ≤ 6 → 10 < g.lev (store x)) : g.replRegs ↪ W where
  toFun p := if p.1.2 then store p.1.1 else p.1.1
  inj' := by
    rintro ⟨⟨x, b⟩, hx⟩ ⟨⟨y, c⟩, hy⟩ h
    simp only [replRegs, mem_union, mem_orig, mem_copy, mem_filter, mem_univ, true_and] at hx hy
    cases b <;> cases c
    · simpa using h
    · simp at hx hy h
      have h1 := hfar y hy.1 hy.2
      rw [← h] at h1
      linarith
    · simp at hx hy h
      have h1 := hfar x hx.1 hx.2
      rw [h] at h1
      linarith
    · simp at hx hy h
      simpa using hinj hx hy h

/-- **Storing the copies.** The copy of a site `x` with `|v / H| ≤ 6` is stored at the site `store x`. This
site is deep inside, where neither `K_A` nor the separate fields act. If the comparison of two pressures holds
for all fields on the sites of the sectors and on the stored copies, then it holds for the replacements of
Eq. (320). -/
theorem fields_of_stored [NeZero q] {store : W → W}
    (hinj : Set.InjOn store {x | -6 ≤ g.lev x ∧ g.lev x ≤ 6})
    (hfar : ∀ x, -6 ≤ g.lev x → g.lev x ≤ 6 → 10 < g.lev (store x)) {Kp Km : Op g.A q}
    (hp : Kp.IsHermitian) (hm : Km.IsHermitian) {η₀ H₀ : ℝ}
    (h : ∀ F : 𝒥 → Op W q, (∀ i, (F i).IsHermitian ∧ ‖F i‖ ≤ H₀ ∧
        SupportedOn (g.block i (-10) 10 ∪ (g.block i (-6) 6).image store) (F i)) →
      Reg.pressure (place (R := fun _ : W => Fin q) g.A Km - ∑ i, F i) - η₀ ≤
        Reg.pressure (place (R := fun _ : W => Fin q) g.A Kp - ∑ i, F i))
    (P : ∀ i, Matrix (Reg.Part (Doubled fun _ : W => Fin q) (g.fieldRegs i))
      (Reg.Part (Doubled fun _ : W => Fin q) (g.fieldRegs i)) ℂ)
    (hP : ∀ i, (P i).IsHermitian ∧ ‖P i‖ ≤ H₀) :
    Reg.pressure (g.replaced (S := fun _ : W => Fin q) Km P) - η₀ ≤
      Reg.pressure (g.replaced (S := fun _ : W => Fin q) Kp P) := by
  set ψ := g.storeEmb store hinj hfar with hψ
  refine (g.pressure_replaced_le_iff ψ hp hm fun i => (hP i).1).mpr ?_
  have h1 : g.siteEmb ψ = Function.Embedding.subtype (· ∈ g.A) := by
    ext x
    rfl
  rw [h1, ← place_eq_push, ← place_eq_push]
  refine h (fun i => push (g.fieldEmb ψ i) (P i)) fun i => ⟨push_isHermitian _ (hP i).1,
    (norm_push _ _).le.trans (hP i).2, ?_⟩
  refine (supportedOn_push (g.fieldEmb ψ i) (SupportedOn.univ (P i))).mono fun x hx => ?_
  obtain ⟨⟨⟨y, b⟩, hy⟩, -, rfl⟩ := mem_map.mp hx
  rcases mem_union.mp hy with h2 | h2
  · obtain ⟨h3, h4⟩ := mem_orig.mp h2
    simp only at h3 h4
    subst h4
    exact mem_union_left _ h3
  · obtain ⟨h3, h4⟩ := mem_copy.mp h2
    simp only at h3 h4
    subst h4
    exact mem_union_right _ (mem_image_of_mem store h3)

end Storage

end Sectors

end GibbsDepth
