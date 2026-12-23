import GibbsDepth.GibbsEntropy
import GibbsDepth.PressureMove
import GibbsDepth.Restoration
import GibbsDepth.Transport
import GibbsDepth.MarginalFix
import JointAreaLaws.SimulationError

/-!
# Entropy of a region with some ordinary spins (Lemma 15)

* `gibbs_norm_le_on`: Lemma 5 when the bound on the strength holds only at the sites in a set `Y`. The terms at
  the other sites are arbitrary. The largest eigenvalue of the Gibbs state is at most
  `exp (-3 |Y| e^{-8 (1 + b)})`.
* `EntropyBound.norm_amplitude_le`: the density `M M†` of a regular amplitude `M = U e^{-K/2} E`, with a unitary
  `U` and a relative error `E` close to one, is comparable with the Gibbs weight.
* `exists_density_on`: Lemma 15 for the normalized density of `M M†` on the spins of a region `N`, as it is used
  when a fresh inside is inserted, Eq. (239).
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace GibbsDepth

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}

section Partial
open GibbsEntropy

/-- Lemma 5 for the spins in `Y`, before the choice of the probability `p` of a change. -/
theorem gibbs_norm_le_of_prob_on (hq : 2 ≤ q) {I : Type} [Fintype I] (k : I → Op V q)
    (S : I → Finset V) (hS : ∀ a, SupportedOn (S a) (k a)) (hk : ∀ a, (k a).IsHermitian) {b : ℝ}
    (Y : Finset V) (hb : ∀ x ∈ Y, ∑ a with x ∈ S a, ‖k a‖ ≤ b) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2) :
    ‖(trace (NormedSpace.exp (-(∑ a, k a))))⁻¹ • NormedSpace.exp (-(∑ a, k a))‖ ≤
      Real.exp (-(#Y * (p * (1 - p) * Real.log (1 / p) * (1 - 1 / q) - p * (2 * b)))) := by
  set K := ∑ a, k a
  have hK : K.IsHermitian := isSelfAdjoint_sum _ fun a _ => hk a
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min hK.eigenvalues
  -- visit the sites of `Y` one after the other, starting from a ground state
  have key : ∀ Z : Finset V, Z ⊆ Y → ∃ s : Stage V q Z,
      #Z * (p * (1 - p) * Real.log (1 / p) * (1 - 1 / q)) ≤ s.entropy ∧
      (s.state * K).trace.re ≤ hK.eigenvalues i₀ + #Z * (p * (2 * b)) := by
    intro Z
    induction Z using Finset.induction_on with
    | empty =>
      refine fun _ => ⟨.start (eigvec hK i₀) (vnorm_eigvec hK i₀), ?_, ?_⟩
      · simpa using Stage.entropy_nonneg _
      · rw [Stage.start_state, ket, vecMulVec_mul, trace_vecMulVec, dotProduct_comm,
          ← dotProduct_mulVec, card_empty, Nat.cast_zero, zero_mul, add_zero]
        exact (quad_eigvec hK i₀).le
    | insert x Z hx ih =>
      intro hZ
      obtain ⟨s, h1, h2⟩ := ih ((subset_insert x Z).trans hZ)
      obtain ⟨s', U, hU, hUx, h3, h4⟩ := s.exists_visit hx hq hp hp2
      have h5 : ‖Uᴴ * K * U - K‖ ≤ 2 * b :=
        (GibbsEntropy.norm_conj_sub_le k S hS hU hUx).trans (by linarith [hb x (hZ (mem_insert_self x Z))])
      have h6 := energy_visit s.state_posSemidef s.trace_eq hp.le h5
      refine ⟨s', ?_, ?_⟩
      · rw [card_insert_of_notMem hx]; push_cast; linarith
      · rw [h3]
        refine h6.trans ?_
        rw [card_insert_of_notMem hx]; push_cast; linarith
  obtain ⟨s, h1, h2⟩ := key Y (Subset.refl Y)
  refine (norm_gibbs_le_of_state hK hi₀ s.state_posSemidef s.trace_eq).trans
    (Real.exp_le_exp.mpr ?_)
  rw [Stage.entropy] at h1
  linarith

/-- **Lemma 5 for a part of the spins.** If the terms at every site of `Y` have total norm at most `b`, then
the largest eigenvalue of the Gibbs state is at most `exp (-3 |Y| exp (-8 (1 + b)))`. The terms at the other
sites are arbitrary. -/
theorem gibbs_norm_le_on (hq : 2 ≤ q) {I : Type} [Fintype I] (k : I → Op V q) (S : I → Finset V)
    (hS : ∀ a, SupportedOn (S a) (k a)) (hk : ∀ a, (k a).IsHermitian) {b : ℝ} (Y : Finset V)
    (hb : ∀ x ∈ Y, ∑ a with x ∈ S a, ‖k a‖ ≤ b) (hb0 : 0 ≤ b) :
    ‖(trace (NormedSpace.exp (-(∑ a, k a))))⁻¹ • NormedSpace.exp (-(∑ a, k a))‖ ≤
      Real.exp (-(3 * #Y * Real.exp (-8 * (1 + b)))) := by
  set p := Real.exp (-8 * (1 + b)) with hpdef
  have hp : 0 < p := Real.exp_pos _
  have hp9 : p ≤ 1 / 9 := by
    have h1 := Real.add_one_le_exp (8 * (1 + b))
    have h2 : p = (Real.exp (8 * (1 + b)))⁻¹ := by rw [hpdef, ← Real.exp_neg]; ring_nf
    rw [h2, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hlog : Real.log (1 / p) = 8 * (1 + b) := by
    rw [one_div, Real.log_inv, hpdef, Real.log_exp]; ring
  have hq2 : (1 : ℝ) / 2 ≤ 1 - 1 / q := by
    have : (1 : ℝ) / q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq)
    linarith
  have h1 : 3 * p ≤ p * (1 - p) * Real.log (1 / p) * (1 - 1 / q) - p * (2 * b) := by
    have h2 : 4 / 9 ≤ (1 - p) * (1 - 1 / q) := by
      have := mul_le_mul (by linarith : (8 : ℝ) / 9 ≤ 1 - p) hq2 (by norm_num) (by linarith)
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ 8 * (1 + b))
    rw [hlog]
    calc 3 * p ≤ ((1 - p) * (1 - 1 / q) * (8 * (1 + b)) - 2 * b) * p :=
          mul_le_mul_of_nonneg_right (by linarith) hp.le
      _ = _ := by ring
  refine (gibbs_norm_le_of_prob_on hq k S hS hk Y hb hp (by linarith)).trans (Real.exp_le_exp.mpr ?_)
  linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) #Y)]

end Partial

namespace EntropyBound

section Amplitude
variable {n : Type} [Fintype n] [DecidableEq n]

/-- A right factor increases the Hilbert-Schmidt norm at most by its operator norm. -/
theorem trace_mul_adj_le (A X : Matrix n n ℂ) :
    ((A * X) * (A * X)ᴴ).trace.re ≤ ‖X‖ ^ 2 * (A * Aᴴ).trace.re := by
  have h1 : X * Xᴴ ≤ ((‖X‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    have h2 : ‖X * Xᴴ‖ = ‖X‖ ^ 2 := by rw [← star_eq_conjTranspose, CStarRing.norm_self_mul_star, sq]
    letI : CStarAlgebra (Matrix n n ℂ) := {}
    have h3 := IsSelfAdjoint.le_algebraMap_norm_self (a := X * Xᴴ)
      (ha := isHermitian_mul_conjTranspose_self X)
    rw [Algebra.algebraMap_eq_smul_one, h2] at h3
    rwa [Complex.coe_smul]
  have h4 := (Matrix.le_iff.mp h1).mul_mul_conjTranspose_same A
  have h5 := h4.trace_nonneg
  have e : (A * (((‖X‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - X * Xᴴ) * Aᴴ).trace =
      ((‖X‖ ^ 2 : ℝ) : ℂ) * (A * Aᴴ).trace - ((A * X) * (A * X)ᴴ).trace := by
    rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
      Matrix.mul_one, smul_eq_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e] at h5
  have h6 := (Complex.le_def.mp h5).1
  rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.zero_re] at h6
  linarith

/-- The density of a regular amplitude is comparable with the Gibbs weight. -/
theorem norm_amplitude_le {K U E M : Matrix n n ℂ} (hK : K.IsHermitian) (hU : U ∈ unitary (Matrix n n ℂ))
    (hM : M = U * gibbsRoot K * E) (hE : ‖E - 1‖ ≤ 1 / 4) :
    ‖M * Mᴴ‖ ≤ 25 / 16 * ‖NormedSpace.exp (-K)‖ ∧
      9 / 16 * (NormedSpace.exp (-K)).trace.re ≤ (M * Mᴴ).trace.re := by
  have hS : (gibbsRoot K)ᴴ = gibbsRoot K := Restoration.gibbsRoot_isHermitian hK
  have hSS : gibbsRoot K * (gibbsRoot K)ᴴ = NormedSpace.exp (-K) := by
    rw [hS, Restoration.gibbsRoot_mul_self]
  have hE' : ‖E‖ ≤ 5 / 4 := by
    have h1 : E = 1 + (E - 1) := by abel
    rw [h1]
    exact (norm_add_le _ _).trans (by linarith [norm_unitary_le (one_mem (unitary (Matrix n n ℂ)))])
  constructor
  · have h1 : ‖M‖ ≤ ‖gibbsRoot K‖ * (5 / 4) := by
      rw [hM]
      calc _ ≤ ‖U‖ * ‖gibbsRoot K‖ * ‖E‖ := (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * ‖gibbsRoot K‖ * (5 / 4) := by
            gcongr
            exact norm_unitary_le hU
        _ = _ := by ring
    have h2 : ‖M * Mᴴ‖ = ‖M‖ ^ 2 := by rw [← star_eq_conjTranspose, CStarRing.norm_self_mul_star, sq]
    have h3 : ‖NormedSpace.exp (-K)‖ = ‖gibbsRoot K‖ ^ 2 := by
      rw [← hSS, ← star_eq_conjTranspose, CStarRing.norm_self_mul_star, sq]
    rw [h2, h3]
    calc ‖M‖ ^ 2 ≤ (‖gibbsRoot K‖ * (5 / 4)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := by ring
  · set S := gibbsRoot K
    have e1 : (M * Mᴴ).trace = ((S * E) * (S * E)ᴴ).trace := by
      have h1 : M * Mᴴ = U * ((S * E) * (S * E)ᴴ) * Uᴴ := by
        rw [hM]; simp only [conjTranspose_mul, Matrix.mul_assoc]
      have h2 : Uᴴ * U = 1 := by
        rw [← star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem hU
      rw [h1, trace_mul_cycle, h2, Matrix.one_mul]
    have hs := MarginalFix.matHsNorm_eq (S * E)
    have h0 := MarginalFix.matHsNorm_eq S
    have h1 : matHsNorm (S * (1 - E)) ≤ 1 / 4 * matHsNorm S := by
      rw [MarginalFix.matHsNorm_eq, MarginalFix.matHsNorm_eq S]
      have h2 := trace_mul_adj_le S (1 - E)
      have h3 : ‖1 - E‖ ≤ 1 / 4 := by rwa [norm_sub_rev]
      have h4 : 0 ≤ (S * Sᴴ).trace.re :=
        (Complex.le_def.mp (posSemidef_self_mul_conjTranspose S).trace_nonneg).1
      rw [show (1 / 4 : ℝ) = √((1 / 4) ^ 2) from (Real.sqrt_sq (by norm_num)).symm,
        ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt (h2.trans ?_)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h3 2) h4
    have h2 : matHsNorm S ≤ matHsNorm (S * E) + matHsNorm (S * (1 - E)) := by
      have h3 : S = S * E + S * (1 - E) := by rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
      calc matHsNorm S = matHsNorm (S * E + S * (1 - E)) := by rw [← h3]
        _ ≤ _ := JointAreaLaws.hs_triangle _ _
    have h3 : 3 / 4 * matHsNorm S ≤ matHsNorm (S * E) := by linarith
    have p1 : 0 ≤ ((S * E) * (S * E)ᴴ).trace.re :=
      (Complex.le_def.mp (posSemidef_self_mul_conjTranspose (S * E)).trace_nonneg).1
    have p2 : 0 ≤ (S * Sᴴ).trace.re :=
      (Complex.le_def.mp (posSemidef_self_mul_conjTranspose S).trace_nonneg).1
    have h4 := pow_le_pow_left₀ (mul_nonneg (by norm_num) (by rw [h0]; exact Real.sqrt_nonneg _)) h3 2
    rw [hs, h0, mul_pow, Real.sq_sqrt p1, Real.sq_sqrt p2, hSS] at h4
    rw [e1]
    linarith

end Amplitude

section Region
variable {N R : Finset V}

/-- The restriction of an operator to the sites of `N` lives on the sites of its support in `N`. -/
theorem supportedOn_restrict {A : Op V q} (hA : SupportedOn R A) :
    SupportedOn (R.subtype (· ∈ N)) (restrict N A) where
  zero a b h := by
    rw [restrict_apply, sum_eq_zero fun c _ => ?_, mul_zero]
    refine hA.zero _ _ fun h' => h fun x hx => ?_
    have h1 := h' x (by simpa using hx)
    rwa [split_apply_mem x.2, split_apply_mem x.2] at h1
  same a b a' b' h h' ha hb := by
    have off : ∀ {a b : N → Fin q} (c : (Nᶜ : Finset V) → Fin q), AgreeOff (R.subtype (· ∈ N)) a b →
        AgreeOff R (split N (a, c)) (split N (b, c)) := fun c h x hx => by
      by_cases hxN : x ∈ N
      · rw [split_apply_mem hxN, split_apply_mem hxN]
        exact h ⟨x, hxN⟩ (by simpa using hx)
      · rw [split_apply_notMem hxN, split_apply_notMem hxN]
    have on : ∀ {a b : N → Fin q} (c : (Nᶜ : Finset V) → Fin q), AgreeOn (R.subtype (· ∈ N)) a b →
        AgreeOn R (split N (a, c)) (split N (b, c)) := fun c h x hx => by
      by_cases hxN : x ∈ N
      · rw [split_apply_mem hxN, split_apply_mem hxN]
        exact h ⟨x, hxN⟩ (by simpa using hx)
      · rw [split_apply_notMem hxN, split_apply_notMem hxN]
    rw [restrict_apply, restrict_apply]
    congr 1
    exact sum_congr rfl fun c _ => hA.same _ _ _ _ (off c h) (off c h') (on c ha) (on c hb)

/-- The partial trace over the support is the trace over these spins. -/
theorem ptrace_of_supported [NeZero q] {A : Op V q} (hA : SupportedOn N A) :
    Transport.ptrace N A = (restrict N A).trace • (1 : Op V q) := by
  have h1 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h2 : SupportedOn ∅ (expect N A) := by
    have h3 : expect N A = expect N (expect Nᶜ A) := by rw [expect_compl_eq_self hA]
    have h4 := supportedOn_expect (N ∪ Nᶜ) A
    rw [union_compl, compl_univ] at h4
    rwa [h3, expect_expect, union_compl]
  have h5 : (q : ℂ) ^ Fintype.card V = (q : ℂ) ^ #N * (q : ℂ) ^ #Nᶜ := by
    rw [← pow_add, card_add_card_compl]
  rw [Transport.ptrace_apply, h2.eq_smul_one, trace_expect, smul_smul, trace_restrict, h5]
  congr 1
  field_simp

end Region

end EntropyBound

open EntropyBound in
/-- **Lemma 15.** Let `M = U e^{-K/2} E` be an amplitude on the spins of a region `N`, with a unitary `U` and
a relative error `‖E - 1‖ ≤ 1/4`. If the terms of `K` at every site of `Y ⊆ N` have total norm at most `b`,
then the normalized density of `M M†` on `N` has norm at most `3 exp (-3 |Y| exp (-8 (1 + b)))`. The terms at
the other sites of `N` are arbitrary. This gives Eq. (239). -/
theorem exists_density_on (hq : 2 ≤ q) {I : Type} [Fintype I] (k : I → Op V q) (S : I → Finset V)
    (hS : ∀ a, SupportedOn (S a) (k a)) (hk : ∀ a, (k a).IsHermitian) {N Y : Finset V}
    (hN : ∀ a, S a ⊆ N) (hY : Y ⊆ N) {b : ℝ} (hb : ∀ x ∈ Y, ∑ a with x ∈ S a, ‖k a‖ ≤ b) (hb0 : 0 ≤ b)
    {M U E : Op V q} (hU : U ∈ unitary (Op V q)) (hM : M = U * gibbsRoot (∑ a, k a) * E)
    (hE : ‖E - 1‖ ≤ 1 / 4) (hMN : SupportedOn N M) :
    ∃ (t : ℝ) (m : Op V q), 0 < t ∧ M * Mᴴ = (t : ℂ) • m ∧ m.PosSemidef ∧ SupportedOn N m ∧
      Transport.ptrace N m = 1 ∧ ‖m‖ ≤ 3 * Real.exp (-(3 * #Y * Real.exp (-8 * (1 + b)))) := by
  haveI : NeZero q := ⟨by omega⟩
  set K := ∑ a, k a with hKdef
  have hK : K.IsHermitian := isSelfAdjoint_sum _ fun a _ => hk a
  have hKN : SupportedOn N K := SupportedOn.sum fun a _ => (hS a).mono (hN a)
  obtain ⟨h1, h2⟩ := norm_amplitude_le hK hU hM hE
  -- the Gibbs weight on the spins of `N`
  set K' := restrict N K with hK'
  have eK : embed N K' = K := embed_restrict hKN
  have eX : NormedSpace.exp (-K) = embed N (NormedSpace.exp (-K')) := by
    rw [embed_exp, map_neg, eK]
  have hKs : K' = ∑ a, restrict N (k a) := by rw [hK', hKdef, map_sum]
  have g1 := gibbs_norm_le_on hq (V := N) (fun a => restrict N (k a)) (fun a => (S a).subtype (· ∈ N))
    (fun a => supportedOn_restrict (hS a)) (fun a => by
      rw [IsHermitian, ← restrict_conjTranspose, (hk a).eq]) (Y.subtype (· ∈ N)) (b := b) (fun x hx => by
      refine le_trans ?_ (hb x (by simpa using hx))
      refine (sum_le_sum fun a _ => norm_restrict_le N (k a)).trans_eq (sum_congr ?_ fun _ _ => rfl)
      ext a; simp) hb0
  have hYc : #(Y.subtype (· ∈ N)) = #Y := by
    rw [card_subtype, filter_true_of_mem fun x hx => hY hx]
  rw [← hKs, hYc] at g1
  have hK'h : K'.IsHermitian := by rw [hK', IsHermitian, ← restrict_conjTranspose, hK.eq]
  have pos := posSemidef_exp (A := -K') hK'h.neg
  set Z := (NormedSpace.exp (-K')).trace.re with hZ
  haveI : Nonempty (N → Fin q) := ⟨fun _ => 0⟩
  have hZc : (NormedSpace.exp (-K')).trace = (Z : ℂ) :=
    Complex.ext rfl (by simpa using (Complex.lt_def.mp pos.trace_pos).2.symm)
  have hZ0 : 0 < Z := by simpa using (Complex.lt_def.mp pos.trace_pos).1
  have g2 : ‖NormedSpace.exp (-K)‖ ≤ Z * Real.exp (-(3 * #Y * Real.exp (-8 * (1 + b)))) := by
    rw [eX, norm_embed]
    rw [norm_smul, norm_inv, hZc, Complex.norm_real, Real.norm_of_nonneg hZ0.le,
      inv_mul_le_iff₀ hZ0] at g1
    exact g1
  -- the trace of the density
  have hρ : SupportedOn N (M * Mᴴ) := hMN.mul hMN.conjTranspose
  have hρp := posSemidef_self_mul_conjTranspose M
  set t := (restrict N (M * Mᴴ)).trace.re with ht
  have htc : (restrict N (M * Mᴴ)).trace = (t : ℂ) :=
    Complex.ext rfl (by simpa using (Complex.le_def.mp (restrict_posSemidef N hρp).trace_nonneg).2.symm)
  have hc : (0 : ℝ) < (q : ℝ) ^ #Nᶜ := by
    have : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    positivity
  have g3 : 9 / 16 * Z ≤ t := by
    have e1 : (M * Mᴴ).trace.re = (q : ℝ) ^ #Nᶜ * t := by
      have h3 : (M * Mᴴ).trace = (q : ℂ) ^ #Nᶜ * (restrict N (M * Mᴴ)).trace := by
        conv_lhs => rw [← embed_restrict hρ]
        rw [trace_embed]
      rw [h3, htc, ← Nat.cast_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
      push_cast; rfl
    have e2 : (NormedSpace.exp (-K)).trace.re = (q : ℝ) ^ #Nᶜ * Z := by
      rw [eX, trace_embed, hZc, ← Nat.cast_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      push_cast; rfl
    rw [e1, e2] at h2
    have h4 : (q : ℝ) ^ #Nᶜ * (9 / 16 * Z) ≤ (q : ℝ) ^ #Nᶜ * t := by linarith
    exact le_of_mul_le_mul_left h4 hc
  have ht0 : 0 < t := by linarith
  have ht0' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hti : (0 : ℂ) ≤ ((t⁻¹ : ℝ) : ℂ) := by exact_mod_cast (inv_pos.mpr ht0).le
  refine ⟨t, ((t⁻¹ : ℝ) : ℂ) • (M * Mᴴ), ht0, ?_, hρp.smul hti, hρ.smul _, ?_, ?_⟩
  · rw [smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ ht0', one_smul]
  · rw [map_smul, ptrace_of_supported hρ, htc, smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ ht0',
      one_smul]
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr ht0).le, inv_mul_le_iff₀ ht0]
    set x := Real.exp (-(3 * #Y * Real.exp (-8 * (1 + b))))
    have hx : 0 ≤ x := (Real.exp_pos _).le
    calc ‖M * Mᴴ‖ ≤ 25 / 16 * (Z * x) := h1.trans (mul_le_mul_of_nonneg_left g2 (by norm_num))
      _ ≤ t * (3 * x) := by nlinarith [mul_le_mul_of_nonneg_right g3 hx]

end GibbsDepth
