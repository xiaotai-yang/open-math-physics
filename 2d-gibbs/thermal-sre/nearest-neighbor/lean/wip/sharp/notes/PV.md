# PV: one visit on a patch (`patchVisit : GramBlocksStatement q → GradedTransportStatement q → PatchVisitStatement q`). Notes, 23 Dec

STATUS 23 Dec, end: PROVED. `PatchVisit.patchVisit (q) (hq : 2 ≤ q) (hG : GramBlocksStatement q) (hT : GradedTransportStatement q) : PatchVisitStatement q`,
0 sorry, axioms propext, Classical.choice, Quot.sound. `patchVisit_of_transport` needs only hT (GMB's `gramBlocks` is used). OPEN: GradedTransportStatement (GRD).
Main steps in Lean: `isBigO_visit` (PatchVisitDelta), `columnBlocks` (COD), `exists_delta_block`, `exists_visit_factor`, `exists_exact_average` (PAR).
Constants: K₁ = 2, order b = min(a, 1, √κ₀/(3C)), c' = μ b / 8.

Files: PatchVisitDefs.lean (definitions + COD's statement, compiles), PatchVisitBlocks.lean (COD), PatchVisitAverage.lean (PAR),
PatchVisitData.lean (PAR),
PatchVisitGram.lean, PatchVisitOrder.lean, PatchVisitDelta.lean, PatchVisitFactor.lean, PatchVisit.lean (PV).

## 1. Operators (spins R ⊕ V, R = S ⊕ Y' register of the new message, Sin = I.map inr, Sout = univ.map inl)
 old vectors v_t(l, y) = labelVecs c₁ … (gradedFrame U w η R₀ 0 t)         : Word (S ⊕ R) → Word I → ℂ
 new vectors u_t(y)    = labelVecs c₂ … (gradedFrame U w η R₀' R₁' t)      : Word R → Word I → ℂ
 collected     φ_t(y)  = charCol I v_t (rootAmp t) k = q^(-|S|/2) ∑_l χ_k(l) √C_t(z'(y), z(l)) v_t(l, y)
 L_t = G₋(t) colOpV u_t,  M_t = G(t) colOpV φ_t    (stepOp);  both map ran Pin to ran Pout.
 J : |y⟩|env⟩ ↦ |y⟩|0⟩_I|env⟩ isometry (Word R × Out I → Word (R ⊕ V)):  colOpV v = addWord inr 0 * cols I v * J†.
 Gram matrices: (stepOp v'_(t̄))† stepOp v_t = J (cols v'_(t̄))† F_t (cols v_t) J†,  F_t = gramT.
 GMB on V' = R ⊕ V: L₀ = L_0, EL = L_1 - L_0, M₀ = M_0, EM = M_1 - M_0. Then B, W act on V (compress R).

## 2. Order of vanishing: Δ_t = (L_t̄)† L_t - (M_t̄)† M_t = O(t^n₀), n₀ = ⌊a' X⌋
 (i)  new code: (cols u_t̄)† F₋ cols u_t = gramDens ξⁿ_t F₋ + O(t^n₀)                     COD isBigO_gram_graded, hgood from the sparsity of U
 (ii) old code: the same with F; amplitudes are bounded near 0 and conj A_t̄ = A_t, A_t² = C_t (real coefficients, `cs_conj`, `cs_sq`)
      so the Gram matrix of φ is diagonal in y with N⁻¹ ∑_l C_t(z', z(l)) Tr(ξᵒ_t(z(l)) W_t), W_t = sand F_t
 (iii) mean over the old seed: the coefficient of t^n of C_t(z', w) Tr(ξᵒ_t(w) W_t) is a sum of juntas on ≤ n + X^(3/4) labels
      (ξᵒ = P + t² R: a factor t² per label), so for n < n₀ the mean is the mean under plaw (SmallUniform (K₁ X), K₁ X ≥ n₀ + X^(3/4))
 (iv) ∑_w plaw C_t ξᵒ_t(w) = Ω_t(z') exactly (GRD c); Tr_I(Ω_t F_t) = Tr_I(ξⁿ_t(z') F₋,t) + O(t^n₀) (GRD a)
 COUNT for hgood: word of degree n < n₀ meets ≤ ∑ (r_e/y₀ + 3)² sites of U, r_e ≤ C max(X^(1/8), len e) (cone_subset for one gate);
      ≤ (2C² n₀² + 2C² n₀ X^(1/4))/y₀² + 18 n₀ ≤ κ₀ (X/y₀)² for a' ≤ √κ₀/(3C), y₀⁴ ≤ X, X large; deviating sites ≤ n₀ ≤ K₁ X ≤ k₁.

## 3. From the order to blocks
 Δ_t holomorphic on |t| ≤ T = X^μ (COD), ‖Δ_t‖ ≤ 8 + small; coefficients ≤ a T^(-n) (`exists_coeffs`), zero below n₀ (`coeff_eq_zero_of_isBigO`).
 `HasBlock.of_order` at τ = T/2 with M = N + X² roots of unity: block of Δ_1 at scale ζ = 2 a τ^(-n₀) ~ e^(-μ a' X log X / 2).
 GMB: C ε ≤ 1 with ε = X^(-μ), C ζ ≤ 1 for X large. Final scale e^(-c' X log X), c' < μ a'/2.
 Work: |R| ≤ #U ≤ C X⁴ from `Code.far` at T = ∅. log M ≤ log N + O(log X).

## 4. Corrections found in the statements (all accepted and in the files, 13:00)
 GMB: EL, EM only have approximate blocks (√C_1 is an infinite series).      GRD: C_0 = 1 (at t = 0 the old basis is degenerate).
 PatchVisit: ∃ x : I, x ∉ U (needed for the flag; if I = U all other hypotheses can hold); log(1/σ') ≤ X^(1/10), #I ≤ C X² (PAR); κ₀ (TV).

## 5. Where each hypothesis of PatchVisitStatement is used
 triangle, growth, WeakList, marks, #D, near ⊆ I, rim, |V|, gate blocks, X³ ≤ q^m ≤ X⁵, σ, σ'  → GRD;  gate blocks, |V|, q^m, δ → COD;
 sparsity of U, y₀, κ₀, k₁, good → (i), (ii);  SmallUniform → (iii);  #I, log(1/σ') → PAR (product_laws);
 ‖c₀ - noisyLetter‖, σ ≤ δ/(64 q²), δ ≤ X^(-20) → GradedData for old and new vectors on |t| ≤ X^lam, lam ≤ 1.
