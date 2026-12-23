# SER: serial global update for small tori (T3a)

Files: GibbsDepth/SerialUpdate.lean (statement for TOP, general executor, PathSum), GibbsDepth/SerialUpdateAux.lean (tools).
TARGET (agreed with TOP, 12:40): `SerialPreparationStatement q` (in SerialUpdate.lean) and
`serial_preparation (q) [NeZero q] (hq : 2 ≤ q) : SerialPreparationStatement q`:
∃ α κ C n₀ (q only): X.Small T S univ loc, 0 ≤ ζ, ζ q^b ≤ 1/8, (m+1)(b+1)(2S+1)² ≤ α L², 3/4 ≤ ‖v‖, ‖M|0⟩ - v‖ ≤ δ  ⟹
∃ V θ, HasDepth (C (q^b)^n₀ (L+m+b+T+S+1)^n₀) V, |θ| = 1, ‖V|0⟩ - θ v/‖v‖‖ ≤ C e^(-κL²) + C δ.

## Paper proof
ABSTRACT SPACE Y = Λ ⊕ R (Λ = torus, R = registers: key K and its preparation spins, work Fin w, tree flags Fin k).
GENERAL PROGRAM (`SerialStep`): a list of steps; step j = (predicate P_j on the key, reading few digits; a small system X_j
with e_j : X_j ↪ Λ; a fixed operator A_j with HasBlock d w 1 A_j). Semantics:
   op = Σ_κ p(κ) ∏_j (P_j κ ? extendOp e_j A_j : 1)        (head of the list = leftmost factor)
Abstract circuit G = Pkey† · Tree · Pkey. Step j = controlled(P_j)(block circuit of A_j on e_j(X_j) ⊕ work): the key is only READ.
Work reuse: binary tree, Tree(k+1, l) = Tree(k, l₁) · Test_k · Tree(k, l₂), Test_k = test of (work ∪ flags<k) into flag k
(exists_proj_circuit). ⟨0|Tree|0⟩ = ∏ ⟨0_work|step_j|0_work⟩ (induction, P Q T Q P = ... as in mul_reuse).
INVARIANT Good: every word in the support has Λ-letters ≠ 0 only on touch(κ) = ∪_{j : P_j κ} e_j(X_j), κ = its key.
Steps and tests preserve Good (key read-only, controlled ⇒ garbage stays in active regions). #touch ≤ m(2S+1)² ⇒ low weight.
TRANSFER (geometry): boxes B1, B2 of side N ≈ L/4 at distance > 2S; registers f_i : R ↪ Y_i ⊆ B_i; C_i = Lemma 40 for B_i.
   Enc Ψ = σ₂ · Ĉ2 · Ψ  (σ₂ = involution exchanging inr r ↔ inl (f₂ r), Ĉ = extendOp inl C).
   Mode A (step region avoids B2): physical W = σ₂ G σ₂ (a free circuit on Λ, depth d(8L+2)); ext(W) Enc Ψ = Enc(GΨ) exactly.
   Mode B (avoids B1): W = P_BA · (σ₁ G σ₁) · P_AB, P_AB = C2† · swap(Y1↔Y2) · C1; ext(P_AB) Enc Ψ = Enc' Ψ if Ψ low weight.
   End: letterProj Y2 0 (W (C2 |0⟩)) = C2 ⟨0_R|G|0_R⟩ |0⟩, Y2 = κ_bs N² sites ⊇ registers (all cleared by C2).
KEY (deviation from slotLaw): number n of used records in base-q digits with the geometric law (KeyLaw.geometric) ⊗ uniform
records; steps: (i,r) "i < n ∧ rec_i = r" ↦ X.op r (processor of loc r, HasBlock.matrixElement at r); "n > m" ↦ 0;
coefficient factors ini/nxt/fin as diagonal scalar steps (one step per value of the digits read).
   Σ_κ p(κ) op(κ) = c · run,  c = (1-λ)/(1-λ^(q^l)),  α = 1/c ∈ [1, 8/7] for λ = ζ q^b ≤ 1/8 (slotLaw would give (1+λ)^m).
Then exists_update_approx with U = 1, s = ‖v‖/α ≥ 21/32.
