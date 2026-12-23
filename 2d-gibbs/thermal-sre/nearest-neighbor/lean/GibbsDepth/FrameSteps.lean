import GibbsDepth.ResidualGenerator

/-!
# Steps of the frame

Consequences of the factorization `exp (i u K) = S(u) W(u)` of `ResidualGenerator.lean` for the evolution of
operators, in the form that is used for the expansion of the legs.

* `Terms.evo_neg_eq`: `evo K (-u) Y = W(u)† (S(u)† Y S(u)) W(u)`.
* `Terms.supportedOn_conj`, `Terms.conj_congr`: support and locality of `S(s)† X S(s)`.
* `reach_union`, `reach_reach`, `torusLabels.iterate_reach_subset`: cones of unions and of several steps.
* `Terms.hasSum_eventOp`: the generator of `W(s)` for `K = ∑_i h_i + w P` as one sum over the events
  `(ι × ℕ) ⊕ ℕ`. An event is a coefficient of the residual generator or an insertion of `w P`. The generator
  is `eventGen`, and `Terms.hasDerivAt_drift_eventGen` is the differential equation.
-/

noncomputable section
open Matrix Finset GibbsDepth.ProductFormula
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
namespace TermLabels

/-! ### Cones -/

section Cones
variable {V ι : Type*} [DecidableEq V] [Fintype ι] {Λ : ℕ} {G : TermLabels V ι Λ}

theorem grow_union (γ : Fin Λ) (A B : Finset V) : G.grow γ (A ∪ B) = G.grow γ A ∪ G.grow γ B := by
  ext x
  simp only [mem_grow, mem_union, disjoint_union_right, not_and_or]
  constructor
  · rintro ((h | h) | ⟨i, h1, h2 | h2, h3⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr ⟨i, h1, h2, h3⟩)
    · exact Or.inr (Or.inr ⟨i, h1, h2, h3⟩)
  · rintro ((h | ⟨i, h1, h2, h3⟩) | (h | ⟨i, h1, h2, h3⟩))
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨i, h1, Or.inl h2, h3⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨i, h1, Or.inr h2, h3⟩

theorem reach_union (l : Stages Λ) (A B : Finset V) : G.reach l (A ∪ B) = G.reach l A ∪ G.reach l B := by
  induction l generalizing A B with
  | nil => rfl
  | cons f l ih => rw [reach_cons, grow_union, ih, reach_cons, reach_cons]

/-- A cone of a cone is the cone of the composed stages. -/
theorem reach_reach (l₁ l₂ : Stages Λ) (Z : Finset V) : G.reach l₂ (G.reach l₁ Z) = G.reach (l₁ ++ l₂) Z :=
  (reach_append l₁ l₂ Z).symm

theorem iterate_reach_mono (l : Stages Λ) {n m : ℕ} (h : n ≤ m) (Z : Finset V) :
    (G.reach l)^[n] Z ⊆ (G.reach l)^[m] Z := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  induction d with
  | zero => exact Subset.rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact (ih (Nat.le_add_right _ _)).trans (subset_reach l _)

end Cones

/-! ### Conjugation by the product formula and by the rest -/

section Steps
variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q Λ : ℕ} {G : TermLabels V ι Λ}
  {h h' : ι → Op V q} {b b' : ℝ} {l : Stages Λ} {Z : Finset V} {K P X Y : Op V q}

theorem Terms.isHermitian_sum (hh : G.Terms h b) : (∑ i, h i).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]
  exact sum_congr rfl fun i _ => (hh.hermitian i).eq

theorem Terms.isHermitian_sum_add (hh : G.Terms h b) (hP : P.IsHermitian) (w : ℝ) :
    (∑ i, h i + (w : ℂ) • P).IsHermitian := by
  refine hh.isHermitian_sum.add ?_
  rw [IsHermitian, conjTranspose_smul, hP.eq]
  simp

theorem Terms.drift_star_mul_self (hh : G.Terms h b) (l : Stages Λ) (hK : K.IsHermitian) (s : ℝ) :
    (G.drift h l K s)ᴴ * G.drift h l K s = 1 := (Unitary.mem_iff.mp (hh.drift_mem_unitary l hK s)).1

theorem Terms.drift_mul_star_self (hh : G.Terms h b) (l : Stages Λ) (hK : K.IsHermitian) (s : ℝ) :
    G.drift h l K s * (G.drift h l K s)ᴴ = 1 := (Unitary.mem_iff.mp (hh.drift_mem_unitary l hK s)).2

theorem Terms.frame_star_mul_self (hh : G.Terms h b) (l : Stages Λ) (s : ℝ) :
    (G.frame h l s)ᴴ * G.frame h l s = 1 := (Unitary.mem_iff.mp (hh.frame_mem_unitary l s)).1

theorem Terms.frame_mul_star_self (hh : G.Terms h b) (l : Stages Λ) (s : ℝ) :
    G.frame h l s * (G.frame h l s)ᴴ = 1 := (Unitary.mem_iff.mp (hh.frame_mem_unitary l s)).2

/-- **One step of an evolution.** First the conjugation by the product formula, then by the rest. -/
theorem Terms.evo_neg_eq (hh : G.Terms h b) (l : Stages Λ) (hK : K.IsHermitian) (u : ℝ) (Y : Op V q) :
    evo K (-u) Y =
      (G.drift h l K u)ᴴ * ((G.frame h l u)ᴴ * Y * G.frame h l u) * G.drift h l K u := by
  have h1 := hh.exp_eq_frame_mul_drift l K u
  have h2 : NormedSpace.exp (-(Complex.I * u) • K) = (G.drift h l K u)ᴴ * (G.frame h l u)ᴴ := by
    rw [← EvoAux.conjTranspose_exp_I hK, h1, conjTranspose_mul]
  rw [evo, show Complex.I * ((-u : ℝ) : ℂ) = -(Complex.I * u) by push_cast; ring, neg_neg, h1, h2]
  simp only [Matrix.mul_assoc]

theorem Terms.evo_neg_eq_add (hh : G.Terms h b) (l : Stages Λ) (hP : P.IsHermitian) (w u : ℝ) (Y : Op V q) :
    evo (∑ i, h i + (w : ℂ) • P) (-u) Y =
      (G.drift h l (∑ i, h i + (w : ℂ) • P) u)ᴴ * ((G.frame h l u)ᴴ * Y * G.frame h l u) *
        G.drift h l (∑ i, h i + (w : ℂ) • P) u := hh.evo_neg_eq l (hh.isHermitian_sum_add hP w) u Y

/-- The conjugation by the product formula acts in the cone. -/
theorem Terms.supportedOn_conj (hh : G.Terms h b) (l : Stages Λ) (hX : SupportedOn Z X) (s : ℝ) :
    SupportedOn (G.reach l Z) ((G.frame h l s)ᴴ * X * G.frame h l s) := by
  have h1 := GibbsDepth.supportedOn_conj (hh.frameGates l s) hX
  rw [ginv_eq_conjTranspose fun g hg => hh.isUnitary_of_mem_frameGates hg, hh.gprod_frameGates] at h1
  exact h1.mono (hh.cone_frameGates l s Z).1

/-- **Locality.** The conjugation by the product formula depends only on the terms in the cone. -/
theorem Terms.conj_congr (hh : G.Terms h b) (hh' : G.Terms h' b')
    (H : ∀ j, G.supp j ⊆ G.reach l Z → h j = h' j) (hX : SupportedOn Z X) (s : ℝ) :
    (G.frame h l s)ᴴ * X * G.frame h l s = (G.frame h' l s)ᴴ * X * G.frame h' l s := by
  have h1 := hh.hasSum_frameCoeff l hX s
  simp only [frameCoeff_congr H] at h1
  exact h1.unique (hh'.hasSum_frameCoeff l hX s)

theorem Terms.isHermitian_conj (h : ι → Op V q) (l : Stages Λ) (hX : X.IsHermitian) (s : ℝ) :
    ((G.frame h l s)ᴴ * X * G.frame h l s).IsHermitian := isHermitian_conjTranspose_mul_mul _ hX

theorem Terms.norm_conj_le (hh : G.Terms h b) (l : Stages Λ) (X : Op V q) (s : ℝ) :
    ‖(G.frame h l s)ᴴ * X * G.frame h l s‖ ≤ ‖X‖ := by
  have h1 : ‖G.frame h l s‖ ≤ 1 := norm_isometry_le (hh.frame_star_mul_self l s)
  calc _ ≤ ‖(G.frame h l s)ᴴ‖ * ‖X‖ * ‖G.frame h l s‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖X‖ * 1 := by
        rw [l2_opNorm_conjTranspose]
        gcongr
    _ = ‖X‖ := by rw [one_mul, mul_one]

end Steps

/-! ### Events -/

section Events
variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q Λ : ℕ} (G : TermLabels V ι Λ)

/-- The degree of an event: the order of the coefficient. -/
def eventDeg : (ι × ℕ) ⊕ ℕ → ℕ := Sum.elim Prod.snd id

/-- The operator of an event: a coefficient `R_i^[m]` of the residual generator, or `w` times the coefficient
of order `m` of `S(s)† P S(s)`. -/
def eventOp (h : ι → Op V q) (k : ℕ) (Z : Finset V) (P : Op V q) (w : ℝ) : (ι × ℕ) ⊕ ℕ → Op V q :=
  Sum.elim (fun e => G.resid h k e.1 e.2) fun m => (w : ℂ) • G.frameCoeff h (suzuki Λ k) Z P m

/-- The generator of the rest for `K = ∑_i h_i + w P`, as a sum over the events. -/
def eventGen (h : ι → Op V q) (k : ℕ) (Z : Finset V) (P : Op V q) (w s : ℝ) : Op V q :=
  ∑' e, (s : ℂ) ^ eventDeg e • G.eventOp h k Z P w e

variable {G} {h h' : ι → Op V q} {b b' : ℝ} {k : ℕ} {Z : Finset V} {P : Op V q} {w : ℝ}

omit [Fintype ι] in
@[simp] theorem eventDeg_inl (e : ι × ℕ) : eventDeg (Sum.inl e) = e.2 := rfl

omit [Fintype ι] in
@[simp] theorem eventDeg_inr (m : ℕ) : eventDeg (Sum.inr m : (ι × ℕ) ⊕ ℕ) = m := rfl

@[simp] theorem eventOp_inl (e : ι × ℕ) : G.eventOp h k Z P w (Sum.inl e) = G.resid h k e.1 e.2 := rfl

@[simp] theorem eventOp_inr (m : ℕ) :
    G.eventOp h k Z P w (Sum.inr m) = (w : ℂ) • G.frameCoeff h (suzuki Λ k) Z P m := rfl

theorem Terms.isHermitian_eventOp (hh : G.Terms h b) (k : ℕ) (Z : Finset V) (hP : P.IsHermitian) (w : ℝ)
    (e : (ι × ℕ) ⊕ ℕ) : (G.eventOp h k Z P w e).IsHermitian := by
  rcases e with e | m
  · exact hh.isHermitian_resid k e.1 e.2
  · rw [eventOp_inr, IsHermitian, conjTranspose_smul, (hh.isHermitian_frameCoeff _ Z hP m).eq]
    simp

/-- The generator converges absolutely, for all times. -/
theorem Terms.summable_eventOp (hh : G.Terms h b) (hb : 0 ≤ b) (k : ℕ) (hP : SupportedOn Z P) (w ρ : ℝ) :
    Summable fun e => ‖G.eventOp h k Z P w e‖ * ρ ^ eventDeg e := by
  have h0 (A : Op V q) (m : ℕ) : ‖(ρ : ℂ) ^ m • A‖ = ‖‖A‖ * ρ ^ m‖ := by
    rw [norm_smul, norm_pow, Complex.norm_real, norm_mul, norm_norm, norm_pow, mul_comm]
  refine Summable.of_norm (Summable.sum _ ?_ ?_)
  · refine (hh.summable_resid hb k ρ).congr fun e => ?_
    exact h0 _ _
  · have h1 : Entire (G.conjS h (suzuki Λ k) Z (PowerSeries.C P)) := by
      rw [hh.conjS_eq _ (SuppS.const hP)]
      exact ((Entire.invS _).mul (.const P)).mul (.prodS _)
    refine ((h1.summable ρ).mul_left ‖(w : ℂ)‖).congr fun m => ?_
    rw [← norm_smul, smul_comm]
    exact h0 _ _

theorem Terms.hasSum_eventOp (hh : G.Terms h b) (hb : 0 ≤ b) (k : ℕ) (hP : SupportedOn Z P) (w s : ℝ) :
    HasSum (fun e => (s : ℂ) ^ eventDeg e • G.eventOp h k Z P w e)
      (G.residual h k s + (w : ℂ) • ((G.frame h (suzuki Λ k) s)ᴴ * P * G.frame h (suzuki Λ k) s)) := by
  refine HasSum.sum (hh.hasSum_residual hb k s) ?_
  have h1 := (hh.hasSum_frameCoeff (suzuki Λ k) hP s).const_smul (w : ℂ)
  simp only [smul_comm (w : ℂ)] at h1
  exact h1

theorem Terms.eventGen_eq (hh : G.Terms h b) (hb : 0 ≤ b) (k : ℕ) (hP : SupportedOn Z P) (w s : ℝ) :
    G.eventGen h k Z P w s =
      G.residual h k s + (w : ℂ) • ((G.frame h (suzuki Λ k) s)ᴴ * P * G.frame h (suzuki Λ k) s) :=
  (hh.hasSum_eventOp hb k hP w s).tsum_eq

/-- **The differential equation of the rest**, with the generator as a sum over the events. -/
theorem Terms.hasDerivAt_drift_eventGen (hh : G.Terms h b) (hb : 0 ≤ b) (k : ℕ) (hP : SupportedOn Z P)
    (w s : ℝ) : HasDerivAt (G.drift h (suzuki Λ k) (∑ i, h i + (w : ℂ) • P))
      (Complex.I • (G.eventGen h k Z P w s * G.drift h (suzuki Λ k) (∑ i, h i + (w : ℂ) • P) s)) s := by
  rw [hh.eventGen_eq hb k hP]
  exact hh.hasDerivAt_drift_add hb k P w s

end Events
end TermLabels

/-- The cone of `n` steps on the torus. -/
theorem torusLabels.iterate_reach_subset {L r₀ : ℕ} [NeZero L] (l : Stages (numColors r₀)) (n : ℕ)
    (Z : Finset (Site L)) : ((torusLabels L r₀).reach l)^[n] Z ⊆ thicken Z (n * (l.length * r₀)) := by
  induction n with
  | zero => exact subset_thicken Z _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ((TermLabels.reach_mono l ih).trans (reach_subset l _)).trans
      ((thicken_thicken_subset Z _ _).trans (thicken_mono Subset.rfl (le_of_eq ?_)))
    ring

end GibbsDepth
