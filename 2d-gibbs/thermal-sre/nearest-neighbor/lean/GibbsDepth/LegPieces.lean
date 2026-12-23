import GibbsDepth.StepWords

/-!
# The local pieces of the letters of a bin

A letter `U_i · stepLeg p · Ũ_l · Q_ks` of `StepWords.lean` is not local as it stands: its leg is a nested
commutator of events, and the frame conjugations of a leg spread every event. Here the conjugations are moved
onto the events, and the commutators are expanded over the sides of the events, so that a letter becomes a sum
of products of local pieces.

* `Terms.fconj_mul`, `Terms.fconj_nestedComm`: for Hermitian terms the frame is unitary, so its conjugation
  `fconj` is an automorphism (this fails for terms that are not Hermitian).
* `Terms.legOp_eq_nestedComm`: `legOp` is one nested commutator of the events `legEvents`, every event
  conjugated by the frame steps that follow it.
* `Terms.stepLeg_eq_sum_sides`, `Terms.glOp_eq_sum_sides`: a leg and a letter as sums over the sides of the
  events.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

/-! ### Nested commutators over the sides of their letters -/

section Sides
variable {R α : Type*} [Ring R] [Module ℂ R]

theorem sideSign_smul (c : List (R × Bool)) (X : R) :
    sideSign c • X = ((-1 : ℂ) ^ (c.filter fun p => p.2).length) • X := by
  rw [sideSign, ← Int.cast_smul_eq_zsmul ℂ]
  push_cast
  rfl

/-- **The two sides of the commutators**, for the letters `f a` with `a` in a list: the left letters (the
outermost first), the middle and the right letters (the innermost first). -/
theorem nestedComm_map_eq_sum_sides (f : α → R) (L : List α) (O : R) :
    nestedComm (L.map f) O = ∑ s : Fin L.length → Bool,
      ((-1 : ℂ) ^ ((List.ofFn fun j => (L.get j, s j)).filter fun p => p.2).length) •
        ((((List.ofFn fun j => (L.get j, s j)).filter fun p => !p.2).map fun p => f p.1).reverse.prod * O *
          (((List.ofFn fun j => (L.get j, s j)).filter fun p => p.2).map fun p => f p.1).prod) := by
  have e1 : L.map f = List.ofFn fun j => f (L.get j) := by
    have := congrArg (List.map f) (List.ofFn_get L)
    rw [List.map_ofFn] at this
    exact this.symm
  rw [e1, nestedComm_eq_sum_sides]
  refine sum_congr rfl fun s _ => ?_
  have e2 : (List.ofFn fun j => (f (L.get j), s j)) =
      (List.ofFn fun j => (L.get j, s j)).map fun p => (f p.1, p.2) := by
    rw [List.map_ofFn]
    rfl
  rw [sideSign_smul, sideWord_eq_prod, e2, leftLetters, rightLetters]
  simp only [List.filter_map, List.length_map, List.map_map, Function.comp_def]

end Sides

/-! ### The local pieces of a letter (layer 2a)

A letter `U_i · stepLeg p · Ũ_l · Q_ks` is a sum over the sides of the events of its leg of products of local
pieces: the frame conjugations of `legOp` are moved onto the events (every event is conjugated by the frame
steps that follow it), the nested commutator is a sum over sides (`nestedComm_eq_sum_sides`), and a word with
sides is the product of the left letters, the middle and the right letters (`sideWord_eq_prod`). -/

namespace Leg

/-- **The local pieces of the letters.** `head i = U_i`, `tail l = Ũ_l`, `defect k = Q_k`, `rem i = R_i`;
`core σ ord m` is the Taylor coefficient of order `ord` of the partial frame on `P`, conjugated by `m` frame
steps of the sign `σ`; `event σ e m` is the operator of the event `e`, conjugated by `m` frame steps of the
sign `σ`. -/
inductive GPiece (ι : Type*) where
  | head (i : ℕ)
  | tail (l : ℕ)
  | defect (k : ℕ)
  | rem (i : ℕ)
  | core (σ : Bool) (ord m : ℕ)
  | event (σ : Bool) (e : Ev ι) (m : ℕ)

/-- The events of a leg with the number of frame steps that follow them, the innermost (latest) first: the
partial events (followed by all `k` frame steps), then the events of the full intervals `0, 1, …, k - 1`. -/
def legEvents {ι : Type*} {k : ℕ} (ω : LegData ι k) : List (Ev ι × ℕ) :=
  (ω.2.1.reverse.map fun e => (e, k)) ++
    (List.finRange k).flatMap fun i => (ω.2.2 i).reverse.map fun e => (e, k - 1 - (i : ℕ))

/-- The number of events of a letter (zero for a remainder). -/
def glEvents {ι : Type*} : GLetter ι → ℕ
  | Sum.inl x => (legEvents x.2.1.2.2).length
  | Sum.inr _ => 0

/-- The events of a leg letter with their sides. -/
def sidedEvents {ι : Type*} (x : ℕ × Atom ι × ℕ × List ℕ) (s : Fin (legEvents x.2.1.2.2).length → Bool) :
    List ((Ev ι × ℕ) × Bool) :=
  List.ofFn fun j => ((legEvents x.2.1.2.2).get j, s j)

/-- **The pieces of a letter** with the sides `s` of its events: `U_i`, the left events (the outermost first),
the core, the right events (the innermost first), `Ũ_l` and the defects; or `R_i`, `Ũ_l` and the defects. -/
def glPieces {ι : Type*} : (x : GLetter ι) → (Fin (glEvents x) → Bool) → List (GPiece ι)
  | Sum.inl x, s =>
    [GPiece.head x.1] ++
      (((sidedEvents x s).filter fun p => !p.2).map fun p => GPiece.event x.2.1.1 p.1.1 p.1.2).reverse ++
      [GPiece.core x.2.1.1 x.2.1.2.2.1 x.2.1.2.1] ++
      ((sidedEvents x s).filter fun p => p.2).map (fun p => GPiece.event x.2.1.1 p.1.1 p.1.2) ++
      [GPiece.tail x.2.2.1] ++ x.2.2.2.map GPiece.defect
  | Sum.inr x, _ => [GPiece.rem x.1, GPiece.tail x.2.1] ++ x.2.2.map GPiece.defect

end Leg

namespace TermLabels
open Leg

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q Λ : ℕ}

section Pieces
variable (G : TermLabels V ι Λ) (h : ι → Op V q) (kS : ℕ) (Z : Finset V) (P : Op V q) (ν : ℝ → ℂ) (a : ℝ)
  (c : Cuts)

/-- **The operator of a piece.** -/
def pieceOp : GPiece ι → Op V q
  | GPiece.head i => propPart (G.Dmain h kS Z P ν a c) i
  | GPiece.tail l => invPart (G.Dmain h kS Z P ν a c) l
  | GPiece.defect k => defectPart (G.Dmain h kS Z P ν a c) c.N k
  | GPiece.rem i => remPart (G.Dmain h kS Z P ν a c) c.N i
  | GPiece.core σ ord m => (G.fconj h kS (-(timeSign σ * a)))^[m] (G.frameCoeff h (suzuki Λ kS) Z P ord)
  | GPiece.event σ e m => (G.fconj h kS (-(timeSign σ * a)))^[m] (G.eventOp h kS Z P 1 e)

open Classical in
/-- **The coefficient of a letter with sides**: the coefficient of the leg times the sign of the sides, and
zero if a range condition of `glOp` fails. -/
def glCoefS : (x : GLetter ι) → (Fin (glEvents x) → Bool) → ℂ
  | Sum.inl x, s => if x.1 ≤ c.N ∧ x.2.1 ∉ mainLegs ι c.K₀ c.N₀ c.m₀ c.nw ∧ x.2.2.1 ≤ c.N then
      -Complex.I * kernelMoment ν a x.2.1.1 x.2.1.2.1 (legDeg x.2.1.2.2) * legCoef' x.2.1.1 a x.2.1.2.2 *
        ((-1 : ℂ) ^ ((sidedEvents x s).filter fun p => p.2).length)
      else 0
  | Sum.inr x, _ => if x.1 ≤ c.N + c.nw ∧ x.2.1 ≤ c.N then 1 else 0

variable {G} {h : ι → Op V q} {b : ℝ} {kS : ℕ} {Z : Finset V} {P : Op V q}

/-! ### The conjugation by the frame is an automorphism -/

theorem fconj_sub (h : ι → Op V q) (kS : ℕ) (u : ℝ) (X Y : Op V q) :
    G.fconj h kS u (X - Y) = G.fconj h kS u X - G.fconj h kS u Y := by
  simp only [fconj, Matrix.mul_sub, Matrix.sub_mul]

/-- **The conjugation by the frame is multiplicative**, because the frame of Hermitian terms is unitary. -/
theorem Terms.fconj_mul (hh : G.Terms h b) (kS : ℕ) (u : ℝ) (X Y : Op V q) :
    G.fconj h kS u (X * Y) = G.fconj h kS u X * G.fconj h kS u Y := by
  have h1 := hh.frame_mul_star_self (suzuki Λ kS) u
  set S := G.frame h (suzuki Λ kS) u
  change Sᴴ * (X * Y) * S = Sᴴ * X * S * (Sᴴ * Y * S)
  calc Sᴴ * (X * Y) * S = Sᴴ * X * (1 * (Y * S)) := by rw [Matrix.one_mul]; noncomm_ring
    _ = Sᴴ * X * (S * Sᴴ * (Y * S)) := by rw [h1]
    _ = _ := by noncomm_ring

theorem Terms.fconj_nestedComm (hh : G.Terms h b) (kS : ℕ) (u : ℝ) (l : List (Op V q)) (X : Op V q) :
    G.fconj h kS u (nestedComm l X) = nestedComm (l.map (G.fconj h kS u)) (G.fconj h kS u X) := by
  induction l generalizing X with
  | nil => rfl
  | cons g l ih =>
    rw [nestedComm_cons, ih, List.map_cons, nestedComm_cons, fconj_sub, hh.fconj_mul, hh.fconj_mul]

/-! ### A leg as one nested commutator -/

omit [Fintype ι] in
/-- The events of a leg with one more full interval. -/
theorem legEvents_snoc {k : ℕ} (ω : LegData ι k) (c : List (Ev ι)) :
    legEvents ((ω.1, ω.2.1, Fin.snoc ω.2.2 c) : LegData ι (k + 1)) =
      ((legEvents ω).map fun p => (p.1, p.2 + 1)) ++ c.reverse.map fun e => (e, 0) := by
  simp only [legEvents, List.finRange_succ_last, List.flatMap_append, List.map_append, List.map_map,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, Fin.snoc_last, List.flatMap_map, Fin.snoc_castSucc,
    List.map_flatMap, List.append_assoc]
  congr 2
  · refine List.flatMap_congr fun i _ => ?_
    refine List.map_congr_left fun e _ => ?_
    have := i.isLt
    simp only [Function.comp_apply, Fin.val_castSucc, Prod.mk.injEq, true_and]
    omega
  · refine List.map_congr_left fun e _ => ?_
    simp

/-- **A leg is one nested commutator** of its events, the innermost first. Every event is conjugated by the
frame steps that follow it, and the core by all of them. -/
theorem Terms.legOp_eq_nestedComm (hh : G.Terms h b) (kS : ℕ) (Z : Finset V) (P : Op V q) (w u : ℝ) {k : ℕ}
    (ω : LegData ι k) :
    G.legOp h kS Z P w u ω =
      nestedComm ((legEvents ω).map fun p => (G.fconj h kS u)^[p.2] (G.eventOp h kS Z P w p.1))
        ((G.fconj h kS u)^[k] (G.frameCoeff h (suzuki Λ kS) Z P ω.1)) := by
  induction k with
  | zero =>
    rw [legOp_zero, driftWord]
    congr 1
    simp [legEvents, List.map_reverse, Function.comp_def]
  | succ k ih =>
    obtain ⟨N, part, full⟩ := ω
    have hf : full = Fin.snoc (fun i : Fin k => full i.castSucc) (full (Fin.last k)) :=
      (Fin.snoc_init_self full).symm
    rw [hf]
    have h1 := G.legOp_snoc h kS Z P w u ((N, part, fun i : Fin k => full i.castSucc) : LegData ι k)
      (full (Fin.last k))
    simp only at h1
    rw [h1, ih, hh.fconj_nestedComm, driftWord, ← nestedComm_append]
    have h2 := legEvents_snoc ((N, part, fun i : Fin k => full i.castSucc) : LegData ι k) (full (Fin.last k))
    simp only at h2
    rw [h2, List.map_append, List.map_map, List.map_map, List.map_map,
      ← Function.iterate_succ_apply' (f := G.fconj h kS u)]
    congr 2
    · refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply, Function.iterate_succ_apply']
    · rw [List.map_reverse]
      refine congrArg List.reverse (List.map_congr_left fun e _ => ?_)
      simp only [Function.comp_apply, Function.iterate_zero, id_eq]

/-! ### The sides of the events -/

/-- **A leg of a step as a sum over the sides of its events** of products of the conjugated events and of the
core. -/
theorem Terms.stepLeg_eq_sum_sides (hh : G.Terms h b) (kS : ℕ) (Z : Finset V) (P : Op V q) (ν : ℝ → ℂ) (a : ℝ)
    (c : Cuts) (x : ℕ × Atom ι × ℕ × List ℕ) :
    G.stepLeg h kS Z P ν a x.2.1 = ∑ s : Fin (legEvents x.2.1.2.2).length → Bool,
      (-Complex.I * kernelMoment ν a x.2.1.1 x.2.1.2.1 (legDeg x.2.1.2.2) * legCoef' x.2.1.1 a x.2.1.2.2 *
        (-1 : ℂ) ^ ((sidedEvents x s).filter fun p => p.2).length) •
      ((((sidedEvents x s).filter fun p => !p.2).map fun p =>
          G.pieceOp h kS Z P ν a c (GPiece.event x.2.1.1 p.1.1 p.1.2)).reverse.prod *
        G.pieceOp h kS Z P ν a c (GPiece.core x.2.1.1 x.2.1.2.2.1 x.2.1.2.1) *
        (((sidedEvents x s).filter fun p => p.2).map fun p =>
          G.pieceOp h kS Z P ν a c (GPiece.event x.2.1.1 p.1.1 p.1.2)).prod) := by
  rw [stepLeg, hh.legOp_eq_nestedComm, nestedComm_map_eq_sum_sides, Finset.smul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [smul_smul]
  rfl

/-- **A letter as a sum over the sides of its events of products of local pieces.** The terms have to be
Hermitian, since the frame is moved through the products. -/
theorem Terms.glOp_eq_sum_sides (hh : G.Terms h b) (kS : ℕ) (Z : Finset V) (P : Op V q) (ν : ℝ → ℂ) (a : ℝ)
    (c : Cuts) (x : GLetter ι) :
    G.glOp h kS Z P ν a c x =
      ∑ s : Fin (glEvents x) → Bool,
        glCoefS ν a c x s • ((glPieces x s).map (G.pieceOp h kS Z P ν a c)).prod := by
  rcases x with x | x
  · by_cases hc : x.1 ≤ c.N ∧ x.2.1 ∉ mainLegs ι c.K₀ c.N₀ c.m₀ c.nw ∧ x.2.2.1 ≤ c.N
    · have e : G.glOp h kS Z P ν a c (Sum.inl x) = propPart (G.Dmain h kS Z P ν a c) x.1 *
          G.stepLeg h kS Z P ν a x.2.1 * invPart (G.Dmain h kS Z P ν a c) x.2.2.1 *
            (x.2.2.2.map (defectPart (G.Dmain h kS Z P ν a c) c.N)).prod := by
        simp only [glOp, StepWords.letterOp, if_pos hc]
      rw [e, hh.stepLeg_eq_sum_sides kS Z P ν a c x, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Fintype.sum_congr _ _ fun s => ?_
      simp only [glCoefS, if_pos hc, glPieces, List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, List.map_map, List.map_reverse, Function.comp_def]
      rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
      refine congrArg _ ?_
      simp only [pieceOp, mul_assoc]
    · have e : G.glOp h kS Z P ν a c (Sum.inl x) = 0 := by
        simp only [glOp, StepWords.letterOp, if_neg hc]
      rw [e]
      refine (sum_eq_zero fun s _ => ?_).symm
      simp only [glCoefS, if_neg hc, zero_smul]
  · -- there is exactly one choice of sides for no events
    have e0 : ∀ (m : ℕ), m = 0 → ∀ (F : (Fin m → Bool) → Op V q) (s₀ : Fin m → Bool), ∑ s, F s = F s₀ := by
      rintro _ rfl F s₀
      rw [Fintype.sum_unique]
      exact congrArg F (Subsingleton.elim _ _)
    refine Eq.trans ?_ (e0 (glEvents (Sum.inr x : GLetter ι)) rfl _ fun _ => true).symm
    by_cases hc : x.1 ≤ c.N + c.nw ∧ x.2.1 ≤ c.N
    · simp only [glOp, StepWords.letterOp, if_pos hc, glCoefS, one_smul, glPieces, List.map_append,
        List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pieceOp,
        List.map_map, Function.comp_def]
    · simp only [glOp, StepWords.letterOp, if_neg hc, glCoefS, zero_smul]

end Pieces

end TermLabels

end GibbsDepth
