import GibbsDepth.FinalCode
import GibbsDepth.ScaleCircuits
import GibbsDepth.ChangeOfScale

/-!
# The final visit of a tile with exact circuits

`visitOK_final`: a visit of one tile without gates that resolves the state of the tile into the final input
`TileCodes.pointDens` (one maximally mixed spin). The unitaries have exact circuits, and the weak changes are
trivial. `visitOK_final_code`: this holds for the codes of `ExactCodes.lean`, by
`FinalCode.exists_final_unitary`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace FinalCode
open ExactCodes CodeCircuits TileCodes HidingCode WordPhase Blocks Visits
open ChangeOfScale (mem_patchOf_zero mem_tileSites_singleton)

section TileOp
variable {Λ 𝓑 : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype 𝓑] [DecidableEq 𝓑] {q : ℕ} [NeZero q] (π : Λ → 𝓑)

/-- The sites of a tile as the sites of a set. -/
def tileEmb {b : 𝓑} {S : Finset Λ} (hS : ∀ x, x ∈ S ↔ π x = b) : {x // π x = b} ↪ S :=
  ⟨fun x => ⟨x.1, (hS x.1).mpr x.2⟩, fun _ _ h => Subtype.ext (congrArg (fun z : S => (z : Λ)) h)⟩

/-- An operator on a tile, restricted to the sites of the tile. -/
theorem restrict_tileOp {b : 𝓑} {S : Finset Λ} (hS : ∀ x, x ∈ S ↔ π x = b) (A : Op {x // π x = b} q) :
    restrict S (tileOp π b A) = extendOp (tileEmb π hS) A := by
  rw [← restrict_embed (Z := S) (extendOp (tileEmb π hS) A)]
  congr 1
  ext i j
  have h1 : AgreeOff (univ.map (tileEmb π hS)) (S.restrict i) (S.restrict j) := fun x hx =>
    absurd (mem_map.mpr ⟨(⟨x.1, (hS x.1).mp x.2⟩ : {x // π x = b}), mem_univ _, rfl⟩) hx
  rw [tileOp, slot_apply, fiberOp_update_apply, embed_apply, extendOp_apply, if_pos h1]
  have h2 : ∏ b' ∈ univ.erase b, (1 : Op {x // π x = b'} q) (fun x => i x) (fun x => j x) =
      if AgreeOff S i j then 1 else 0 := by
    split_ifs with h
    · refine prod_eq_one fun b' hb' => ?_
      rw [one_apply, if_pos]
      funext x
      exact h x fun hx => ne_of_mem_erase hb' (x.2.symm.trans ((hS x.1).mp hx))
    · rw [AgreeOff] at h
      push Not at h
      obtain ⟨x, hx, hne⟩ := h
      refine prod_eq_zero (mem_erase.mpr ⟨fun h => hx ((hS x).mpr h), mem_univ (π x)⟩) ?_
      rw [one_apply, if_neg fun h => hne (congrFun h ⟨x, rfl⟩)]
  rw [h2, mul_ite, mul_one, mul_zero]
  rfl

end TileOp

/-- **The final visit of a tile.** Let every operator of the class `old` on the tile be a positive combination
of the final input `pointDens`, conjugated by unitaries with exact circuits. Then the visit of this tile
without gates is possible, with trivial weak changes. -/
theorem visitOK_final {L n q : ℕ} [NeZero L] [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) {F P X : ℕ}
    {c : ℝ} (hF : 1 ≤ F)
    (hP : synthDepth q 1 ≤ P) {old : ∀ b, Op {x // cell (L := L) hn x = b} q → Prop}
    (x₀ : ∀ b, {x // cell (L := L) hn x = b}) (b : Fin n × Fin n)
    (h : ∀ ρ, old b ρ → ∃ (E : Type) (_ : Fintype E) (p : E → ℝ) (W : E → Op {x // cell (L := L) hn x = b} q),
      (∀ e, 0 ≤ p e) ∧ (∀ e, W e ∈ unitary (Op {x // cell (L := L) hn x = b} q)) ∧
      (∀ e, ApproxOn (P * (X + 1) ^ P) (P * (X + 1) ^ P) 0 (W e)) ∧
      ρ = ∑ e, (p e : ℂ) • (W e * pointDens (x₀ b) * (W e)ᴴ)) :
    VisitOKBy (visitPB hn F P X c) (visitPW hn F P X) (cell hn) [] old (fun b ρ => ρ = pointDens (x₀ b))
      ⟨{b}, ∅, patchOf hn 0 b⟩ := by
  intro l hl ρ hρ
  obtain rfl := List.sublist_nil.mp hl
  obtain ⟨E, _, p, W, hp, hW, hWc, hρb⟩ := h _ (hρ b (mem_singleton_self b))
  have hS : ∀ x : Site L, x ∈ patchOf hn 0 b ↔ cell hn x = b := fun x => mem_patchOf_zero hn
  have hsupp : ∀ A : Op {x // cell (L := L) hn x = b} q, SupportedOn (patchOf hn 0 b)
      (tileOp (cell hn) b A) := fun A =>
    (supportedOn_tileOp (cell hn) b A).mono fun x hx => (hS x).mpr ((mem_tileSites_singleton hn).mp hx)
  have hP0 : 1 ≤ P := (Nat.one_le_iff_ne_zero.mpr (by
    rw [synthDepth]; have := NeZero.ne q; positivity)).trans hP
  have hpow : ∀ N, (X + 1) ^ P ≤ (X + N + 1) ^ P := fun N => Nat.pow_le_pow_left (by omega) P
  have hwork : ∀ N, P * (X + 1) ^ P ≤ P * (X + 1) ^ P * (Nat.log 2 (N + 2) + 1) := fun N =>
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  -- the trivial weak change and the unitaries
  let Bg : Gate (Site L) q :=
    { supp := patchOf hn 0 b, op := 1, inv := 1, supp_op := .one _, supp_inv := .one _,
      op_inv := Matrix.one_mul 1,
      inv_op := Matrix.one_mul 1 }
  have hU : ∀ e, W e * (W e)ᴴ = 1 ∧ (W e)ᴴ * W e = 1 := fun e => by
    have := hW e
    rw [Unitary.mem_iff] at this
    exact ⟨this.2, this.1⟩
  let Wg : E → Gate (Site L) q := fun e =>
    { supp := patchOf hn 0 b
      op := tileOp (cell hn) b (W e)
      inv := tileOp (cell hn) b (W e)ᴴ
      supp_op := hsupp _
      supp_inv := hsupp _
      op_inv := by rw [tileOp_mul, (hU e).1, tileOp_one]
      inv_op := by rw [tileOp_mul, (hU e).2, tileOp_one] }
  have hBg : visitPB hn F P X c Bg := by
    refine ⟨⟨b, .inr rfl⟩, ?_, fun N => ⟨0, ?_, ?_⟩⟩
    · rw [Gate.size]
      simp only [Bg, sub_self, norm_zero, add_zero]
      exact (Real.exp_pos _).le
    · have h1 := HasBlock.of_norm_le hq (A := (0 : Op (patchOf (L := L) hn 0 b) q)) (Z := ∅)
        ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩ (Real.exp_pos (-(c * (X * Real.log X))))
        (by rw [norm_zero]; exact (Real.exp_pos _).le)
      rw [card_empty, zero_add] at h1
      refine h1.mono ?_ ?_
      · calc synthDepth q 1 ≤ P * 1 := by rwa [mul_one]
          _ ≤ P * (X + N + 1) ^ P := Nat.mul_le_mul_left P (Nat.one_le_pow _ _ (Nat.succ_pos _))
          _ ≤ F * (P * (X + N + 1) ^ P) := Nat.le_mul_of_pos_left _ hF
      · exact (Nat.mul_pos hP0 (Nat.one_le_pow _ _ (Nat.succ_pos _))).trans_le (hwork N)
    · simp only [Bg, sub_self, map_zero, norm_zero]
      positivity
  have hWg : ∀ e, visitPW hn F P X (Wg e) := fun e => by
    refine ⟨⟨b, .inr rfl⟩, fun N => ?_⟩
    change ApproxOn _ _ _ (restrict (patchOf hn 0 b) (tileOp (cell hn) b (W e)))
    rw [restrict_tileOp (cell hn) hS]
    refine ((hWc e).extend _).mono ?_ (hwork N) (by positivity)
    exact (Nat.mul_le_mul_left P (hpow N)).trans (Nat.le_mul_of_pos_left _ hF)
  refine ⟨E, inferInstance, p, fun _ => Bg, Wg, fun _ => fiberOp (cell hn)
      (Function.update ρ b (pointDens (x₀ b))), hp,
    fun e => ⟨subset_rfl, hBg, subset_rfl, tileOp_mem_unitary (cell hn) b (hW e), hWg e⟩, fun e => ?_, ?_⟩
  · refine ⟨Function.update ρ b (pointDens (x₀ b)), fun b' hb' => ?_, fun b' hb' => ?_, ?_⟩
    · have hb'' : b' = b := mem_singleton.mp hb'
      subst hb''
      rw [Function.update_self]
    · have hb'' : b' ≠ b := fun h => hb' (mem_singleton.mpr h)
      rw [Function.update_of_ne hb'']
    · simp [Visits.keep, wprod]
  · have e1 : wprod ([] : List (WGate L q)) = 1 := rfl
    rw [e1, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
    have e2 : fiberOp (cell hn) ρ = slot (cell hn) ρ b (ρ b) := by rw [slot_apply, Function.update_eq_self]
    rw [e2, hρb, map_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [map_smul, slot_apply, ← tileOp_mul_mul (cell hn) ρ b (W e) (W e)]
    simp only [Bg, Wg, Matrix.one_mul]

/-- **The final visit for the exact codes.** The operators of the class `old` on the tile `b` are the mixtures
of the vectors of a fixed code, with any member of the ensemble, any labels and any unit one-site vectors off
the storage sites. The site `x₀ b` is not a storage site. -/
theorem visitOK_final_code {L n q : ℕ} [NeZero L] [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) {F P X : ℕ} {c : ℝ}
    (hF : 1 ≤ F) (hP : synthDepth q 1 ≤ P) {old : ∀ b, Op {x // cell (L := L) hn x = b} q → Prop}
    (x₀ : ∀ b, {x // cell (L := L) hn x = b}) (b : Fin n × Fin n) {D Y : Type} [Fintype D]
      [DecidableEq D] [Fintype Y]
    [DecidableEq Y] {J m : ℕ} {U : Finset {x // cell (L := L) hn x = b}}
    {good : Finset {x // cell (L := L) hn x = b} → Prop} (C : Code q {x // cell (L := L) hn x = b} D Y J U
      good)
    {x₁ : {x // cell (L := L) hn x = b}} (hx₁ : x₁ ∈ U) (hg : good {x₁}) (hx₀ : x₀ b ∉ U) (i₀ : Y)
    (hd : finalDepth q J m (Fintype.card {x // cell (L := L) hn x = b}) (Fintype.card D) (Fintype.card Y) ≤
      P * (X + 1) ^ P) (hw : finalWork J m (Fintype.card D) (Fintype.card Y) ≤ P * (X + 1) ^ P)
    (h : ∀ ρ, old b ρ → ∃ (p : Word D q) (r : {x // cell (L := L) hn x = b} × Fin (J + 1) → ZMod q)
      (M : {x // cell (L := L) hn x = b} → Matrix (Fin (m + 2)) Y (ZMod q))
      (a : {x // cell (L := L) hn x = b} → Fin q × Fin q) (t : {x // cell (L := L) hn x = b} →
        Fin (m + 2) → ZMod q)
      (f : {x // cell (L := L) hn x = b} → Fin q × Fin q → Word (Fin (J + 1)) q → Fin q → ℂ),
      (∀ x ∈ U, ∀ z, f x z = store) ∧ (∀ x z u, vnorm (f x z u) = 1) ∧
        ρ = codeDensity fun y k => C.cols p r M a t f k y) :
    VisitOKBy (visitPB hn F P X c) (visitPW hn F P X) (cell hn) [] old (fun b ρ => ρ = pointDens (x₀ b))
      ⟨{b}, ∅, patchOf hn 0 b⟩ := by
  refine visitOK_final hq hn hF hP x₀ b fun ρ hρ => ?_
  obtain ⟨p, r, M, a, t, f, hU, hf, rfl⟩ := h ρ hρ
  obtain ⟨W, hW, hWc, -, hW1⟩ := exists_final_unitary hq C p r M a t hU hf hx₁ hg i₀ hx₀
  refine ⟨Word Y q, inferInstance, fun _ => ((q : ℝ) ^ Fintype.card Y)⁻¹, W, fun _ => by positivity, hW,
    fun l => (hWc l).mono hd hw le_rfl, ?_⟩
  rw [hW1, smul_sum]
  push_cast
  rfl

end FinalCode
end GibbsDepth
