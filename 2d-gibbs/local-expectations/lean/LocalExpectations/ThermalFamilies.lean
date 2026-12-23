import GibbsDepth.GateBlocks
import LocalExpectations.DigitEvolution
import LocalExpectations.GateFamilies
import LocalExpectations.ThermalLocality

/-!
# The thermal gates as families of gates

Let the Hamiltonian depend on input bits, `Hf : InputHam 𝒳 q r₀ b ε`. The thermal gates are explicit
functions of the Hamiltonian, so they are functions of the bits. This file puts them into the form `GateFam`
of GateFamilies.lean: every gate has a fixed set of sites, it depends only on the bits at these sites, its
digit norm is at most `A`, and the low digits change it by at most `θ A`.

**The results.** The low digits change every term by at most `η` in digit norm, for weights `w` with `R ≤ θ
w` (`InputHam.LowLE`). If `η` times the number of the terms in a gate is small, then:
* `exists_lengthFam`: the gates of `G.lengthLayers (Hf.H x) j`, with `A = exp (C (1 + b) σ³)` and `σ = side
  (j + 1)`. `exists_corrFam` is the same for the corrections with both kernels.
* `exists_firstFam`, `exists_initFam`: the gates of `G.firstLayers` and of `G.initLayers`, with `A = exp (C
  (1 + b) s²)`.

In one layer the sets of sites are disjoint, so every site lies in at most one of them. The constants
`lengthConst` and `cellConst` depend only on the range `r₀` and on `M`.

**The method.** `FamCost w S κ g` says that the family `g` has the fixed support `S`, that the bits at `S`
determine the gate, and that the digit norms of the gate and of its inverse for the weights `w` are at most
`e^κ`. There are rules for products, adjoints, groups of gates and conjugations. A conjugation `Gate.conj l
g` contains all gates of the list `l`, but only the gates in the cone of `g` matter, and their positions do
not depend on the input. The costs of the steps come from DigitEvolution.lean. The larger weights `w` make
the low parts small (`digitNorm_low_le`), so no estimates of differences are needed.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations

/-! ### Digit norms of products of gates -/

namespace ThermalFamilies

section Products
variable {J ι V : Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V] {q : ℕ} {w : J → ℝ}

theorem digitNorm_one_le : digitNorm w (fun _ : J → Bool => (1 : Op V q)) ≤ 1 := by
  rw [digitNorm_const]; exact norm_one_matrix_le

theorem digitNorm_sum_le {E : Type*} [NormedAddCommGroup E] (hw : ∀ j, 1 ≤ w j) (s : Finset ι)
    (f : ι → (J → Bool) → E) : digitNorm w (fun y => ∑ i ∈ s, f i y) ≤ ∑ i ∈ s, digitNorm w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [digitNorm_const]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (digitNorm_add_le hw _ _).trans (add_le_add le_rfl ih)

/-- The digit norm of an ordered product. -/
theorem digitNorm_gprod_le (hw : ∀ j, 1 ≤ w j) (l : List ι) {g : ι → (J → Bool) → Gate V q} {κ : ι → ℝ}
    (h : ∀ i ∈ l, digitNorm w (fun y => (g i y).op) ≤ Real.exp (κ i)) :
    digitNorm w (fun y => gprod (l.map fun i => g i y)) ≤ Real.exp (l.map κ).sum := by
  induction l with
  | nil => simpa [gprod] using digitNorm_one_le (w := w) (V := V) (q := q)
  | cons i l ih =>
    simp only [List.map_cons, gprod_cons, List.sum_cons]
    rw [Real.exp_add]
    exact (digitNorm_mul_le hw _ _).trans (mul_le_mul (h i List.mem_cons_self)
      (ih fun k hk => h k (List.mem_cons_of_mem i hk)) (digitNorm_nonneg hw) (Real.exp_pos _).le)

/-- The digit norm of the inverse of an ordered product. -/
theorem digitNorm_ginv_le (hw : ∀ j, 1 ≤ w j) (l : List ι) {g : ι → (J → Bool) → Gate V q} {κ : ι → ℝ}
    (h : ∀ i ∈ l, digitNorm w (fun y => (g i y).inv) ≤ Real.exp (κ i)) :
    digitNorm w (fun y => ginv (l.map fun i => g i y)) ≤ Real.exp (l.map κ).sum := by
  induction l with
  | nil => simpa [ginv] using digitNorm_one_le (w := w) (V := V) (q := q)
  | cons i l ih =>
    simp only [List.map_cons, ginv_cons, List.sum_cons]
    rw [add_comm, Real.exp_add]
    exact (digitNorm_mul_le hw _ _).trans (mul_le_mul (ih fun k hk => h k (List.mem_cons_of_mem i hk))
      (h i List.mem_cons_self) (digitNorm_nonneg hw) (Real.exp_pos _).le)

end Products

/-! ### Families of gates with a fixed support -/

section Families
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q : ℕ}

/-- **A family of gates with a fixed support `S`.** The bits at `S` determine the gate. For the table bits
`u` the digit norms of the operator and of its inverse, with the weights `w`, are at most `e^(κ u)`. -/
structure FamCost (w : 𝒳.J → ℝ) (S : Finset (Site L)) (κ : (𝒳.I → Bool) → ℝ) (g : 𝒳.Cfg → Gate (Site L) q) :
    Prop where
  supp : ∀ x, (g x).supp = S
  loc : ∀ x x', 𝒳.AgreeOn S x x' → g x = g x'
  op : ∀ u, digitNorm w (fun y => (g (u, y)).op) ≤ Real.exp (κ u)
  inv : ∀ u, digitNorm w (fun y => (g (u, y)).inv) ≤ Real.exp (κ u)

namespace FamCost
variable {w : 𝒳.J → ℝ} {S S' : Finset (Site L)} {κ κ' : (𝒳.I → Bool) → ℝ} {g g' : 𝒳.Cfg → Gate (Site L) q}

theorem mono (h : FamCost w S κ g) (hκ : ∀ u, κ u ≤ κ' u) : FamCost w S κ' g where
  supp := h.supp
  loc := h.loc
  op u := (h.op u).trans (Real.exp_le_exp.mpr (hκ u))
  inv u := (h.inv u).trans (Real.exp_le_exp.mpr (hκ u))

theorem symm (h : FamCost w S κ g) : FamCost w S κ fun x => (g x).symm where
  supp := h.supp
  loc x x' hx := by rw [h.loc x x' hx]
  op := h.inv
  inv := h.op

theorem adj (h : FamCost w S κ g) : FamCost w S κ fun x => (g x).adj where
  supp := h.supp
  loc x x' hx := by rw [h.loc x x' hx]
  op u := (digitNorm_conjTranspose w fun y => (g (u, y)).op).le.trans (h.op u)
  inv u := (digitNorm_conjTranspose w fun y => (g (u, y)).inv).le.trans (h.inv u)

theorem mul (hw : ∀ j, 1 ≤ w j) (h : FamCost w S κ g) (h' : FamCost w S' κ' g') :
    FamCost w (S ∪ S') (fun u => κ u + κ' u) fun x => (g x).mul (g' x) where
  supp x := by rw [Gate.mul_supp, h.supp, h'.supp]
  loc x x' hx := by rw [h.loc x x' (hx.mono subset_union_left), h'.loc x x' (hx.mono subset_union_right)]
  op u := by
    rw [Real.exp_add]
    exact (digitNorm_mul_le hw _ _).trans
      (mul_le_mul (h.op u) (h'.op u) (digitNorm_nonneg hw) (Real.exp_pos _).le)
  inv u := by
    rw [add_comm, Real.exp_add]
    exact (digitNorm_mul_le hw _ _).trans
      (mul_le_mul (h'.inv u) (h.inv u) (digitNorm_nonneg hw) (Real.exp_pos _).le)

variable {ι : Type*} {l : List ι} {f : ι → 𝒳.Cfg → Gate (Site L) q} {T : ι → Finset (Site L)}
  {c : ι → (𝒳.I → Bool) → ℝ}

theorem map_eq (h : ∀ i ∈ l, FamCost w (T i) (c i) (f i)) (hS : ∀ i ∈ l, T i ⊆ S) {x x' : 𝒳.Cfg}
    (hx : 𝒳.AgreeOn S x x') : (l.map fun i => f i x) = l.map fun i => f i x' :=
  List.map_congr_left fun i hi => (h i hi).loc x x' (hx.mono (hS i hi))

/-- The product of a list as a gate on a given set. -/
theorem group (hw : ∀ j, 1 ≤ w j) (h : ∀ i ∈ l, FamCost w (T i) (c i) (f i)) (hS : ∀ i ∈ l, T i ⊆ S)
    (hs : ∀ x, ∀ g ∈ l.map fun i => f i x, g.supp ⊆ S) :
    FamCost w S (fun u => (l.map fun i => c i u).sum)
      fun x => Gate.group S (l.map fun i => f i x) (hs x) where
  supp _ := rfl
  loc x x' hx := by
    have e := map_eq h hS hx
    exact Gate.ext rfl (congrArg gprod e) (congrArg ginv e)
  op u := digitNorm_gprod_le hw l fun i hi => (h i hi).op u
  inv u := digitNorm_ginv_le hw l fun i hi => (h i hi).inv u

/-- The product of a list as a gate on the union of the supports. -/
theorem ofList (hw : ∀ j, 1 ≤ w j) (h : ∀ i ∈ l, FamCost w (T i) (c i) (f i)) :
    FamCost w (suppUnion T l) (fun u => (l.map fun i => c i u).sum)
      fun x => Gate.ofList (l.map fun i => f i x) where
  supp x := by
    change suppUnion Gate.supp (l.map fun i => f i x) = _
    rw [suppUnion_map, suppUnion, suppUnion, List.map_congr_left fun i hi => (h i hi).supp x]
  loc x x' hx := by rw [map_eq h (fun i hi => subset_suppUnion hi) hx]
  op u := digitNorm_gprod_le hw l fun i hi => (h i hi).op u
  inv u := digitNorm_ginv_le hw l fun i hi => (h i hi).inv u

/-- **Conjugation.** Only the gates in the cone of the support matter. Their positions do not depend on the
input. -/
theorem conj (hw : ∀ j, 1 ≤ w j) (h : ∀ i ∈ l, FamCost w (T i) (c i) (f i)) (hg : FamCost w S κ g) :
    FamCost w (S ∪ suppUnion T (reached T (fun _ => False) l S))
      (fun u => κ u + 2 * ((reached T (fun _ => False) l S).map fun i => c i u).sum)
      fun x => Gate.conj (l.map fun i => f i x) (g x) := by
  classical
  set m := reached T (fun _ => False) l S with hm
  have hml : ∀ i ∈ m, i ∈ l := fun i hi => (reached_sublist T _ l S).subset hi
  have hr (x) : hit (l.map fun i => f i x) (g x).supp = m.map fun i => f i x := by
    rw [hit_map, hg.supp, reached_congr (S' := T) (D' := fun _ => False) (fun i hi => (h i hi).supp x)
      fun _ _ => Iff.rfl]
  have hop (x) : (Gate.conj (l.map fun i => f i x) (g x)).op =
      ginv (m.map fun i => f i x) * (g x).op * gprod (m.map fun i => f i x) := by
    rw [Gate.conj_op, conj_eq_hit _ (g x).supp_op, hr]
  have hinv (x) : (Gate.conj (l.map fun i => f i x) (g x)).inv =
      ginv (m.map fun i => f i x) * (g x).inv * gprod (m.map fun i => f i x) := by
    rw [Gate.conj_inv, conj_eq_hit _ (g x).supp_inv, hr]
  have hsupp (x) : (Gate.conj (l.map fun i => f i x) (g x)).supp = S ∪ suppUnion T m := by
    rw [Gate.conj_supp, cone_eq_union, hr, hg.supp, suppUnion_map, suppUnion, suppUnion,
      List.map_congr_left fun i hi => (h i (hml i hi)).supp x]
  have h1 (u) := digitNorm_gprod_le hw m fun i hi => (h i (hml i hi)).op u
  have h2 (u) := digitNorm_ginv_le hw m fun i hi => (h i (hml i hi)).inv u
  have key {A B C : (𝒳.J → Bool) → Op (Site L) q} {a b : ℝ} (hA : digitNorm w A ≤ Real.exp a)
      (hB : digitNorm w B ≤ Real.exp b) (hC : digitNorm w C ≤ Real.exp a) :
      digitNorm w (fun y => A y * B y * C y) ≤ Real.exp (b + 2 * a) := by
    refine (digitNorm_mul_le hw (fun y => A y * B y) C).trans ?_
    have h3 := (digitNorm_mul_le hw A B).trans
      (mul_le_mul hA hB (digitNorm_nonneg hw) (Real.exp_pos _).le)
    calc _ ≤ Real.exp a * Real.exp b * Real.exp a :=
          mul_le_mul h3 hC (digitNorm_nonneg hw) (by positivity)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  refine ⟨hsupp, fun x x' hx => ?_, fun u => ?_, fun u => ?_⟩
  · have e : (m.map fun i => f i x) = m.map fun i => f i x' :=
      map_eq (fun i hi => h i (hml i hi)) (fun i hi => (subset_suppUnion hi).trans subset_union_right) hx
    have e' : g x = g x' := hg.loc x x' (hx.mono subset_union_left)
    refine Gate.ext ((hsupp x).trans (hsupp x').symm) ?_ ?_
    · rw [hop, hop, e, e']
    · rw [hinv, hinv, e, e']
  · simp only [hop]
    exact key (h2 u) (hg.op u) (h1 u)
  · simp only [hinv]
    exact key (h2 u) (hg.inv u) (h1 u)

/-- Conjugation in the other direction. -/
theorem push (hw : ∀ j, 1 ≤ w j) (h : ∀ i ∈ l, FamCost w (T i) (c i) (f i)) (hg : FamCost w S κ g) :
    FamCost w (S ∪ suppUnion T (reached T (fun _ => False) l.reverse S))
      (fun u => κ u + 2 * ((reached T (fun _ => False) l.reverse S).map fun i => c i u).sum)
      fun x => Gate.push (l.map fun i => f i x) (g x) := by
  have h1 := conj hw (l := l.reverse) (f := fun i x => (f i x).symm)
    (fun i hi => (h i (List.mem_reverse.mp hi)).symm) hg
  have e : (fun x => Gate.push (l.map fun i => f i x) (g x)) =
      fun x => Gate.conj (l.reverse.map fun i => (f i x).symm) (g x) := funext fun x => by
    rw [Gate.push_eq_conj, ← List.map_reverse, List.map_map]
    rfl
  rw [e]
  exact h1

end FamCost
end Families

end ThermalFamilies

/-! ### The terms of a Hamiltonian that depends on the input -/

/-- **The low digits change the Hamiltonian little**, for the weights `w`: the low part of every term has
digit norm at most `η`. -/
def InputHam.LowLE {L : ℕ} [NeZero L] {𝒳 : Bits L} {q r₀ : ℕ} {b ε : ℝ} (Hf : InputHam 𝒳 q r₀ b ε)
    (w : 𝒳.J → ℝ)
    (η : ℝ) : Prop :=
  ∀ Z u, digitNorm w (fun y => (Hf.H (u, y)).term Z - (Hf.H (u, fun _ => false)).term Z) ≤ η

namespace ThermalFamilies
open GateBlocks (setsAt)

section Terms
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q r₀ : ℕ} {b ε η : ℝ} {Hf : InputHam 𝒳 q r₀ b ε} {w : 𝒳.J → ℝ}

theorem low_nonneg (hw : ∀ j, 1 ≤ w j) (h : Hf.LowLE w η) : 0 ≤ η :=
  (digitNorm_nonneg hw).trans (h ∅ fun _ => false)

theorem digitNorm_term_le (hw : ∀ j, 1 ≤ w j) (h : Hf.LowLE w η) (Z : Finset (Site L)) (u : 𝒳.I → Bool) :
    digitNorm w (fun y => (Hf.H (u, y)).term Z) ≤ ‖(Hf.H (u, fun _ => false)).term Z‖ + η := by
  have h1 := digitNorm_add_le hw (fun y => (Hf.H (u, y)).term Z - (Hf.H (u, fun _ => false)).term Z)
    fun _ => (Hf.H (u, fun _ => false)).term Z
  simp only [sub_add_cancel] at h1
  rw [digitNorm_const] at h1
  linarith [h Z u]

/-- Only the terms with small supports count. -/
theorem digitNorm_low_eq_zero {Z : Finset (Site L)} (hZ : ¬(Z.Nonempty ∧ DiamLE Z r₀)) (u : 𝒳.I → Bool) :
    digitNorm w (fun y => (Hf.H (u, y)).term Z - (Hf.H (u, fun _ => false)).term Z) = 0 := by
  have h0 (x) : (Hf.H x).term Z = 0 := by
    by_cases h1 : Z.Nonempty
    · exact term_eq_of_not_diamLE fun h2 => hZ ⟨h1, h2⟩
    · rw [not_nonempty_iff_eq_empty.mp h1, Hf.empty]
  simp only [h0, sub_zero]
  rw [digitNorm_const, norm_zero]

/-- The low part of a sum of terms in a set `W`. -/
theorem digitNorm_low_sum_le (hw : ∀ j, 1 ≤ w j) (h : Hf.LowLE w η) {W : Finset (Site L)}
    {F : Finset (Finset (Site L))} (hF : ∀ Y ∈ F, Y ⊆ W) (u : 𝒳.I → Bool) :
    digitNorm w (fun y => ∑ Y ∈ F, (Hf.H (u, y)).term Y - ∑ Y ∈ F, (Hf.H (u, fun _ => false)).term Y) ≤
      (#W * setsAt r₀ : ℕ) * η := by
  classical
  have h0 := low_nonneg hw h
  simp only [← Finset.sum_sub_distrib]
  refine (digitNorm_sum_le hw F fun Y y => (Hf.H (u, y)).term Y - (Hf.H (u, fun _ => false)).term Y).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not F fun Y => Y.Nonempty ∧ DiamLE Y r₀,
    Finset.sum_eq_zero fun Y hY => digitNorm_low_eq_zero (mem_filter.mp hY).2 u, add_zero]
  refine (sum_le_card_nsmul _ _ η fun Y _ => h Y u).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (GateBlocks.card_terms_le (r₀ := r₀) fun Y hY => ?_)) h0
  obtain ⟨h1, h2, h3⟩ := mem_filter.mp hY
  exact ⟨h2, h3, hF Y h1 (Scales.anchor_mem h2)⟩

/-- The digit norm of a sum of terms over nonempty sets with anchors in `W`. -/
theorem agree_terms {S : Finset (Site L)} {x x' : 𝒳.Cfg} (hx : 𝒳.AgreeOn S x x') :
    ∀ Y ⊆ S, (Hf.H x).term Y = (Hf.H x').term Y := fun Y hY => Hf.loc Y x x' (hx.mono hY)

end Terms

/-! ### The steps of the restoration -/

section Steps
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q r₀ : ℕ} [NeZero q] {b ε η : ℝ} {Hf : InputHam 𝒳 q r₀ b ε}
  {w : 𝒳.J → ℝ} (G : Scales L r₀) {ν : ℝ → ℂ} (hν : RapidKernel ν)

/-- **One step.** The digit norms are at most `e^(C p)`, where `p` bounds the restored term. -/
theorem famCost_step (hw : ∀ j, 1 ≤ w j) (h : Hf.LowLE w η) (j : ℕ) (Z : Finset (Site L))
    (hη : ((#(G.region j Z) * setsAt r₀ : ℕ) + 1) * η ≤ 1 / 5) :
    FamCost w (G.region j Z) (fun u => flowConst * (‖(Hf.H (u, fun _ => false)).term Z‖ + η))
      fun x => G.stepGate (Hf.H x) hν j Z := by
  have hK (u y) : (G.ham (Hf.H (u, y)) j Z).IsHermitian := G.ham_isHermitian _ j Z
  have hP (u y) : ((Hf.H (u, y)).term Z).IsHermitian := (Hf.H (u, y)).hermitian Z
  have hκ (u) : digitNorm w (fun y => G.ham (Hf.H (u, y)) j Z - G.ham (Hf.H (u, fun _ => false)) j Z) +
      digitNorm w (fun y => (Hf.H (u, y)).term Z - (Hf.H (u, fun _ => false)).term Z) ≤
        ((#(G.region j Z) * setsAt r₀ : ℕ) + 1) * η := by
    rw [add_mul, one_mul]
    exact add_le_add (digitNorm_low_sum_le hw h (fun Y hY => (mem_filter.mp hY).2) u) (h Z u)
  have hgen (u) {s : ℝ} (hs : |s| ≤ |(1 : ℝ)|) : digitNorm w (fun y => G.gen (Hf.H (u, y)) ν j Z s) ≤
      flowConst * (‖(Hf.H (u, fun _ => false)).term Z‖ + η) :=
    digitNorm_stepGen_low_le hw hν (hK u) (hP u) hη (hκ u) (digitNorm_term_le hw h Z u) (by simpa using hs)
  have hM (u) : 0 ≤ flowConst * (‖(Hf.H (u, fun _ => false)).term Z‖ + η) :=
    mul_nonneg flowConst_nonneg (add_nonneg (norm_nonneg _) (low_nonneg hw h))
  refine ⟨fun _ => rfl, fun x x' hx => stepGate_congr G hν (agree_terms hx), fun u => ?_, fun u => ?_⟩
  · have h1 := digitNorm_prop_le hw (A := fun y => G.gen (Hf.H (u, y)) ν j Z) (t := 1)
      (fun y => G.continuous_gen _ hν j Z) (hM u) fun s hs => hgen u hs
    rwa [abs_one, mul_one] at h1
  · have h1 := digitNorm_propInv_le hw (A := fun y => G.gen (Hf.H (u, y)) ν j Z) (t := 1)
      (fun y => G.continuous_gen _ hν j Z) (hM u) fun s hs => hgen u hs
    rwa [abs_one, mul_one] at h1

end Steps

end ThermalFamilies

/-! ### The corrections -/

namespace ThermalFamilies
open GateBlocks (setsAt coneCount blockCount)
open Restoration (after blockGate blockLayers)

section Corrections
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q r₀ : ℕ} [NeZero q] {b ε η : ℝ} {Hf : InputHam 𝒳 q r₀ b ε}
  {w : 𝒳.J → ℝ} (G : Scales L r₀) {ν : ℝ → ℂ} (hν : RapidKernel ν)

omit [NeZero q] in
/-- A sum of costs over a list of steps. -/
theorem sum_cost_eq (H : Interaction L q r₀ b) (l : List (Finset (Site L))) (η : ℝ) :
    (l.map fun Y => flowConst * (‖H.term Y‖ + η)).sum =
      flowConst * ((l.map fun Y => ‖H.term Y‖).sum + l.length * η) := by
  induction l with
  | nil => simp
  | cons Y l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    ring

/-- A bound for the numbers of terms that occur in one gate at the level `j + 1`. -/
def termCount (j : ℕ) : ℕ := (6 * G.side (j + 1) + 1) ^ 2 * setsAt r₀ + coneCount r₀ G.M (G.len j) + 1

/-- **One correction.** -/
theorem famCost_corr (hw : ∀ j, 1 ≤ w j) (h : Hf.LowLE w η) {j : ℕ} (hj : j + 1 ≤ G.p)
    (hη : termCount G j * η ≤ 1 / 5) {Z : Finset (Site L)} (hZ : Z ∈ G.late j) :
    ∃ S ⊆ G.zone (j + 1) (G.block (j + 1) Z).2,
      FamCost w S (fun _ => 2 * flowConst * (b + G.nearStrength b j + 1))
        fun x => G.corr (Hf.H x) hν j Z := by
  classical
  have h0 := low_nonneg hw h
  have hzone : ∀ Y ∈ G.late j, G.region j Y ∪ G.region (j + 1) Y ⊆ G.zone (j + 1) (G.block (j + 1) Y).2 :=
    fun Y hY => (subset_thicken _ _).trans (G.thicken_region_subset hj (G.mem_late.mp hY).2)
  have hcount {Y T : Finset (Site L)} (hY : Y ∈ G.late j) (hT : T ⊆ G.region j Y ∪ G.region (j + 1) Y) :
      ((#T * setsAt r₀ : ℕ) + 1) * η ≤ 1 / 5 := by
    refine (mul_le_mul_of_nonneg_right ?_ h0).trans hη
    have h1 : #T ≤ (6 * G.side (j + 1) + 1) ^ 2 := by
      refine (card_le_card (hT.trans (hzone Y hY))).trans ((GateBlocks.card_le_of_diamLE
        (G.zone_diamLE (j + 1) (G.block (j + 1) Y).2)).trans (Nat.pow_le_pow_left (by omega) 2))
    have h2 : #T * setsAt r₀ + 1 ≤ termCount G j := by
      have := Nat.mul_le_mul_right (setsAt r₀) h1
      unfold termCount
      omega
    exact_mod_cast h2
  have hstep (Y) (hY : Y ∈ G.late j) := famCost_step G hν hw h j Y (hcount hY subset_union_left)
  have hstep' (Y) (hY : Y ∈ G.late j) := famCost_step G hν hw h (j + 1) Y (hcount hY subset_union_right)
  have hsub : ∀ Y ∈ after (G.late j) Z, Y ∈ G.late j := fun Y hY => (Restoration.after_sublist _ _).subset hY
  have hfam := FamCost.conj hw (fun Y hY => hstep Y (hsub Y hY)) ((hstep Z hZ).symm.mul hw (hstep' Z hZ))
  set m := reached (G.region j) (fun _ => False) (after (G.late j) Z) (G.region j Z ∪ G.region (j + 1) Z)
    with hm
  -- the support does not depend on the input
  have hsupp (x) : (G.corr (Hf.H x) hν j Z).supp =
      G.region j Z ∪ G.region (j + 1) Z ∪ suppUnion (G.region j) m := hfam.supp x
  refine ⟨_, ?_, hfam.mono fun u => ?_⟩
  · rw [← hsupp (fun _ => false, fun _ => false)]
    exact G.corr_supp_subset _ hν hj hZ
  · set H₀ := Hf.H (u, fun _ => false) with hH₀
    have hb := Restoration.strength_nonneg H₀
    have hms : m.Sublist (after (G.late j) Z) := reached_sublist _ _ _ _
    have h1 : ‖H₀.term Z‖ ≤ b := Restoration.norm_term_le H₀
      (G.nonempty_of_lev_pos (G.mem_order.mp (G.mem_late.mp hZ).1).1)
    have h2 : ∀ Y ∈ m, (G.stepGate H₀ hν j Y).supp ⊆ (G.corr H₀ hν j Z).supp := fun Y hY => by
      rw [hsupp, stepGate_supp]
      exact (subset_suppUnion hY).trans subset_union_right
    have h3 := G.sum_cone_le H₀ hν hj hZ hms h2
    have h4 : m.length ≤ coneCount r₀ G.M (G.len j) := by
      refine GateBlocks.length_late_le G hj (G.block (j + 1) Z).2
        (hms.trans (Restoration.after_sublist _ _)) fun Y hY =>
          G.corr_supp_subset H₀ hν hj hZ (h2 Y hY ?_)
      rw [stepGate_supp, G.region_of_lt (G.mem_late.mp (hsub Y (hms.subset hY))).2, Scales.mem_ball,
        Site.dist_self]
      exact Nat.zero_le _
    have h5 : ((coneCount r₀ G.M (G.len j) : ℕ) + 1) * η ≤ 1 / 5 := by
      refine (mul_le_mul_of_nonneg_right ?_ h0).trans hη
      have h6 : coneCount r₀ G.M (G.len j) + 1 ≤ termCount G j := by unfold termCount; omega
      exact_mod_cast h6
    have h7 : (m.length : ℝ) * η ≤ coneCount r₀ G.M (G.len j) * η :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h4) h0
    rw [sum_cost_eq, ← mul_add]
    have h8 : ‖H₀.term Z‖ + η + (‖H₀.term Z‖ + η) + 2 * ((m.map fun Y => ‖H₀.term Y‖).sum + m.length * η) ≤
        2 * (b + G.nearStrength b j + 1) := by linarith
    calc _ = flowConst * (‖H₀.term Z‖ + η + (‖H₀.term Z‖ + η) +
          2 * ((m.map fun Y => ‖H₀.term Y‖).sum + m.length * η)) := by ring
      _ ≤ flowConst * (2 * (b + G.nearStrength b j + 1)) := mul_le_mul_of_nonneg_left h8 flowConst_nonneg
      _ = _ := by ring

/-- **The corrections of one block.** -/
theorem famCost_corrBlock (hw : ∀ j, 1 ≤ w j) (h : Hf.LowLE w η) {j : ℕ} (hj : j + 1 ≤ G.p)
    (hη : termCount G j * η ≤ 1 / 5) (k : ℕ × (ℕ × ℕ)) :
    FamCost w (G.zone (j + 1) k.2)
      (fun _ => blockCount r₀ G.M (G.len j) * (2 * flowConst * (b + G.nearStrength b j + 1)))
      fun x => blockGate (G.late j) (G.corr (Hf.H x) hν j) (G.block (j + 1)) (fun b => G.zone (j + 1) b.2)
        (fun _ hZ => G.corr_supp_subset (Hf.H x) hν hj hZ) k := by
  classical
  have hlate : ∀ Z ∈ (G.late j).filter fun Z => decide (G.block (j + 1) Z = k), Z ∈ G.late j :=
    fun Z hZ => (List.mem_filter.mp hZ).1
  choose! S hS hfam using fun Z (hZ : Z ∈ G.late j) => famCost_corr G hν hw h hj hη hZ
  have hb := Restoration.strength_nonneg (Hf.H (fun _ => false, fun _ => false))
  have hK : 0 ≤ 2 * flowConst * (b + G.nearStrength b j + 1) := by
    have h1 : 0 ≤ G.nearStrength b j := mul_nonneg (Nat.cast_nonneg _) hb
    have := flowConst_nonneg
    positivity
  refine (FamCost.group (S := G.zone (j + 1) k.2) hw (fun Z hZ => hfam Z (hlate Z hZ)) (fun Z hZ => ?_)
    fun x g hg => ?_).mono fun u => ?_
  · have h1 := hS Z (hlate Z hZ)
    rwa [of_decide_eq_true (List.mem_filter.mp hZ).2] at h1
  · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hg
    have h1 := G.corr_supp_subset (Hf.H x) hν hj (hlate Z hZ)
    rwa [of_decide_eq_true (List.mem_filter.mp hZ).2] at h1
  · rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (GateBlocks.length_block_le G hj k)) hK

end Corrections

end ThermalFamilies

/-! ### The gates at the cell size -/

namespace ThermalFamilies
open GateBlocks (setsAt)
open Restoration (blockGate rootGate)

section Cells
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q r₀ : ℕ} [NeZero q] {b ε η : ℝ} {Hf : InputHam 𝒳 q r₀ b ε}
  {w : 𝒳.J → ℝ} (G : Scales L r₀) {ν : ℝ → ℂ} (hν : RapidKernel ν)

/-- A bound for the number of terms that occur in one gate at the level zero. -/
def cellCount : ℕ := (6 * G.side 0 + 1) ^ 2 * setsAt r₀ + 1

theorem card_tile_mul_le (k : ℕ × ℕ) : #(tile L (G.num 0) k) * setsAt r₀ ≤ cellCount G := by
  have h0 : L / G.num 0 + 1 ≤ 6 * G.side 0 + 1 := by change G.side 0 + 1 ≤ _; omega
  have h1 := (card_tile_le (G.num_pos 0) k).trans (Nat.pow_le_pow_left h0 2)
  have h2 := Nat.mul_le_mul_right (setsAt r₀) h1
  unfold cellCount
  omega

/-- **The steps of one cell.** -/
theorem famCost_firstBlock (hw : ∀ j, 1 ≤ w j) (h : Hf.LowLE w η) (hη : cellCount G * η ≤ 1 / 5)
    (k : ℕ × (ℕ × ℕ)) :
    FamCost w (G.zone 0 k.2) (fun _ => flowConst * (((G.side 0 + 1) ^ 2 : ℕ) * b + 1))
      fun x => blockGate G.order (G.stepGate (Hf.H x) hν 0) (G.block 0) (fun b => G.zone 0 b.2)
        (fun _ _ => G.region_subset_zone (Nat.zero_le _) (Nat.zero_le _)) k := by
  classical
  have h0 := low_nonneg hw h
  have hreg (Z) : G.region 0 Z ⊆ G.zone 0 (G.block 0 Z).2 :=
    G.region_subset_zone (Nat.zero_le _) (Nat.zero_le _)
  have hcount (Z) : ((#(G.region 0 Z) * setsAt r₀ : ℕ) + 1) * η ≤ 1 / 5 := by
    refine (mul_le_mul_of_nonneg_right ?_ h0).trans hη
    have h1 : #(G.region 0 Z) ≤ (6 * G.side 0 + 1) ^ 2 := (card_le_card (hreg Z)).trans
      ((GateBlocks.card_le_of_diamLE (G.zone_diamLE 0 (G.block 0 Z).2)).trans
        (Nat.pow_le_pow_left (by omega) 2))
    have h2 : #(G.region 0 Z) * setsAt r₀ + 1 ≤ cellCount G := by
      have := Nat.mul_le_mul_right (setsAt r₀) h1
      unfold cellCount
      omega
    exact_mod_cast h2
  have hsub {Z} (hZ : Z ∈ G.order.filter fun Z => decide (G.block 0 Z = k)) :
      G.region 0 Z ⊆ G.zone 0 k.2 := by
    have h1 := hreg Z
    rwa [of_decide_eq_true (List.mem_filter.mp hZ).2] at h1
  refine (FamCost.group (S := G.zone 0 k.2) hw (fun Z _ => famCost_step G hν hw h 0 Z (hcount Z))
    (fun Z hZ => hsub hZ) fun x g hg => ?_).mono fun u => ?_
  · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hg
    exact hsub hZ
  · rw [sum_cost_eq]
    refine mul_le_mul_of_nonneg_left (add_le_add (G.sum_block_le _ (List.Sublist.refl _) k) ?_)
      flowConst_nonneg
    have h1 : (G.order.filter fun Z => decide (G.block 0 Z = k)).length ≤ cellCount G := by
      rw [← List.toFinset_card_of_nodup (G.nodup_order.filter _)]
      refine (GateBlocks.card_terms_le (r₀ := r₀) (W := tile L (G.num 0) k.2) fun Y hY => ?_).trans
        (card_tile_mul_le G k.2)
      obtain ⟨h1, h2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hY)
      obtain ⟨h3, h4⟩ := G.mem_order.mp h1
      exact ⟨G.nonempty_of_lev_pos h3, h4, mem_tile.mpr (congrArg Prod.snd (of_decide_eq_true h2))⟩
    have h2 := (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr h1) h0).trans hη
    linarith

/-- Roots of local Gibbs operators. -/
theorem famCost_root (hw : ∀ j, 1 ≤ w j) {S : Finset (Site L)} {K : 𝒳.Cfg → Op (Site L) q}
    (hK : ∀ x, SupportedOn S (K x)) (hloc : ∀ x x', 𝒳.AgreeOn S x x' → K x = K x') {c : ℝ}
    (hc : ∀ u, digitNorm w (fun y => K (u, y)) ≤ c) :
    FamCost w S (fun _ => c) fun x => rootGate S (K x) (hK x) := by
  have key (z : ℂ) (hz : ‖z‖ ≤ 1) (u) :
      digitNorm w (fun y => NormedSpace.exp (z • K (u, y))) ≤ Real.exp c := by
    refine (digitNorm_exp_le hw _).trans (Real.exp_le_exp.mpr ?_)
    rw [digitNorm_smul]
    exact (mul_le_of_le_one_left (digitNorm_nonneg hw) hz).trans (hc u)
  exact ⟨fun _ => rfl, fun x x' hx => rootGate_congr _ _ (hloc x x' hx), key _ (by norm_num),
    key _ (by norm_num)⟩

/-- **The root of one cell.** -/
theorem famCost_cell (hw : ∀ j, 1 ≤ w j) (h : Hf.LowLE w η) (hη : cellCount G * η ≤ 1 / 5) (k : ℕ × ℕ) :
    FamCost w (tile L (G.num 0) k) (fun _ => ((G.side 0 + 1) ^ 2 : ℕ) * b + 1)
      fun x => rootGate (tile L (G.num 0) k) (G.cellSum (Hf.H x) k) (G.supportedOn_cellSum (Hf.H x) k) := by
  classical
  have h0 := low_nonneg hw h
  refine famCost_root hw _ (fun x x' hx => cellSum_congr G (agree_terms hx)) fun u => ?_
  have hsub : ∀ Y ∈ G.cellTerms k, Y ⊆ tile L (G.num 0) k := fun Y hY x hx => by
    obtain ⟨h₁, -, h₂⟩ := mem_filter.mp hY
    rw [mem_tile]
    exact (G.idx_eq_anchor (G.mem_internal.mp h₁).le hx).trans h₂
  have h1 := digitNorm_low_sum_le hw h hsub u
  have h2 := digitNorm_add_le hw (fun y => G.cellSum (Hf.H (u, y)) k - G.cellSum (Hf.H (u, fun _ => false)) k)
    fun _ => G.cellSum (Hf.H (u, fun _ => false)) k
  simp only [sub_add_cancel] at h2
  rw [digitNorm_const] at h2
  have h3 := G.norm_cellSum_le (Hf.H (u, fun _ => false)) k
  rw [← Nat.cast_pow] at h3
  have h4 := (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (card_tile_mul_le G k)) h0).trans hη
  have h5 : digitNorm w
      (fun y => G.cellSum (Hf.H (u, y)) k - G.cellSum (Hf.H (u, fun _ => false)) k) ≤ _ := h1
  linarith

/-- The scalar gate is trivial. -/
theorem famCost_scalar (hw : ∀ j, 1 ≤ w j) :
    FamCost w ∅ (fun _ => 0) fun x => rootGate ∅ ((Hf.H x).term ∅) ((Hf.H x).support ∅) := by
  refine famCost_root hw _ (fun x x' _ => by rw [Hf.empty, Hf.empty]) fun u => ?_
  simp only [Hf.empty]
  rw [digitNorm_const, norm_zero]

end Cells

/-! ### From costs to families -/

section Convert
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q : ℕ} {w : 𝒳.J → ℝ} {θ : ℝ}

omit [NeZero L] in
theorem one_le_weight (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hw : ∀ j, 𝒳.R j ≤ θ * w j) (j : 𝒳.J) :
    1 ≤ w j ∧ 𝒳.R j ≤ w j := by
  have h1 := 𝒳.one_le_R j
  have h2 := hw j
  have h3 : 0 ≤ w j := by
    by_contra h4
    have := mul_nonpos_of_nonneg_of_nonpos hθ0 (not_le.mp h4).le
    linarith
  have h4 := mul_le_of_le_one_left h3 hθ1
  exact ⟨by linarith, by linarith⟩

/-- **From costs to families of gates.** The larger weights `w` make the low parts small. -/
theorem FamCost.exists_gateFam (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hw : ∀ j, 𝒳.R j ≤ θ * w j)
    {S : Finset (Site L)} {c c' : ℝ} {g : 𝒳.Cfg → Gate (Site L) q} (h : FamCost w S (fun _ => c) g)
    {d : ℕ} (hd : DiamLE S d) (hc : c ≤ c') :
    ∃ F : GateFam 𝒳 id q d (Real.exp c') (θ * Real.exp c'), F.sites = S ∧ ∀ x, F.gate x = g x := by
  have h1 (j) := (one_le_weight hθ0 hθ1 hw j).1
  have h2 (j) := (one_le_weight hθ0 hθ1 hw j).2
  have hR (j) : 0 ≤ 𝒳.R j := zero_le_one.trans (𝒳.one_le_R j)
  have h' := h.mono fun _ => hc
  exact ⟨{ gate := g
           sites := S
           diam := hd
           supp := fun x a ha => mem_spinsAt.mpr (h.supp x ▸ ha)
           loc := h.loc
           digits_op := fun u => (digitNorm_mono hR h2 _).trans (h'.op u)
           digits_inv := fun u => (digitNorm_mono hR h2 _).trans (h'.inv u)
           low_op := fun u => (digitNorm_low_le hθ0 hθ1 hR (fun j => zero_le_one.trans (h1 j)) hw _).trans
             (mul_le_mul_of_nonneg_left (h'.op u) hθ0)
           low_inv := fun u => (digitNorm_low_le hθ0 hθ1 hR (fun j => zero_le_one.trans (h1 j)) hw _).trans
             (mul_le_mul_of_nonneg_left (h'.inv u) hθ0) }, rfl, fun _ => rfl⟩

end Convert

end ThermalFamilies

/-! ### Lists of families -/

section Lists
variable {L : ℕ} {𝒳 : Bits L} {W : Type*} [Fintype W] [DecidableEq W] {pos : W → Site L} {q d : ℕ} {A ε : ℝ}

/-- The gates of all layers at one input. -/
def layersAt (Fs : List (List (GateFam 𝒳 pos q d A ε))) (x : 𝒳.Cfg) : List (List (Gate W q)) :=
  Fs.map fun l => gatesAt l x

theorem layersAt_append (Fs Fs' : List (List (GateFam 𝒳 pos q d A ε))) (x : 𝒳.Cfg) :
    layersAt (Fs ++ Fs') x = layersAt Fs x ++ layersAt Fs' x := List.map_append

/-- The adjoint family. -/
def GateFam.adj (g : GateFam 𝒳 pos q d A ε) : GateFam 𝒳 pos q d A ε where
  gate x := (g.gate x).adj
  sites := g.sites
  diam := g.diam
  supp := g.supp
  loc x x' h := by rw [g.loc x x' h]
  digits_op u := (digitNorm_conjTranspose 𝒳.R fun y => (g.gate (u, y)).op).le.trans (g.digits_op u)
  digits_inv u := (digitNorm_conjTranspose 𝒳.R fun y => (g.gate (u, y)).inv).le.trans (g.digits_inv u)
  low_op u := by
    have h := digitNorm_conjTranspose 𝒳.R fun y => (g.gate (u, y)).op - (g.gate (u, fun _ => false)).op
    simp only [conjTranspose_sub] at h
    exact h.le.trans (g.low_op u)
  low_inv u := by
    have h := digitNorm_conjTranspose 𝒳.R fun y => (g.gate (u, y)).inv - (g.gate (u, fun _ => false)).inv
    simp only [conjTranspose_sub] at h
    exact h.le.trans (g.low_inv u)

/-- The adjoint families in the opposite order, layer by layer. -/
def adjFams (Fs : List (List (GateFam 𝒳 pos q d A ε))) : List (List (GateFam 𝒳 pos q d A ε)) :=
  (Fs.map fun l => (l.map GateFam.adj).reverse).reverse

theorem layersAt_adjFams (Fs : List (List (GateFam 𝒳 pos q d A ε))) (x : 𝒳.Cfg) :
    layersAt (adjFams Fs) x = Restoration.adjLayers (layersAt Fs x) := by
  rw [layersAt, adjFams, Restoration.adjLayers, layersAt, List.map_reverse, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp, gatesAt, List.map_reverse, List.map_map]
  rfl

/-- If the sets of sites in one layer are disjoint, then every site lies in at most one of them. -/
theorem overlap_le_one {l : List (GateFam 𝒳 pos q d A ε)}
    (h : l.Pairwise fun g g' => Disjoint g.sites g'.sites) (y : Site L) :
    (l.filter fun g => y ∈ g.sites).length ≤ 1 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons g l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    by_cases hy : y ∈ g.sites
    · have h3 : (l.filter fun g => y ∈ g.sites) = [] := List.filter_eq_nil_iff.mpr fun g' hg' => by
        simpa using disjoint_left.mp (h1 g' hg') hy
      rw [List.filter_cons_of_pos (by simpa using hy), h3]
      exact le_rfl
    · rw [List.filter_cons_of_neg (by simpa using hy)]
      exact ih h2

end Lists

/-- Families whose sets of sites are the supports of their gates. -/
theorem ThermalFamilies.overlap_of_exact {L : ℕ} [NeZero L] {𝒳 : Bits L} {q d : ℕ} {A ε : ℝ}
    {Fs : List (List (GateFam 𝒳 id q d A ε))} {T : 𝒳.Cfg → List (List (Gate (Site L) q))}
    (hFs : ∀ x, layersAt Fs x = T x) (hT : ∀ x, ∀ l ∈ T x, DisjointLayer l)
    (hex : ∀ l ∈ Fs, ∀ g ∈ l, ∀ x, (g.gate x).supp = g.sites) :
    ∀ l ∈ Fs, ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ 1 := by
  intro l hl
  set x₀ : 𝒳.Cfg := (fun _ => false, fun _ => false)
  have h1 : DisjointLayer (gatesAt l x₀) := hT x₀ _ (by rw [← hFs]; exact List.mem_map.mpr ⟨l, hl, rfl⟩)
  refine overlap_le_one ((List.pairwise_map.mp h1).imp_of_mem fun {g g'} hg hg' h2 => ?_)
  rwa [hex l hl g hg, hex l hl g' hg'] at h2

theorem ThermalFamilies.exact_adjFams {L : ℕ} [NeZero L] {𝒳 : Bits L} {q d : ℕ} {A ε : ℝ}
    {Fs : List (List (GateFam 𝒳 id q d A ε))} (hex : ∀ l ∈ Fs, ∀ g ∈ l, ∀ x, (g.gate x).supp = g.sites) :
    ∀ l ∈ adjFams Fs, ∀ g ∈ l, ∀ x, (g.gate x).supp = g.sites := by
  intro l hl g hg
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
  exact hex l' hl' g' hg'

/-! ### The families of the thermal gates -/

namespace ThermalFamilies
open GateBlocks (setsAt coneCount blockCount)
open Restoration (after blockGate blocksAt blockLayers rootGate)

section Build
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q : ℕ}

/-- Layers of blocks as families. -/
theorem exists_blockFams {ι κ : Type*} [DecidableEq κ] {l : List ι} {g : 𝒳.Cfg → ι → Gate (Site L) q}
    {β : ι → κ} {Wₛ : κ → Finset (Site L)} (hW : ∀ x, ∀ i ∈ l, (g x i).supp ⊆ Wₛ (β i)) (f : κ → ℕ) (N : ℕ)
    {d : ℕ} {A ε : ℝ}
    (h : ∀ k, ∃ F : GateFam 𝒳 id q d A ε,
      F.sites = Wₛ k ∧ ∀ x, F.gate x = blockGate l (g x) β Wₛ (hW x) k) :
    ∃ Fs : List (List (GateFam 𝒳 id q d A ε)), (∀ x, layersAt Fs x = blockLayers l (g x) β Wₛ (hW x) f N) ∧
      ∀ l ∈ Fs, ∀ g ∈ l, ∀ x, (g.gate x).supp = g.sites := by
  choose F hF' hF using h
  refine ⟨(List.range N).map fun a => (blocksAt l β f a).map F, fun x => ?_, fun l' hl' g' hg' x => ?_⟩
  · rw [layersAt, blockLayers, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp, gatesAt, List.map_map]
    exact List.map_congr_left fun k _ => hF k x
  · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hg'
    rw [hF, hF']
    rfl

end Build

/-- The constants for the families of thermal gates. -/
def lengthConst (r₀ M : ℕ) : ℝ := 2 * flowConst * (setsAt r₀ * M ^ 4 * (1 + 576 * r₀ * M ^ 5)) +
  5 * (49 * setsAt r₀ + 576 * r₀ * M ^ 5 * setsAt r₀ + 1)

theorem lengthConst_nonneg (r₀ M : ℕ) : 0 ≤ lengthConst r₀ M := by
  have := flowConst_nonneg
  unfold lengthConst; positivity

section Sizes
variable {L r₀ : ℕ} (G : Scales L r₀)

theorem one_le_side (j : ℕ) : (1 : ℝ) ≤ G.side j := by exact_mod_cast G.side_pos j

theorem len_le_side_succ {j : ℕ} (hj : j + 1 ≤ G.p) : (G.len j : ℝ) ≤ G.side (j + 1) := by
  exact_mod_cast (G.len_mono (Nat.le_succ j)).trans (G.len_le_side hj)

theorem termCount_le {j : ℕ} (hj : j + 1 ≤ G.p) :
    5 * (termCount G j : ℝ) ≤ lengthConst r₀ G.M * (G.side (j + 1) : ℝ) ^ 2 := by
  have h1 := one_le_side G (j + 1)
  have h2 := len_le_side_succ G hj
  set σ : ℝ := (G.side (j + 1) : ℝ) with hσ
  have h3 : (6 * σ + 1) ^ 2 ≤ 49 * σ ^ 2 := by nlinarith
  have h4 : σ ≤ σ ^ 2 := by nlinarith
  have h5 : (1 : ℝ) ≤ σ ^ 2 := by nlinarith
  have hf := flowConst_nonneg
  have e : (termCount G j : ℝ) =
      (6 * σ + 1) ^ 2 * setsAt r₀ + setsAt r₀ * (576 * r₀ * G.M ^ 5 * G.len j) + 1 := by
    rw [termCount, coneCount]; push_cast; ring
  rw [e]
  calc 5 * ((6 * σ + 1) ^ 2 * setsAt r₀ + setsAt r₀ * (576 * r₀ * (G.M : ℝ) ^ 5 * G.len j) + 1)
      ≤ 5 * (49 * σ ^ 2 * setsAt r₀ + setsAt r₀ * (576 * r₀ * (G.M : ℝ) ^ 5 * σ ^ 2) + σ ^ 2) := by
        have : (G.len j : ℝ) ≤ σ ^ 2 := h2.trans h4
        gcongr
    _ = 5 * (49 * setsAt r₀ + 576 * r₀ * G.M ^ 5 * setsAt r₀ + 1) * σ ^ 2 := by ring
    _ ≤ lengthConst r₀ G.M * σ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        unfold lengthConst
        have : 0 ≤ 2 * flowConst * (setsAt r₀ * (G.M : ℝ) ^ 4 * (1 + 576 * r₀ * G.M ^ 5)) := by positivity
        linarith

theorem corrCost_le {b : ℝ} (hb : 0 ≤ b) {j : ℕ} (hj : j + 1 ≤ G.p) :
    blockCount r₀ G.M (G.len j) * (2 * flowConst * (b + G.nearStrength b j + 1)) ≤
      lengthConst r₀ G.M * (1 + b) * (G.side (j + 1) : ℝ) ^ 3 := by
  have h1 := one_le_side G (j + 1)
  have h2 := len_le_side_succ G hj
  have h0 : (0 : ℝ) ≤ G.len j := Nat.cast_nonneg _
  have hn := G.nearStrength_le hb hj
  set σ : ℝ := (G.side (j + 1) : ℝ) with hσ
  have hf := flowConst_nonneg
  have h3 : b + G.nearStrength b j + 1 ≤ (1 + 576 * r₀ * G.M ^ 5) * ((1 + b) * σ) := by
    have h4 : (576 * r₀ * G.M ^ 5 : ℝ) * (b * G.len j) ≤ 576 * r₀ * G.M ^ 5 * ((1 + b) * σ) := by
      gcongr
      linarith
    have h5 : b + 1 ≤ (1 + b) * σ := by nlinarith
    linarith
  have e : (blockCount r₀ G.M (G.len j) : ℝ) = setsAt r₀ * (G.M ^ 2 * G.len j) ^ 2 := by
    rw [blockCount]; push_cast; ring
  rw [e]
  calc (setsAt r₀ * ((G.M : ℝ) ^ 2 * G.len j) ^ 2) * (2 * flowConst * (b + G.nearStrength b j + 1))
      ≤ (setsAt r₀ * ((G.M : ℝ) ^ 2 * σ) ^ 2) * (2 * flowConst *
          ((1 + 576 * r₀ * G.M ^ 5) * ((1 + b) * σ))) := by
        have h6 : 0 ≤ b + G.nearStrength b j + 1 := by
          have : 0 ≤ G.nearStrength b j := mul_nonneg (Nat.cast_nonneg _) hb
          linarith
        gcongr
    _ = 2 * flowConst * (setsAt r₀ * G.M ^ 4 * (1 + 576 * r₀ * G.M ^ 5)) * ((1 + b) * σ ^ 3) := by ring
    _ ≤ lengthConst r₀ G.M * ((1 + b) * σ ^ 3) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        unfold lengthConst
        have : 0 ≤ 5 * (49 * (setsAt r₀ : ℝ) + 576 * r₀ * G.M ^ 5 * setsAt r₀ + 1) := by positivity
        linarith
    _ = _ := by ring

theorem side_zero_le : (G.side 0 : ℝ) + 1 ≤ G.M * G.s := by exact_mod_cast G.side_zero_succ_le

theorem one_le_s : (1 : ℝ) ≤ G.s := by exact_mod_cast G.s_pos

end Sizes

end ThermalFamilies

namespace ThermalFamilies
open GateBlocks (setsAt)

/-- The constant for the families at the cell size. -/
def cellConst (r₀ M : ℕ) : ℝ := (flowConst + 1) * M ^ 2 + 5 * (36 * M ^ 2 * setsAt r₀ + 1)

theorem cellConst_nonneg (r₀ M : ℕ) : 0 ≤ cellConst r₀ M := by
  have := flowConst_nonneg
  unfold cellConst; positivity

section Sizes
variable {L r₀ : ℕ} (G : Scales L r₀)

theorem cellCount_le : 5 * (cellCount G : ℝ) ≤ cellConst r₀ G.M * (G.s : ℝ) ^ 2 := by
  have h1 := one_le_s G
  have h2 := side_zero_le G
  have h0 : (0 : ℝ) ≤ G.side 0 := Nat.cast_nonneg _
  have hf := flowConst_nonneg
  have h3 : (6 * (G.side 0 : ℝ) + 1) ^ 2 ≤ (6 * (G.M * G.s)) ^ 2 := by gcongr; linarith
  have h4 : (1 : ℝ) ≤ (G.s : ℝ) ^ 2 := one_le_pow₀ h1
  have e : (cellCount G : ℝ) = (6 * G.side 0 + 1) ^ 2 * setsAt r₀ + 1 := by rw [cellCount]; push_cast; ring
  rw [e]
  calc 5 * ((6 * (G.side 0 : ℝ) + 1) ^ 2 * setsAt r₀ + 1)
      ≤ 5 * ((6 * ((G.M : ℝ) * G.s)) ^ 2 * setsAt r₀ + (G.s : ℝ) ^ 2) := by gcongr
    _ = 5 * (36 * (G.M : ℝ) ^ 2 * setsAt r₀ + 1) * (G.s : ℝ) ^ 2 := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        unfold cellConst
        have : 0 ≤ (flowConst + 1) * (G.M : ℝ) ^ 2 := by positivity
        linarith

theorem cellCost_le {b : ℝ} (hb : 0 ≤ b) : (flowConst + 1) * (((G.side 0 + 1) ^ 2 : ℕ) * b + 1) ≤
    cellConst r₀ G.M * (1 + b) * (G.s : ℝ) ^ 2 := by
  have h1 := one_le_s G
  have h2 := side_zero_le G
  have h0 : (0 : ℝ) ≤ G.side 0 := Nat.cast_nonneg _
  have hf := flowConst_nonneg
  have hM : (1 : ℝ) ≤ G.M := by exact_mod_cast G.M_pos
  have h3 : ((G.side 0 : ℝ) + 1) ^ 2 ≤ (G.M * G.s) ^ 2 := by gcongr
  have h4 : (1 : ℝ) ≤ (G.M * G.s) ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hM h1)
  push_cast
  calc (flowConst + 1) * (((G.side 0 : ℝ) + 1) ^ 2 * b + 1)
      ≤ (flowConst + 1) * ((G.M * G.s) ^ 2 * b + (G.M * G.s) ^ 2) := by gcongr
    _ = (flowConst + 1) * (G.M : ℝ) ^ 2 * ((1 + b) * (G.s : ℝ) ^ 2) := by ring
    _ ≤ cellConst r₀ G.M * ((1 + b) * (G.s : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        unfold cellConst
        have : 0 ≤ 5 * (36 * (G.M : ℝ) ^ 2 * setsAt r₀ + 1) := by positivity
        linarith
    _ = _ := by ring

end Sizes
end ThermalFamilies

/-! ### Main results -/

open ThermalFamilies

section Main
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q r₀ : ℕ} [NeZero q] {b ε η θ : ℝ} (Hf : InputHam 𝒳 q r₀ b ε)
  (G : Scales L r₀) {w : 𝒳.J → ℝ}

omit [NeZero q] in
theorem InputHam.bound_nonneg (Hf : InputHam 𝒳 q r₀ b ε) : 0 ≤ b :=
  Restoration.strength_nonneg (Hf.H (fun _ => false, fun _ => false))

theorem ThermalFamilies.small_of_mul_le {η C n : ℝ} (hη0 : 0 ≤ η) (hn : 5 * n ≤ C) (h : η * C ≤ 1) :
    n * η ≤ 1 / 5 := by
  have := mul_le_mul_of_nonneg_left hn hη0
  linarith

theorem ThermalFamilies.exists_corrFam_exact {ν : ℝ → ℂ} (hν : RapidKernel ν) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hw : ∀ j, 𝒳.R j ≤ θ * w j) (h : Hf.LowLE w η) {j : ℕ} (hj : j + 1 ≤ G.p)
    (hη : η * (lengthConst r₀ G.M * (G.side (j + 1) : ℝ) ^ 2) ≤ 1) :
    ∃ Fs : List (List (GateFam 𝒳 id q (3 * G.side (j + 1))
        (Real.exp (lengthConst r₀ G.M * (1 + b) * (G.side (j + 1) : ℝ) ^ 3))
        (θ * Real.exp (lengthConst r₀ G.M * (1 + b) * (G.side (j + 1) : ℝ) ^ 3)))),
      (∀ x, layersAt Fs x = G.corrLayers (Hf.H x) hν hj) ∧
        ∀ l ∈ Fs, ∀ g ∈ l, ∀ x, (g.gate x).supp = g.sites := by
  have h1 (j) := (one_le_weight hθ0 hθ1 hw j).1
  have h2 := small_of_mul_le (low_nonneg h1 h) (termCount_le G hj) hη
  refine exists_blockFams (l := G.late j) (g := fun x => G.corr (Hf.H x) hν j) (β := G.block (j + 1))
    (Wₛ := fun b => G.zone (j + 1) b.2) (fun x _ hZ => G.corr_supp_subset (Hf.H x) hν hj hZ) _ 256 fun k => ?_
  exact (famCost_corrBlock G hν h1 h hj h2 k).exists_gateFam hθ0 hθ1 hw
    (G.zone_diamLE (j + 1) k.2) (corrCost_le G Hf.bound_nonneg hj)

/-- **The corrections between two comparison levels as families of gates**, for both kernels. In one layer
every site lies in at most one of the sets of sites. -/
theorem exists_corrFam {ν : ℝ → ℂ} (hν : RapidKernel ν) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hw : ∀ j, 𝒳.R j ≤ θ * w j) (h : Hf.LowLE w η) {j : ℕ} (hj : j + 1 ≤ G.p)
    (hη : η * (lengthConst r₀ G.M * (G.side (j + 1) : ℝ) ^ 2) ≤ 1) :
    ∃ Fs : List (List (GateFam 𝒳 id q (3 * G.side (j + 1))
        (Real.exp (lengthConst r₀ G.M * (1 + b) * (G.side (j + 1) : ℝ) ^ 3))
        (θ * Real.exp (lengthConst r₀ G.M * (1 + b) * (G.side (j + 1) : ℝ) ^ 3)))),
      (∀ x, layersAt Fs x = G.corrLayers (Hf.H x) hν hj) ∧
        ∀ l ∈ Fs, ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ 1 := by
  obtain ⟨Fs, hFs, hex⟩ := exists_corrFam_exact Hf G hν hθ0 hθ1 hw h hj hη
  exact ⟨Fs, hFs, overlap_of_exact hFs (fun x l hl => ((G.layered_corrLayers (Hf.H x) hν hj).2 l hl).1) hex⟩

/-- **The gates of `lengthLayers` as families of gates.** Let the low digits change every term by at most `η`
in digit norm, for weights `w` with `R ≤ θ w`. The digit norms of the gates of stage `j` are at most `A = exp
(C (1 + b) σ³)` with `σ = side (j + 1)`, and the low digits change the gates by at most `θ A`. The constant
`C` depends only on the range `r₀` and on `M`. In one layer every site lies in at
most one of the sets of sites. -/
theorem exists_lengthFam (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hw : ∀ j, 𝒳.R j ≤ θ * w j) (h : Hf.LowLE w η) (j : ℕ)
    (hη : η * (lengthConst r₀ G.M * (G.side (j + 1) : ℝ) ^ 2) ≤ 1) :
    ∃ Fs : List (List (GateFam 𝒳 id q (3 * G.side (j + 1))
        (Real.exp (lengthConst r₀ G.M * (1 + b) * (G.side (j + 1) : ℝ) ^ 3))
        (θ * Real.exp (lengthConst r₀ G.M * (1 + b) * (G.side (j + 1) : ℝ) ^ 3)))),
      (∀ x, layersAt Fs x = G.lengthLayers (Hf.H x) j) ∧
        ∀ l ∈ Fs, ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ 1 := by
  by_cases hj : j + 1 ≤ G.p
  · obtain ⟨Fs, hFs, hex⟩ := exists_corrFam_exact Hf G rapid_F hθ0 hθ1 hw h hj hη
    have h1 (x) : layersAt (adjFams Fs) x = G.lengthLayers (Hf.H x) j := by
      rw [layersAt_adjFams, hFs, Scales.lengthLayers, dif_pos hj]
    exact ⟨adjFams Fs, h1, overlap_of_exact h1
      (fun x l hl => ((G.layered_lengthLayers (Hf.H x) j).2 l hl).1) (exact_adjFams hex)⟩
  · exact ⟨[], fun x => by rw [Scales.lengthLayers, dif_neg hj]; rfl, fun _ hl => absurd hl List.not_mem_nil⟩

theorem ThermalFamilies.exists_firstFam_exact {ν : ℝ → ℂ} (hν : RapidKernel ν) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hw : ∀ j, 𝒳.R j ≤ θ * w j) (h : Hf.LowLE w η) (hη : η * (cellConst r₀ G.M * (G.s : ℝ) ^ 2) ≤ 1) :
    ∃ Fs : List (List (GateFam 𝒳 id q (3 * G.side 0) (Real.exp (cellConst r₀ G.M * (1 + b) * (G.s : ℝ) ^ 2))
        (θ * Real.exp (cellConst r₀ G.M * (1 + b) * (G.s : ℝ) ^ 2)))),
      (∀ x, layersAt Fs x = G.firstLayers (Hf.H x) hν) ∧
        ∀ l ∈ Fs, ∀ g ∈ l, ∀ x, (g.gate x).supp = g.sites := by
  have h1 (j) := (one_le_weight hθ0 hθ1 hw j).1
  have h2 := small_of_mul_le (low_nonneg h1 h) (cellCount_le G) hη
  have hb := Hf.bound_nonneg
  refine exists_blockFams (l := G.order) (g := fun x => G.stepGate (Hf.H x) hν 0) (β := G.block 0)
    (Wₛ := fun b => G.zone 0 b.2) (fun x _ _ => G.region_subset_zone (Nat.zero_le _) (Nat.zero_le _)) _
    192 fun k => ?_
  exact (famCost_firstBlock G hν h1 h h2 k).exists_gateFam hθ0 hθ1 hw (G.zone_diamLE 0 k.2)
    (le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (cellCost_le G hb))

/-- **The steps at the cell size as families of gates**, for both kernels. In one layer every site lies in at
most one of the sets of sites. -/
theorem exists_firstFam {ν : ℝ → ℂ} (hν : RapidKernel ν) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hw : ∀ j, 𝒳.R j ≤ θ * w j) (h : Hf.LowLE w η) (hη : η * (cellConst r₀ G.M * (G.s : ℝ) ^ 2) ≤ 1) :
    ∃ Fs : List (List (GateFam 𝒳 id q (3 * G.side 0) (Real.exp (cellConst r₀ G.M * (1 + b) * (G.s : ℝ) ^ 2))
        (θ * Real.exp (cellConst r₀ G.M * (1 + b) * (G.s : ℝ) ^ 2)))),
      (∀ x, layersAt Fs x = G.firstLayers (Hf.H x) hν) ∧
        ∀ l ∈ Fs, ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ 1 := by
  obtain ⟨Fs, hFs, hex⟩ := exists_firstFam_exact Hf G hν hθ0 hθ1 hw h hη
  exact ⟨Fs, hFs, overlap_of_exact hFs (fun x l hl => ((G.layered_firstLayers (Hf.H x) hν).2 l hl).1) hex⟩

/-- **The gates of `initLayers` as families of gates.** In one layer every site lies in at most one of the
sets of sites. -/
theorem exists_initFam (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hw : ∀ j, 𝒳.R j ≤ θ * w j) (h : Hf.LowLE w η)
    (hη : η * (cellConst r₀ G.M * (G.s : ℝ) ^ 2) ≤ 1) :
    ∃ Fs : List (List (GateFam 𝒳 id q (3 * G.side 0) (Real.exp (cellConst r₀ G.M * (1 + b) * (G.s : ℝ) ^ 2))
        (θ * Real.exp (cellConst r₀ G.M * (1 + b) * (G.s : ℝ) ^ 2)))),
      (∀ x, layersAt Fs x = G.initLayers (Hf.H x)) ∧
        ∀ l ∈ Fs, ∀ y, (l.filter fun g => y ∈ g.sites).length ≤ 1 := by
  have h1 (j) := (one_le_weight hθ0 hθ1 hw j).1
  have h2 := small_of_mul_le (low_nonneg h1 h) (cellCount_le G) hη
  have hb := Hf.bound_nonneg
  have hf := flowConst_nonneg
  have h3 := cellCost_le G hb
  have h4 : (0 : ℝ) ≤ ((G.side 0 + 1) ^ 2 : ℕ) * b + 1 := by positivity
  obtain ⟨Fs, hFs, hex⟩ := exists_firstFam_exact Hf G rapid_F hθ0 hθ1 hw h hη
  obtain ⟨F₀, hS₀, hF₀⟩ := (famCost_scalar (Hf := Hf) h1).exists_gateFam hθ0 hθ1 hw (d := 3 * G.side 0)
    (diamLE_empty _) ((by positivity : (0 : ℝ) ≤ _).trans h3)
  have hcell (k : ℕ × ℕ) := (famCost_cell G h1 h h2 k).exists_gateFam hθ0 hθ1 hw
    ((tile_diamLE (G.num_pos 0) k).mono (Nat.mul_le_mul_right _ (by norm_num)) : DiamLE _ (3 * G.side 0))
    (le_trans (le_mul_of_one_le_left h4 (by linarith)) h3)
  choose F hS hF using hcell
  have h5 (x) : layersAt (adjFams Fs ++ [F₀ :: (tileIndices (G.num 0)).toList.map F]) x =
      G.initLayers (Hf.H x) := by
    rw [layersAt_append, layersAt_adjFams, hFs, Scales.initLayers]
    congr 1
    simp only [layersAt, gatesAt, List.map_cons, List.map_nil, List.map_map, Scales.cellLayer, hF₀]
    congr 2
    exact List.map_congr_left fun k _ => hF k x
  refine ⟨_, h5, overlap_of_exact h5 (fun x l hl => ((G.layered_initLayers (Hf.H x)).2 l hl).1)
    fun l hl g hg x => ?_⟩
  rcases List.mem_append.mp hl with hl | hl
  · exact exact_adjFams hex l hl g hg x
  · rw [List.mem_singleton.mp hl] at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · rw [hF₀, hS₀]; rfl
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hg
      rw [hF, hS]; rfl

end Main

end LocalExpectations
