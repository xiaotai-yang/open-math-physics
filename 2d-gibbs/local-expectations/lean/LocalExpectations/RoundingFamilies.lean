import LocalExpectations.RoundingLayers
import LocalExpectations.ThermalFamilies

/-!
# The rounding gates as functions of the input bits

The interaction `H` and its rounding `H'` depend on the input bits. This file shows that the gates of
`roundingLayers G H H'` are families of gates in the sense of GateFamilies.lean: their positions and their
sets of sites do not depend on the input, every gate depends only on the bits at its sites, and the digit
norms are bounded.

* `exists_roundingFam`: the result. The bound for the digit norms depends only on `M`, `s` and on the bound of
  the two interactions, `RoundingFamilies.roundingCost`.
* `InputHam.ofTable`: an interaction that depends only on the table bits is an interaction of the input, with
  no low part. The rounded Hamiltonian is of this kind.

**The proof.** `CostFam` is a family of gates together with its set of sites and with a bound for its cost, by
the rules of ThermalFamilies.lean. `CostFam.changeFams` repeats the recursion of `changeLayers` for lists of
such families. At every input its gates are those of `changeLayers` (`CostFam.layers_changeFams`). The number
of gates that a change meets on its way, and the number of changes in one tile, are read off at one input
(`CostFam.cost_changeFams`).
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Restoration
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations
open ThermalFamilies

namespace RoundingFamilies

/-! ### Families of gates with constant costs -/

section Families
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q : ℕ} {w : 𝒳.J → ℝ}

/-- **A family of gates with its support and its cost.** -/
structure CostFam (𝒳 : Bits L) (q : ℕ) (w : 𝒳.J → ℝ) where
  gate : 𝒳.Cfg → Gate (Site L) q
  sites : Finset (Site L)
  cost : ℝ
  bound : FamCost w sites (fun _ => cost) gate

namespace CostFam

/-- The gates of a list at one input. -/
def gates (l : List (CostFam 𝒳 q w)) (x : 𝒳.Cfg) : List (Gate (Site L) q) := l.map fun F => F.gate x

/-- The gates of a list of layers at one input. -/
def layers (ls : List (List (CostFam 𝒳 q w))) (x : 𝒳.Cfg) : List (List (Gate (Site L) q)) :=
  ls.map fun l => gates l x

theorem supp (F : CostFam 𝒳 q w) (x : 𝒳.Cfg) : (F.gate x).supp = F.sites := F.bound.supp x

theorem gates_append (l l' : List (CostFam 𝒳 q w)) (x : 𝒳.Cfg) :
    gates (l ++ l') x = gates l x ++ gates l' x :=
  List.map_append

/-- The change `g g'⁻¹`, moved to the left through the gates in `P`. -/
def moved (hw : ∀ j, 1 ≤ w j) (P : List (CostFam 𝒳 q w)) (F F' : CostFam 𝒳 q w) : CostFam 𝒳 q w where
  gate x := Gate.push (gates P x) ((F.gate x).mul (F'.gate x).symm)
  sites := (F.sites ∪ F'.sites) ∪
    suppUnion CostFam.sites (reached CostFam.sites (fun _ => False) P.reverse (F.sites ∪ F'.sites))
  cost := F.cost + F'.cost +
    2 * ((reached CostFam.sites (fun _ => False) P.reverse (F.sites ∪ F'.sites)).map CostFam.cost).sum
  bound := FamCost.push hw (l := P) (f := CostFam.gate) (T := CostFam.sites) (c := fun F _ => F.cost)
    (fun F _ => F.bound) (F.bound.mul hw F'.bound.symm)

/-- The product of the gates of a list. -/
def ofList (hw : ∀ j, 1 ≤ w j) (l : List (CostFam 𝒳 q w)) : CostFam 𝒳 q w where
  gate x := Gate.ofList (gates l x)
  sites := suppUnion CostFam.sites l
  cost := (l.map CostFam.cost).sum
  bound := FamCost.ofList hw (l := l) (f := CostFam.gate) (T := CostFam.sites) (c := fun F _ => F.cost)
    fun F _ => F.bound

/-- The families that belong to one tile. -/
def tile (hw : ∀ j, 1 ≤ w j) (n : ℕ) (l : List (CostFam 𝒳 q w)) (t : ℕ × ℕ) : CostFam 𝒳 q w :=
  ofList hw (l.filter fun F => decide (tileIdx n (Scales.anchor F.sites) = t))

theorem tile_gate (hw : ∀ j, 1 ≤ w j) (n : ℕ) (l : List (CostFam 𝒳 q w)) (t : ℕ × ℕ) (x : 𝒳.Cfg) :
    (tile hw n l t).gate x = tileGate n (gates l x) t := by
  change Gate.ofList (gates _ x) = Gate.ofList _
  congr 1
  rw [gates, gates, List.filter_map]
  congr 1
  refine List.filter_congr fun F _ => ?_
  simp only [Function.comp, F.supp x]

/-- The layers of the tiles. -/
def tileFams (hw : ∀ j, 1 ≤ w j) (n : ℕ) (l : List (CostFam 𝒳 q w)) : List (List (CostFam 𝒳 q w)) :=
  (List.finRange (2 * (1 + 1) * (2 * (1 + 1)))).map fun k =>
    ({t ∈ tileIndices n | finProdFinEquiv (tileColor 1 n t) = k} : Finset (ℕ × ℕ)).toList.map (tile hw n l)

theorem layers_tileFams [NeZero q] (hw : ∀ j, 1 ≤ w j) (n : ℕ) (l : List (CostFam 𝒳 q w)) (x : 𝒳.Cfg) :
    layers (tileFams hw n l) x = tileLayers n (gates l x) := by
  rw [layers, tileFams, List.map_map, tileLayers, BranchVector.colorLayers]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp, gates, List.map_map]
  exact List.map_congr_left fun t _ => tile_gate hw n l t x

/-- The families of the changes, as in `changeLayers`. -/
def changeFams (hw : ∀ j, 1 ≤ w j) (n : ℕ) : List (CostFam 𝒳 q w) → List (List (CostFam 𝒳 q w)) →
    List (List (CostFam 𝒳 q w)) → List (List (CostFam 𝒳 q w))
  | P, m :: ls, m' :: ls' =>
    tileFams hw n (List.zipWith (moved hw P) m m') ++ changeFams hw n (P ++ m') ls ls'
  | _, _, _ => []

theorem gates_zipWith (hw : ∀ j, 1 ≤ w j) (P m m' : List (CostFam 𝒳 q w)) (x : 𝒳.Cfg) :
    gates (List.zipWith (moved hw P) m m') x = movedChanges (gates P x) (gates m x) (gates m' x) := by
  rw [gates, List.map_zipWith, movedChanges, gates, gates, gates, List.zipWith_map]
  rfl

theorem layers_changeFams [NeZero q] (hw : ∀ j, 1 ≤ w j) (n : ℕ) (P : List (CostFam 𝒳 q w))
    (ls ls' : List (List (CostFam 𝒳 q w))) (x : 𝒳.Cfg) :
    layers (changeFams hw n P ls ls') x = changeLayers n (gates P x) (layers ls x) (layers ls' x) := by
  induction ls generalizing P ls' with
  | nil => rfl
  | cons m ls ih =>
    cases ls' with
    | nil => rfl
    | cons m' ls' =>
      have h := ih (P ++ m') ls'
      rw [gates_append] at h
      rw [changeFams, layers, List.map_append]
      change layers _ x ++ layers _ x = _
      rw [h, layers_tileFams, gates_zipWith]
      rfl

/-! ### The costs of the changes -/

theorem length_gates (l : List (CostFam 𝒳 q w)) (x : 𝒳.Cfg) : (gates l x).length = l.length :=
    List.length_map _

theorem length_hit_gates (l : List (CostFam 𝒳 q w)) (Z : Finset (Site L)) (x : 𝒳.Cfg) :
    (hit (gates l x) Z).length = (reached CostFam.sites (fun _ => False) l Z).length := by
  rw [gates, hit_map, List.length_map]
  congr 1
  exact reached_congr (fun F _ => F.supp x) fun _ _ => Iff.rfl

/-- The cost of a moved change, if every gate costs at most `K`. -/
theorem cost_moved (hw : ∀ j, 1 ≤ w j) {K : ℝ} (hK : 0 ≤ K) {k D : ℕ} {x : 𝒳.Cfg}
    {Ps : List (List (CostFam 𝒳 q w))} (hP : Layered k D (layers Ps x)) (hPK : ∀ F ∈ Ps.flatten, F.cost ≤ K)
    {F F' : CostFam 𝒳 q w} (hF : F.cost ≤ K) (hF' : F'.cost ≤ K) (hs : F.sites = F'.sites)
    (hD : DiamLE F'.sites D) :
    (moved hw Ps.flatten F F').cost ≤
      2 * K + 2 * ((k * ((2 * D + 1) ^ 2 * (2 * (k * D) + 1) ^ 2) : ℕ) * K) := by
  set m := reached CostFam.sites (fun _ => False) Ps.flatten.reverse (F.sites ∪ F'.sites) with hm
  have h₁ : (m.map CostFam.cost).sum ≤ m.length * K := by
    refine (List.sum_le_card_nsmul _ K fun c hc => ?_).trans_eq (by rw [List.length_map, nsmul_eq_mul])
    obtain ⟨F₁, hF₁, rfl⟩ := List.mem_map.mp hc
    exact hPK F₁ (List.mem_reverse.mp ((reached_sublist _ _ _ _).subset hF₁))
  have h₂ : m.length ≤ k * ((2 * D + 1) ^ 2 * (2 * (k * D) + 1) ^ 2) := by
    rw [hm, ← length_hit_gates _ _ x, hs, union_self]
    have e : gates Ps.flatten.reverse x = ((layers Ps x).map List.reverse).reverse.flatten := by
      rw [← List.reverse_flatten, gates, layers, List.map_reverse, List.map_flatten]
      rfl
    rw [e]
    refine (hP.reverse.length_hit_le _).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_))
    exact EvoAux.card_le_of_diamLE hD
  change F.cost + F'.cost + 2 * (m.map CostFam.cost).sum ≤ _
  have h₃ : (m.length : ℝ) * K ≤ (k * ((2 * D + 1) ^ 2 * (2 * (k * D) + 1) ^ 2) : ℕ) * K :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₂) hK
  linarith

omit [NeZero L] in
theorem exists_near [NeZero L] {m m' : List (Gate (Site L) q)} (h : List.Forall₂ RoundingLayers.Same m m') :
    ∃ δ, List.Forall₂ (RoundingLayers.Near δ) m m' := by
  induction h with
  | nil => exact ⟨0, .nil⟩
  | @cons g g' m m' hg _ ih =>
    obtain ⟨δ, hδ⟩ := ih
    exact ⟨max δ (g.mul g'.symm).size, .cons ⟨hg, le_max_right _ _⟩
      (hδ.imp fun _ _ h => RoundingLayers.near_mono h (le_max_left _ _))⟩

/-- **The costs of the families of the changes.** The bound is the number of gates in one tile times the cost
of one moved change. -/
theorem cost_changeFams (hw : ∀ j, 1 ≤ w j) {K : ℝ} (hK : 0 ≤ K) {n k D : ℕ} (hn : 1 ≤ n) {x : 𝒳.Cfg}
    {ls ls' : List (List (CostFam 𝒳 q w))}
    (h : List.Forall₂ (List.Forall₂ fun F F' => F.sites = F'.sites) ls ls') {Ps : List (List (CostFam 𝒳 q w))}
    (hP : Layered k D (layers (Ps ++ ls') x)) (hPK : ∀ F ∈ (Ps ++ ls').flatten, F.cost ≤ K)
    (hls : ∀ F ∈ ls.flatten, F.cost ≤ K)
    (hE : ∀ m' ∈ ls', ((gates m' x).filter fun g => decide (g.supp = ∅)).length ≤ 1) :
    ∀ F ∈ (changeFams hw n Ps.flatten ls ls').flatten, F.cost ≤
      ((2 * (2 * (L / n) + 2 * ((2 * k + 1) * D)) + 1) ^ 2 + 1 : ℕ) *
        (2 * K + 2 * ((k * ((2 * D + 1) ^ 2 * (2 * (k * D) + 1) ^ 2) : ℕ) * K)) := by
  induction h generalizing Ps with
  | nil => exact fun F hF => absurd hF List.not_mem_nil
  | @cons m m' ls ls' hm hls' ih =>
    intro F hF
    rw [changeFams, List.flatten_append, List.mem_append] at hF
    have hPs : Layered k D (layers Ps x) := by
      rw [layers, List.map_append] at hP
      exact RoundingLayers.layered_left hP
    have hm'x : DisjointLayer (gates m' x) ∧ ∀ g ∈ gates m' x, DiamLE g.supp D := by
      refine hP.2 (gates m' x) ?_
      rw [layers, List.map_append]
      exact List.mem_append_right _ List.mem_cons_self
    rcases hF with hF | hF
    · obtain ⟨l, hl, hF⟩ := List.mem_flatten.mp hF
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hl
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hF
      set l₀ := List.zipWith (moved hw Ps.flatten) m m' with hl₀
      set f := l₀.filter fun F => decide (tileIdx n (Scales.anchor F.sites) = t) with hf
      have hcost : ∀ F ∈ f, F.cost ≤
          2 * K + 2 * ((k * ((2 * D + 1) ^ 2 * (2 * (k * D) + 1) ^ 2) : ℕ) * K) := by
        intro F hF
        obtain ⟨F₁, hF₁, F₂, hF₂, hs, rfl⟩ := RoundingLayers.mem_zipWith hm (List.mem_filter.mp hF).1
        refine cost_moved hw hK hPs (fun F hF => hPK F ?_) (hls F₁ ?_) (hPK F₂ ?_) hs ?_
        · rw [List.flatten_append]; exact List.mem_append_left _ hF
        · rw [List.flatten_cons]; exact List.mem_append_left _ hF₁
        · rw [List.flatten_append, List.flatten_cons]
          exact List.mem_append_right _ (List.mem_append_left _ hF₂)
        · rw [← F₂.supp x]
          exact hm'x.2 _ (List.mem_map.mpr ⟨F₂, hF₂, rfl⟩)
      have hlen : f.length ≤ (2 * (2 * (L / n) + 2 * ((2 * k + 1) * D)) + 1) ^ 2 + 1 := by
        have hsame : List.Forall₂ RoundingLayers.Same (gates m x) (gates m' x) := by
          rw [gates, gates, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
          exact hm.imp fun F F' h => (F.supp x).trans (h.trans (F'.supp x).symm)
        obtain ⟨δ, hδ⟩ := exists_near hsame
        have h₁ := RoundingLayers.length_filter_moved hPs hδ hm'x.1 hm'x.2 (hE m' List.mem_cons_self) t hn
        have e₁ : (layers Ps x).flatten = gates Ps.flatten x := by
          rw [layers, gates, List.map_flatten]; rfl
        rw [e₁, ← gates_zipWith hw, gates, List.filter_map, List.length_map] at h₁
        refine le_trans (le_of_eq ?_) h₁
        congr 1
        refine List.filter_congr fun F _ => ?_
        simp only [Function.comp, F.supp x]
      have h₂ := List.sum_le_card_nsmul (f.map CostFam.cost)
        (2 * K + 2 * ((k * ((2 * D + 1) ^ 2 * (2 * (k * D) + 1) ^ 2) : ℕ) * K)) fun c hc => by
          obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hc
          exact hcost F hF
      rw [List.length_map, nsmul_eq_mul] at h₂
      exact h₂.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) (by positivity))
    · have e : Ps.flatten ++ m' = (Ps ++ [m']).flatten := by
        rw [List.flatten_append, List.flatten_singleton]
      rw [e] at hF
      refine ih (Ps := Ps ++ [m']) ?_ (fun F hF => hPK F ?_) (fun F hF => hls F ?_)
        (fun l hl => hE l (List.mem_cons_of_mem _ hl)) F hF
      · rwa [List.append_assoc, List.singleton_append]
      · rwa [List.append_assoc, List.singleton_append] at hF
      · rw [List.flatten_cons]; exact List.mem_append_right _ hF

/-! ### From costs to families of gates -/

/-- A list of families with bounded costs as a list of `GateFam`. -/
theorem exists_gatesAt {θ c : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hR : ∀ j, 𝒳.R j ≤ θ * w j) {d : ℕ}
    (l : List (CostFam 𝒳 q w)) (h : ∀ F ∈ l, DiamLE F.sites d ∧ F.cost ≤ c) :
    ∃ fs : List (GateFam 𝒳 id q d (Real.exp c) (θ * Real.exp c)), ∀ x, gatesAt fs x = gates l x := by
  induction l with
  | nil => exact ⟨[], fun _ => rfl⟩
  | cons F l ih =>
    obtain ⟨fs, hfs⟩ := ih fun F' hF' => h F' (List.mem_cons_of_mem _ hF')
    obtain ⟨h₁, h₂⟩ := h F List.mem_cons_self
    obtain ⟨f, -, hf⟩ := FamCost.exists_gateFam hθ0 hθ1 hR F.bound h₁ h₂
    refine ⟨f :: fs, fun x => ?_⟩
    rw [gatesAt, List.map_cons, hf x, gates, List.map_cons]
    exact congrArg _ (hfs x)

theorem exists_layersAt {θ c : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hR : ∀ j, 𝒳.R j ≤ θ * w j) {d : ℕ}
    (ls : List (List (CostFam 𝒳 q w))) (h : ∀ F ∈ ls.flatten, DiamLE F.sites d ∧ F.cost ≤ c) :
    ∃ Fs : List (List (GateFam 𝒳 id q d (Real.exp c) (θ * Real.exp c))),
      ∀ x, layersAt Fs x = layers ls x := by
  induction ls with
  | nil => exact ⟨[], fun _ => rfl⟩
  | cons l ls ih =>
    rw [List.flatten_cons] at h
    obtain ⟨Fs, hFs⟩ := ih fun F hF => h F (List.mem_append_right _ hF)
    obtain ⟨fs, hfs⟩ := exists_gatesAt hθ0 hθ1 hR l fun F hF => h F (List.mem_append_left _ hF)
    refine ⟨fs :: Fs, fun x => ?_⟩
    rw [layersAt, List.map_cons, hfs x, layers, List.map_cons]
    exact congrArg _ (hFs x)

/-- The adjoint family. -/
def adj (F : CostFam 𝒳 q w) : CostFam 𝒳 q w := ⟨fun x => (F.gate x).adj, F.sites, F.cost, F.bound.adj⟩

theorem layers_adj (ls : List (List (CostFam 𝒳 q w))) (x : 𝒳.Cfg) :
    layers (ls.map fun l => (l.map adj).reverse).reverse x = adjLayers (layers ls x) := by
  rw [layers, adjLayers, layers, List.map_reverse, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp, gates, List.map_reverse, List.map_map]
  rfl

theorem layers_append (ls ls' : List (List (CostFam 𝒳 q w))) (x : 𝒳.Cfg) :
    layers (ls ++ ls') x = layers ls x ++ layers ls' x := List.map_append

end CostFam

end Families

/-! ### The base amplitude -/

section Base
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q r₀ : ℕ} [NeZero q] {b ε η β : ℝ} {Hf : InputHam 𝒳 q r₀ b ε}
  {w : 𝒳.J → ℝ} (G : Scales L r₀)

/-- The cost of one gate of the base amplitude. -/
def gateCost (M s : ℕ) (β : ℝ) : ℝ := (flowConst + 1) * (((M : ℝ) * s) ^ 2 * β + 1)

theorem gateCost_nonneg {M s : ℕ} (hβ : 0 ≤ β) : 0 ≤ gateCost M s β := by
  have := flowConst_nonneg
  unfold gateCost; positivity

omit [NeZero L] in
theorem cell_le_gateCost (hb0 : 0 ≤ b) (hb : b ≤ β) :
    flowConst * (((G.side 0 + 1) ^ 2 : ℕ) * b + 1) ≤ gateCost G.M G.s β ∧
      ((G.side 0 + 1) ^ 2 : ℕ) * b + 1 ≤ gateCost G.M G.s β := by
  have h₁ : (((G.side 0 + 1) ^ 2 : ℕ) : ℝ) ≤ ((G.M : ℝ) * G.s) ^ 2 := by
    exact_mod_cast Nat.pow_le_pow_left G.side_zero_succ_le 2
  have h₂ : ((G.side 0 + 1) ^ 2 : ℕ) * b + 1 ≤ ((G.M : ℝ) * G.s) ^ 2 * β + 1 := by gcongr
  have h₃ := flowConst_nonneg
  have h₄ : 0 ≤ ((G.side 0 + 1) ^ 2 : ℕ) * b + 1 := by positivity
  constructor
  · unfold gateCost
    exact mul_le_mul (by linarith) h₂ h₄ (by linarith)
  · unfold gateCost
    refine h₂.trans (le_mul_of_one_le_left (h₄.trans h₂) (by linarith))

/-- **The gates of the base amplitude as families.** -/
theorem exists_baseFams (hw : ∀ j, 1 ≤ w j) (h : Hf.LowLE w η) (hη : cellCount G * η ≤ 1 / 5) (hb : b ≤ β) :
    ∃ ls : List (List (CostFam 𝒳 q w)), (∀ x, CostFam.layers ls x = baseLayers G (Hf.H x)) ∧
      ∀ F ∈ ls.flatten, F.cost ≤ gateCost G.M G.s β := by
  have hb0 : 0 ≤ b := strength_nonneg (Hf.H (fun _ => false, fun _ => false))
  obtain ⟨hc₁, hc₂⟩ := cell_le_gateCost G hb0 hb
  have hc₀ : 0 ≤ gateCost G.M G.s β := gateCost_nonneg (hb0.trans hb)
  -- one family for every block and for every cell
  let first {ν : ℝ → ℂ} (hν : RapidKernel ν) (k : ℕ × (ℕ × ℕ)) : CostFam 𝒳 q w :=
    ⟨fun x => RoundingLayers.firstGate G (Hf.H x) hν k, G.zone 0 k.2, gateCost G.M G.s β,
      (famCost_firstBlock G hν hw h hη k).mono fun _ => hc₁⟩
  let cell (k : ℕ × ℕ) : CostFam 𝒳 q w :=
    ⟨fun x => RoundingLayers.cellGate G (Hf.H x) k, tile L (G.num 0) k, gateCost G.M G.s β,
      (famCost_cell G hw h hη k).mono fun _ => hc₂⟩
  let scalar : CostFam 𝒳 q w := ⟨fun x => RoundingLayers.scalarGate (Hf.H x), ∅, gateCost G.M G.s β,
    (famCost_scalar hw).mono fun _ => hc₀⟩
  let firsts {ν : ℝ → ℂ} (hν : RapidKernel ν) : List (List (CostFam 𝒳 q w)) :=
    (List.range 192).map fun a => (blocksAt G.order (G.block 0) (G.height 0 1) a).map (first hν)
  have hfirst : ∀ {ν : ℝ → ℂ} (hν : RapidKernel ν) (x : 𝒳.Cfg),
      CostFam.layers (firsts hν) x = G.firstLayers (Hf.H x) hν := fun hν x => by
    rw [RoundingLayers.firstLayers_eq, CostFam.layers, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp, CostFam.gates, List.map_map]
    rfl
  have hfcost : ∀ {ν : ℝ → ℂ} (hν : RapidKernel ν), ∀ F ∈ (firsts hν).flatten,
      F.cost ≤ gateCost G.M G.s β := by
    intro ν hν F hF
    obtain ⟨l, hl, hF⟩ := List.mem_flatten.mp hF
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hl
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hF
    exact le_rfl
  refine ⟨((firsts rapid_F).map fun l => (l.map CostFam.adj).reverse).reverse ++
    [scalar :: (tileIndices (G.num 0)).toList.map cell] ++ firsts rapid_A, fun x => ?_, fun F hF => ?_⟩
  · have h₂ : CostFam.layers [scalar :: (tileIndices (G.num 0)).toList.map cell] x =
        [G.cellLayer (Hf.H x)] := by
      rw [RoundingLayers.cellLayer_eq, CostFam.layers, List.map_singleton, CostFam.gates, List.map_cons,
        List.map_map]
      rfl
    rw [CostFam.layers_append, CostFam.layers_append, CostFam.layers_adj, h₂, hfirst rapid_F x,
      hfirst rapid_A x, baseLayers, Scales.initLayers]
  · rw [List.flatten_append, List.flatten_append, List.mem_append, List.mem_append] at hF
    rcases hF with (hF | hF) | hF
    · obtain ⟨l, hl, hF⟩ := List.mem_flatten.mp hF
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
      obtain ⟨F', hF', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hF)
      exact hfcost rapid_F F' (List.mem_flatten.mpr ⟨l', hl', hF'⟩)
    · rw [List.flatten_singleton] at hF
      rcases List.mem_cons.mp hF with rfl | hF
      · exact le_rfl
      · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hF
        exact le_rfl
    · exact hfcost rapid_A F hF

/-- The cost of one rounding gate. -/
def roundingCost (M s : ℕ) (β : ℝ) : ℝ := ((2 * (roundingDiam M * s) + 1) ^ 2 + 1 : ℕ) *
  (2 * gateCost M s β + 2 * ((385 * ((2 * (3 * (M * s)) + 1) ^ 2 * (2 * (385 * (3 * (M * s))) + 1) ^ 2) : ℕ) *
    gateCost M s β))

end Base

end RoundingFamilies

open RoundingFamilies

section Main
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q r₀ : ℕ} [NeZero q] {b b' ε ε' η β θ : ℝ}

/-- **The families of the rounding gates.** Let `H` and `H'` be two interactions that depend on the input
bits. Then the gates of `roundingLayers` are families of gates in the sense of `GateFam`, with the same
positions and the same sets of sites for all inputs. The bound for the digit norms depends only on `M`, `s`
and on the bound `β` of the two interactions. The number `θ` compares the weights of the input with the larger
weights `w`, for which the low digits change the terms by at most `η`. -/
theorem exists_roundingFam (G : Scales L r₀) {Hf : InputHam 𝒳 q r₀ b ε} {Hf' : InputHam 𝒳 q r₀ b' ε'}
    {w : 𝒳.J → ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hR : ∀ j, 𝒳.R j ≤ θ * w j) (h : Hf.LowLE w η)
    (h' : Hf'.LowLE w η)
    (hη : cellCount G * η ≤ 1 / 5) (hb : b ≤ β) (hb' : b' ≤ β) :
    ∃ Fs : List (List (GateFam 𝒳 id q (roundingDiam G.M * G.s) (Real.exp (roundingCost G.M G.s β))
      (θ * Real.exp (roundingCost G.M G.s β)))),
      ∀ x, layersAt Fs x = roundingLayers G (Hf.H x) (Hf'.H x) := by
  have hw : ∀ j, 1 ≤ w j := fun j => (one_le_weight hθ0 hθ1 hR j).1
  obtain ⟨ls, hls, hc⟩ := exists_baseFams G hw h hη hb
  obtain ⟨ls', hls', hc'⟩ := exists_baseFams G hw h' hη hb'
  have hβ : 0 ≤ β := (strength_nonneg (Hf.H (fun _ => false, fun _ => false))).trans hb
  have hK := gateCost_nonneg (M := G.M) (s := G.s) hβ
  set x₀ : 𝒳.Cfg := (fun _ => false, fun _ => false) with hx₀
  -- the families of the changes
  have hlay : ∀ x, CostFam.layers (CostFam.changeFams hw (G.num 1) [] ls ls') x =
      roundingLayers G (Hf.H x) (Hf'.H x) := fun x => by
    rw [CostFam.layers_changeFams, hls, hls']; rfl
  have hsites : List.Forall₂ (List.Forall₂ fun F F' : CostFam 𝒳 q w => F.sites = F'.sites) ls ls' := by
    have h₁ := RoundingLayers.supp_baseLayers G (Hf.H x₀) (Hf'.H x₀)
    rw [← hls, ← hls', CostFam.layers, CostFam.layers, List.forall₂_map_left_iff,
      List.forall₂_map_right_iff] at h₁
    refine h₁.imp fun l l' h₂ => ?_
    rw [CostFam.gates, CostFam.gates, List.forall₂_map_left_iff, List.forall₂_map_right_iff] at h₂
    exact h₂.imp fun F F' h₃ => (F.supp x₀).symm.trans (h₃.trans (F'.supp x₀))
  have hcost := CostFam.cost_changeFams hw hK (G.num_pos 1) (x := x₀) (Ps := []) (k := 385)
    (D := 3 * G.side 0) hsites
    (by rw [List.nil_append, hls']; exact RoundingLayers.layered_baseLayers G _)
    (by rw [List.nil_append]; exact hc') hc
    (fun m' hm' => RoundingLayers.empty_baseLayers G (Hf'.H x₀) (CostFam.gates m' x₀) (by
      rw [← hls']; exact List.mem_map.mpr ⟨m', hm', rfl⟩))
  have hall : ∀ F ∈ (CostFam.changeFams hw (G.num 1) [] ls ls').flatten,
      DiamLE F.sites (roundingDiam G.M * G.s) ∧ F.cost ≤ roundingCost G.M G.s β := fun F hF => by
    constructor
    · -- the diameter, from the gates at one input
      obtain ⟨l, hl, hF⟩ := List.mem_flatten.mp hF
      have h₁ := (layered_roundingLayers G (Hf.H x₀) (Hf'.H x₀)).2 (CostFam.gates l x₀) (by
        rw [← hlay x₀]; exact List.mem_map.mpr ⟨l, hl, rfl⟩)
      have h₂ := h₁.2 (F.gate x₀) (List.mem_map.mpr ⟨F, hF, rfl⟩)
      rwa [F.supp x₀] at h₂
    · -- the cost
      refine (hcost F hF).trans ?_
      have h₁ := RoundingLayers.diam_le G
      have h₂ : G.side 0 ≤ G.M * G.s := (Nat.le_succ _).trans G.side_zero_succ_le
      rw [roundingCost]
      gcongr
  obtain ⟨Fs, hFs⟩ := CostFam.exists_layersAt hθ0 hθ1 hR _ hall
  exact ⟨Fs, fun x => (hFs x).trans (hlay x)⟩

/-- **An interaction that is read from the table bits**, as an interaction of the input. The low digits do not
matter. The rounded Hamiltonian of the measurement is of this kind. -/
def InputHam.ofTable (H' : 𝒳.Cfg → Interaction L q r₀ b)
    (hloc : ∀ Z x x', (∀ i, 𝒳.posI i ∈ Z → x.1 i = x'.1 i) → (H' x).term Z = (H' x').term Z)
    (hempty : ∀ x, (H' x).term ∅ = 0) : InputHam 𝒳 q r₀ b 0 where
  H := H'
  loc Z x x' h := hloc Z x x' h.1
  empty := hempty
  low Z u := by
    have h : ∀ y, (H' (u, y)).term Z - (H' (u, fun _ => false)).term Z = 0 := fun y => by
      rw [hloc Z (u, y) (u, fun _ => false) fun _ _ => rfl, sub_self]
    simp only [h]
    rw [digitNorm_const, norm_zero]

omit [NeZero q] in
theorem InputHam.lowLE_ofTable {H' : 𝒳.Cfg → Interaction L q r₀ b}
    {hloc : ∀ Z x x', (∀ i, 𝒳.posI i ∈ Z → x.1 i = x'.1 i) → (H' x).term Z = (H' x').term Z}
    {hempty : ∀ x, (H' x).term ∅ = 0} (w : 𝒳.J → ℝ) (hη : 0 ≤ η) :
    (InputHam.ofTable H' hloc hempty).LowLE w η := by
  intro Z u
  have h : ∀ y, (H' (u, y)).term Z - (H' (u, fun _ => false)).term Z = 0 := fun y => by
    rw [hloc Z (u, y) (u, fun _ => false) fun _ _ => rfl, sub_self]
  change digitNorm w (fun y => (H' (u, y)).term Z - (H' (u, fun _ => false)).term Z) ≤ η
  simp only [h]
  rw [digitNorm_const, norm_zero]
  exact hη

end Main

end LocalExpectations
