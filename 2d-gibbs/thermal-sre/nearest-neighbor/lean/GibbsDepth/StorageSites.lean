import GibbsDepth.ExactCodes
import GibbsDepth.TileCodes

set_option linter.unusedSectionVars false

/-!
# Storage sites, the resolution of the noise, and codes on the tiles

The geometric input of the exact codes of `ExactCodes.lean` for one change of scale.

* `exists_storage`: the storage sites. They are chosen among the maximally mixed input spins, in the cores of
  the tiles (at distance larger than `X` from all other tiles), with at most one site in every cell of side
  about `16 y`, where `y` is the old length. All tiles have the same number `u ≥ c (X / y) ^ 2` of storage
  sites, and a ball of radius `r` contains at most `(2 (r / (16 y)) + 3) ^ 2` of them.
* `resolve_noise`: the noisy product input is a mixture of inputs with three kinds of sites (`siteDens`):
  maximally mixed on `U`, noisy letters on `N`, and pure letters elsewhere.
* `exists_tile_codes`: codes on all tiles, with the same number of seed digits.
* `blockCode`, `vec_blockCode`, `good_block`: the codes on the tiles of a block form one code on the block.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace StorageSites
open TorusGeometry Blocks

/-! ### The core of a tile -/

section Core
variable {L n : ℕ} [NeZero L] (hn : 1 ≤ n)

/-- The sites whose distance to all other tiles is larger than `X`. -/
def core (X : ℕ) : Finset (Site L) := {x | ∀ z, cell hn z ≠ cell hn x → X < Site.dist x z}

theorem mem_core {X : ℕ} {x : Site L} :
    x ∈ core hn X ↔ ∀ z, cell hn z ≠ cell hn x → X < Site.dist x z := by simp [core]

theorem core_anti {X X' : ℕ} (h : X ≤ X') : core (L := L) hn X' ⊆ core hn X := fun _ hx =>
  (mem_core hn).mpr fun z hz => h.trans_lt ((mem_core hn).mp hx z hz)

/-- A tile consists of its core and of the sites near its walls. -/
theorem card_core (b : Fin n × Fin n) (X : ℕ) :
    (L / n) ^ 2 ≤ #{x ∈ core (L := L) hn X | cell hn x = b} + 4 * X * (L / n + 1) := by
  set T := tile L n ((b.1 : ℕ), (b.2 : ℕ)) with hT
  have hmem : ∀ x : Site L, x ∈ T ↔ cell hn x = b := fun x => by
    rw [hT, mem_tile, TileCodes.cell_eq_iff]
  have h1 := card_tile_boundary_le (L := L) hn ((b.1 : ℕ), (b.2 : ℕ)) X
  have h2 := le_card_tile (L := L) hn (k := ((b.1 : ℕ), (b.2 : ℕ))) (mem_tileIndices.mpr ⟨b.1.2, b.2.2⟩)
  have hsub : T ⊆ {x ∈ core (L := L) hn X | cell hn x = b} ∪ {x ∈ T | ∃ y ∉ T, Site.dist x y ≤ X} :=
      fun x hx => by
    by_cases h : ∃ y ∉ T, Site.dist x y ≤ X
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, h⟩)
    · refine mem_union_left _ (mem_filter.mpr ⟨(mem_core hn).mpr fun z hz => ?_, (hmem x).mp hx⟩)
      by_contra h3
      exact h ⟨z, fun h4 => hz (((hmem z).mp h4).trans ((hmem x).mp hx).symm), not_lt.mp h3⟩
  calc (L / n) ^ 2 ≤ #T := h2
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left h1 _

end Core

/-! ### Small cells -/

section Cells
variable {L n : ℕ} [NeZero L] (hn : 1 ≤ n)

/-- The number of cells at a given distance. -/
theorem card_around (i : ℕ) (b : Fin n × Fin n) : #(around i b) ≤ (2 * i + 1) ^ 2 := by
  haveI : NeZero n := ⟨(Nat.lt_of_le_of_lt (Nat.zero_le _) b.1.2).ne'⟩
  let f : Fin n × Fin n → ZMod n × ZMod n := fun b => (((b.1 : ℕ) : ZMod n), ((b.2 : ℕ) : ZMod n))
  have hf : Function.Injective f := fun b b' h => by
    have h1 := congrArg ZMod.val (congrArg Prod.fst h)
    have h2 := congrArg ZMod.val (congrArg Prod.snd h)
    simp only [f, ZMod.val_natCast_of_lt b.1.2, ZMod.val_natCast_of_lt b'.1.2, ZMod.val_natCast_of_lt b.2.2,
      ZMod.val_natCast_of_lt b'.2.2] at h1 h2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  refine le_trans (card_le_card_of_injOn f (fun b' hb' => ?_) hf.injOn)
      (SeparatedSigns.card_supDist_le (f b) i)
  have h := mem_around.mp hb'
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [SeparatedSigns.supDist_comm]
  exact max_le h.1 h.2

/-- Two sites in one cell. -/
theorem dist_le_of_cell_eq {x y : Site L} (h : cell hn x = cell hn y) : Site.dist x y ≤ 2 * (L / n + 1) := by
  have h1 := diamLE_patchOf (L := L) hn 0 (cell hn x) x (mem_patchOf.mpr (Close.refl 0 _)) y
    (mem_patchOf.mpr (by rw [h]; exact Close.refl 0 _))
  simpa using h1

/-- A set that meets all balls of radius `y` meets all cells of side at least `16 y`. -/
theorem exists_mem_cell {y : ℕ} (hy : 1 ≤ y) (hs : 16 * y ≤ L / n) {R : Finset (Site L)}
    (hR : ∀ x, ∃ r ∈ R, Site.dist x r ≤ y) (b : Fin n × Fin n) : ∃ r ∈ R, cell hn r = b := by
  have h1 := card_core (L := L) hn b y
  have h2 : 0 < #{x ∈ core (L := L) hn y | cell hn x = b} := by
    by_contra h0
    have h3 : #{x ∈ core (L := L) hn y | cell hn x = b} = 0 := by omega
    rw [h3, zero_add] at h1
    generalize L / n = s at hs h1
    nlinarith
  obtain ⟨x, hx⟩ := card_pos.mp h2
  obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
  obtain ⟨r, hr, hxr⟩ := hR x
  refine ⟨r, hr, ?_⟩
  by_contra h
  exact absurd ((mem_core hn).mp hx1 r fun h' => h (h'.trans hx2)) (not_lt.mpr hxr)

end Cells

/-- **The choice of the storage sites.** Let `R` meet every ball of radius `y`, let the tiles have side at
least `8 X`, and let `X ≥ 1024 y`. There is a subset `U` of `R`, in the cores of the tiles, with the same
number `u` of sites in all tiles. The number `u` is at least a constant times the area of a tile divided by `y
^ 2`, and a ball of radius `r` contains at most `(2 (r / (16 y)) + 3) ^ 2` sites of `U`. -/
theorem exists_storage {L n : ℕ} [NeZero L] (hn : 1 ≤ n) {X y : ℕ} (hy : 1 ≤ y) (hX : 1024 * y ≤ X)
    (hL : 8 * X ≤ L / n) {R : Finset (Site L)} (hR : ∀ x, ∃ r ∈ R, Site.dist x r ≤ y) :
    ∃ (U : Finset (Site L)) (u : ℕ), U ⊆ R ∧ U ⊆ core hn X ∧ (∀ b, #{x ∈ U | cell hn x = b} = u) ∧
      1 ≤ u ∧ (L / n) ^ 2 ≤ 8192 * y ^ 2 * u ∧
      ∀ (x₀ : Site L) (r : ℕ), #{x ∈ U | Site.dist x₀ x ≤ r} ≤ (2 * (r / (16 * y)) + 3) ^ 2 := by
  have hLn : L / n ≤ L := Nat.div_le_self L n
  -- the small cells
  obtain ⟨n', -, hn', -, hs1, hs2⟩ := exists_arc_number_dvd (L := L) (m := 1) (w := 16 * y) le_rfl (by omega)
    (by omega)
  choose ρ hρR hρ using fun κ => exists_mem_cell (L := L) hn' hy hs1 hR κ
  -- one site in every cell, in the cores
  let U₀ : Finset (Site L) := {x ∈ core hn X | x = ρ (cell hn' x)}
  have hU₀ : ∀ {x}, x ∈ U₀ → x ∈ core hn X ∧ x = ρ (cell hn' x) := fun {x} hx => mem_filter.mp hx
  set S := L / n with hS
  set S' := L / n' with hS'
  -- the number of these sites in a tile
  have hcount : ∀ b, S ^ 2 ≤ 4096 * y ^ 2 * #{x ∈ U₀ | cell hn x = b} := fun b => by
    let D : Finset (Site L) := {x ∈ core hn (X + 64 * y) | cell hn x = b}
    have h1 : S ^ 2 ≤ #D + 4 * (X + 64 * y) * (S + 1) := card_core (L := L) hn b (X + 64 * y)
    have h2 : #D ≤ (32 * y) ^ 2 * #{x ∈ U₀ | cell hn x = b} := by
      have h3 : D.image (fun x => ρ (cell hn' x)) ⊆ {x ∈ U₀ | cell hn x = b} := fun r hr => by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
        obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
        have hd : Site.dist x (ρ (cell hn' x)) ≤ 64 * y := by
          refine (dist_le_of_cell_eq hn' (hρ (cell hn' x)).symm).trans ?_
          rw [← hS']
          omega
        have hc : cell hn (ρ (cell hn' x)) = cell hn x := by
          by_contra h4
          have := (mem_core hn).mp hx1 _ h4
          omega
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_core hn).mpr fun z hz => ?_, by rw [hρ]⟩, hc.trans hx2⟩
        have h4 := (mem_core hn).mp hx1 z (by rwa [← hc])
        have h5 := Site.dist_triangle x (ρ (cell hn' x)) z
        omega
      refine le_trans ?_ (Nat.mul_le_mul_left _ (card_le_card h3))
      refine card_le_mul_card_image D _ fun r hr => ?_
      obtain ⟨x, -, rfl⟩ := mem_image.mp hr
      calc #{z ∈ D | ρ (cell hn' z) = ρ (cell hn' x)}
          ≤ #(univ.filter fun z : Site L => cell hn' z = cell hn' x) := card_le_card fun z hz => by
            have h4 := congrArg (cell hn') (mem_filter.mp hz).2
            rw [hρ, hρ] at h4
            exact mem_filter.mpr ⟨mem_univ _, h4⟩
        _ ≤ (S' + 1) ^ 2 := by
            rw [TileCodes.filter_cell_eq]
            exact card_tile_le hn' _
        _ ≤ (32 * y) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h6 : 4 * (4 * (X + 64 * y) * (S + 1)) ≤ 3 * S ^ 2 := by
      have h7 : 4 * (X + 64 * y) ≤ 17 * X / 4 + 1 := by omega
      have h8 : 32 * (4 * (X + 64 * y)) ≤ 17 * S := by omega
      have h9 : 8 ≤ S := by omega
      nlinarith
    have h10 : S ^ 2 ≤ 4 * #D := by omega
    calc S ^ 2 ≤ 4 * #D := h10
      _ ≤ 4 * ((32 * y) ^ 2 * #{x ∈ U₀ | cell hn x = b}) := Nat.mul_le_mul_left 4 h2
      _ = 4096 * y ^ 2 * #{x ∈ U₀ | cell hn x = b} := by ring
  -- the same number in every tile
  let u := S ^ 2 / (4096 * y ^ 2)
  have hy2 : 0 < 4096 * y ^ 2 := by positivity
  have hu : ∀ b, u ≤ #{x ∈ U₀ | cell hn x = b} := fun b => Nat.div_le_of_le_mul (hcount b)
  have hu1 : 1 ≤ u := by
    refine (Nat.one_le_div_iff hy2).mpr ?_
    have h1 : 8192 * y ≤ S := by omega
    nlinarith
  choose T hT hTc using fun b => exists_subset_card_eq (hu b)
  let U : Finset (Site L) := univ.biUnion T
  have hU : ∀ {x}, x ∈ U → x ∈ T (cell hn x) := fun {x} hx => by
    obtain ⟨b, -, hb⟩ := mem_biUnion.mp hx
    rwa [(mem_filter.mp (hT b hb)).2]
  have hUU₀ : ∀ {x}, x ∈ U → x ∈ U₀ := fun {x} hx => (mem_filter.mp (hT _ (hU hx))).1
  refine ⟨U, u, fun x hx => ?_, fun x hx => (hU₀ (hUU₀ hx)).1, fun b => ?_, hu1, ?_, fun x₀ r => ?_⟩
  · rw [(hU₀ (hUU₀ hx)).2]
    exact hρR _
  · rw [← hTc b]
    congr 1
    ext x
    rw [mem_filter]
    refine ⟨fun ⟨hx, hxb⟩ => hxb ▸ hU hx, fun hx => ⟨mem_biUnion.mpr ⟨b, mem_univ b, hx⟩,
      (mem_filter.mp (hT b hx)).2⟩⟩
  · have h1 : S ^ 2 < 4096 * y ^ 2 * (u + 1) := by
      have := Nat.lt_div_mul_add (a := S ^ 2) hy2
      calc S ^ 2 < S ^ 2 / (4096 * y ^ 2) * (4096 * y ^ 2) + 4096 * y ^ 2 := this
        _ = 4096 * y ^ 2 * (u + 1) := by ring
    have h2 : 4096 * y ^ 2 * (u + 1) ≤ 8192 * y ^ 2 * u := by nlinarith
    omega
  · -- the cells near a ball
    let i := r / (16 * y) + 1
    have hi : r ≤ i * (L / n') := by
      have h1 : r < 16 * y * (r / (16 * y) + 1) := Nat.lt_mul_div_succ r (by omega)
      calc r ≤ 16 * y * i := h1.le
        _ = i * (16 * y) := mul_comm _ _
        _ ≤ i * (L / n') := Nat.mul_le_mul_left i hs1
    calc #{x ∈ U | Site.dist x₀ x ≤ r} ≤ #(around i (cell hn' x₀)) := by
          refine card_le_card_of_injOn (cell hn') (fun x hx => ?_) fun x hx x' hx' h => ?_
          · refine mem_coe.mpr (mem_around.mpr (close_cell_of_dist_le hn' ?_))
            rw [Site.dist_comm]
            exact (mem_filter.mp hx).2.trans hi
          · rw [(hU₀ (hUU₀ (mem_filter.mp hx).1)).2, (hU₀ (hUU₀ (mem_filter.mp hx').1)).2, h]
      _ ≤ (2 * i + 1) ^ 2 := card_around i _
      _ = (2 * (r / (16 * y)) + 3) ^ 2 := by simp only [i]; ring

/-! ### The resolution of the noisy input -/

section Resolution
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {δ : ℝ}

/-- The input of the change of scale: maximally mixed on the storage sites `U`, a noisy letter on `N`, and a
pure letter at all other sites. -/
def siteDens (δ : ℝ) (w : Word V q) (U N : Finset V) (x : V) : Matrix (Fin q) (Fin q) ℂ :=
  if x ∈ U then (q : ℂ)⁻¹ • 1 else
    if x ∈ N then ((1 - δ : ℝ) : ℂ) • Matrix.single (w x) (w x) 1 + ((δ / q : ℝ) : ℂ) • 1 else
      Matrix.single (w x) (w x) 1

/-- The law of the new letter at one site. -/
def letterLaw (δ : ℝ) (w : Word V q) (R U N : Finset V) (x : V) (a : Fin q) : ℝ :=
  if x ∈ U then (if a = w x then 1 else 0) else
    if x ∈ R then (q : ℝ)⁻¹ else
      if x ∈ N then (if a = w x then 1 else 0) else (1 - δ) * (if a = w x then 1 else 0) + δ / q

theorem letterLaw_nonneg (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (w : Word V q) (R U N : Finset V) (x : V) (a : Fin q) :
    0 ≤ letterLaw δ w R U N x a := by
  rw [letterLaw]
  have h2 : (0 : ℝ) ≤ if a = w x then 1 else 0 := by split_ifs <;> norm_num
  have h3 : 0 ≤ 1 - δ := by linarith
  split_ifs <;> positivity

theorem sum_letterLaw (w : Word V q) (R U N : Finset V) (x : V) : ∑ a, letterLaw δ w R U N x a = 1 := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h1 : ∑ a : Fin q, (if a = w x then (1 : ℝ) else 0) = 1 := by rw [sum_ite_eq', if_pos (mem_univ _)]
  unfold letterLaw
  split_ifs
  · exact h1
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hq]
  · exact h1
  · rw [sum_add_distrib, ← mul_sum, h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

theorem sum_single (q : ℕ) : ∑ a : Fin q, Matrix.single a a (1 : ℂ) = 1 := by
  ext i j
  rw [Matrix.sum_apply, one_apply]
  by_cases h : i = j
  · subst h
    rw [sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · rw [if_neg h]
    exact sum_eq_zero fun a _ => by
      rw [single_apply, if_neg fun h' => h (h'.1.symm.trans h'.2)]

/-- The noisy input at one site is a mixture of the new inputs. -/
theorem sum_letterLaw_smul (w : Word V q) {R U : Finset V} (hU : U ⊆ R) (N : Finset V) (x : V) :
    ∑ a, (letterLaw δ w R U N x a : ℂ) • siteDens δ (fun _ => a) U N x = noisyDens δ w R x := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h1 : ∀ f : Fin q → Matrix (Fin q) (Fin q) ℂ,
      ∑ a : Fin q, (((if a = w x then (1 : ℝ) else 0 : ℝ)) : ℂ) • f a = f (w x) := fun f => by
    rw [sum_eq_single (w x) (fun a _ ha => by simp [ha]) (by simp)]
    simp
  unfold letterLaw siteDens noisyDens
  by_cases hxU : x ∈ U
  · simp only [hxU, hU hxU, if_true]
    exact h1 fun _ => _
  · by_cases hxR : x ∈ R
    · by_cases hxN : x ∈ N
      · simp only [hxU, hxR, hxN, if_true, if_false]
        rw [← smul_sum, sum_add_distrib, ← smul_sum, sum_single, sum_const, card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← add_smul, smul_smul]
        congr 1
        push_cast
        field_simp
        ring
      · simp only [hxU, hxR, hxN, if_true, if_false]
        rw [← smul_sum, sum_single]
        push_cast
        rfl
    · by_cases hxN : x ∈ N
      · simp only [hxU, hxR, hxN, if_true, if_false]
        exact h1 fun a => ((1 - δ : ℝ) : ℂ) • Matrix.single a a 1 + ((δ / q : ℝ) : ℂ) • 1
      · simp only [hxU, hxR, hxN, if_false]
        have h2 : ∀ a : Fin q, (((1 - δ) * (if a = w x then 1 else 0) + δ / q : ℝ) : ℂ) •
          Matrix.single a a (1 : ℂ) =
            ((1 - δ : ℝ) : ℂ) • ((((if a = w x then (1 : ℝ) else 0 : ℝ)) : ℂ) • Matrix.single a a (1 : ℂ)) +
              ((δ / q : ℝ) : ℂ) • Matrix.single a a (1 : ℂ) := fun a => by
          rw [smul_smul, ← add_smul]
          congr 1
          push_cast
          ring
        rw [sum_congr rfl fun a _ => h2 a, sum_add_distrib, ← smul_sum, ← smul_sum, h1 fun a =>
          Matrix.single a a 1,
          sum_single]

/-- **The resolution of the noisy input.** The product input with noise and maximally mixed spins on `R` is a
mixture of inputs that are maximally mixed on a subset `U` of `R`, noisy letters on `N`, and pure letters
elsewhere. -/
theorem resolve_noise (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (w : Word V q) {R U : Finset V} (hU : U ⊆ R) (N : Finset V) :
    ∃ P : Word V q → ℝ, (∀ w', 0 ≤ P w') ∧ ∑ w', P w' = 1 ∧
      productOp (noisyDens δ w R) = ∑ w', (P w' : ℂ) • productOp (siteDens δ w' U N) := by
  refine ⟨fun w' => ∏ x, letterLaw δ w R U N x (w' x),
    fun w' => prod_nonneg fun x _ => letterLaw_nonneg h0 h1 w R U N x _, ?_, ?_⟩
  · rw [← Fintype.prod_sum fun x a => letterLaw δ w R U N x a]
    exact prod_eq_one fun x _ => sum_letterLaw w R U N x
  · have h2 : noisyDens δ w R = fun x => ∑ a, (letterLaw δ w R U N x a : ℂ) • siteDens δ (fun _ => a) U N x :=
      funext fun x => (sum_letterLaw_smul w hU N x).symm
    rw [h2, ← LocalStability.sum_productOp fun x a => (letterLaw δ w R U N x a : ℂ) •
      siteDens δ (fun _ => a) U N x]
    refine sum_congr rfl fun w' _ => ?_
    rw [LocalStability.productOp_smul fun x => (letterLaw δ w R U N x (w' x) : ℂ)]
    push_cast
    rfl

end Resolution

/-! ### Codes on the tiles -/

section Tiles
open ExactCodes HidingCode

/-- **Codes on the tiles of the torus.** All tiles have `u` storage sites. The seeds have the same number of
digits for all tiles. A set of sites of a tile is good if it has at most `ρ u` storage sites and at most `k₁`
other sites. The constants depend only on `q` and on the number of letters per site. -/
theorem exists_tile_codes (q : ℕ) [NeZero q] (hq : 2 ≤ q) (J : ℕ) : ∃ (c₀ ρ : ℝ) (dd : ℕ → ℕ → ℕ → ℕ),
    0 < c₀ ∧
    0 < ρ ∧ ρ ≤ 1 ∧ ∀ {L n : ℕ} [NeZero L] (hn : 1 ≤ n) {Y : Type*} [Fintype Y] [DecidableEq Y]
      (U : Finset (Site L)) (u k₁ : ℕ), (∀ b, #{x ∈ U | cell hn x = b} = u) → 1 ≤ k₁ →
      k₁ * Real.log (((L / n + 1) ^ 2 : ℕ) + 1) + Fintype.card Y * Real.log q ≤ c₀ * u →
      dd u ((L / n + 1) ^ 2) k₁ + Fintype.card Y ≤ u ∧ ∀ b : Fin n × Fin n,
        Nonempty (Code q {x // cell hn x = b} (Fin (dd u ((L / n + 1) ^ 2) k₁)) Y J
          (U.subtype fun x => cell hn x = b)
          (FewSites (U.subtype fun x => cell hn x = b) ⌊ρ * u⌋₊ k₁)) := by
  obtain ⟨c₀, ρ, dd, hc, hρ, hρ1, h⟩ := exists_code q hq J
  refine ⟨c₀, ρ, dd, hc, hρ, hρ1, fun {L n} _ hn {Y} _ _ U u k₁ hU hk hrate => ?_⟩
  have h1 : ∀ b : Fin n × Fin n, dd u ((L / n + 1) ^ 2) k₁ + Fintype.card Y ≤ u ∧
      Nonempty (Code q {x // cell hn x = b} (Fin (dd u ((L / n + 1) ^ 2) k₁)) Y J
        (U.subtype fun x => cell hn x = b)
        (FewSites (U.subtype fun x => cell hn x = b) ⌊ρ * u⌋₊ k₁)) := fun b => by
    have hc : #(U.subtype fun x => cell hn x = b) = u := by rw [card_subtype, hU b]
    have h2 := h (U.subtype fun x => cell hn x = b) k₁ ((L / n + 1) ^ 2) (Y := Y)
      (TileCodes.card_fiber_cell_le hn b) (Nat.one_le_pow _ _ (Nat.succ_pos _)) hk (by rwa [hc])
    rwa [hc] at h2
  exact ⟨(h1 (⟨0, hn⟩, ⟨0, hn⟩)).1, fun b => (h1 b).2⟩

variable {V 𝓑 : Type*} [Fintype V] [DecidableEq V] [DecidableEq 𝓑] (π : V → 𝓑) (A : Finset 𝓑)

/-- The partition of the sites of the tiles in `A`. -/
def blockParts : (Σ b : A, {x // π x = b}) ≃ tileSites π A := subParts (Equiv.sigmaFiberEquiv π) A

theorem blockParts_apply (b : A) (x : {x // π x = b}) : ((blockParts π A ⟨b, x⟩ : tileSites π A) : V) = x :=
    rfl

/-- The storage sites of a block of tiles. -/
theorem glueSites_block (U : Finset V) : glueSites (blockParts π A) (fun b => U.subtype fun x => π x = b) =
    U.subtype fun x => x ∈ tileSites π A := by
  ext x
  obtain ⟨⟨b, x⟩, rfl⟩ := (blockParts π A).surjective x
  rw [mem_glueSites, mem_subtype, mem_subtype, blockParts_apply]

/-- **Good sets of a block of tiles**, in terms of the sites. The bounds hold for every tile of the block. -/
theorem good_block {U : Finset V} {kU k₁ : ℕ} {T : Finset (tileSites π A)}
    (h : ∀ b ∈ A, #(T.filter fun x : tileSites π A => (x : V) ∈ U ∧ π x = b) ≤ kU ∧
      #(T.filter fun x : tileSites π A => (x : V) ∉ U ∧ π x = b) ≤ k₁) :
    ∀ b : A, FewSites (U.subtype fun x => π x = b) kU k₁ (tilePart (blockParts π A) T b) := fun b => by
  have hinj : ∀ x y : {x // π x = (b : 𝓑)}, blockParts π A ⟨b, x⟩ = blockParts π A ⟨b, y⟩ → x = y :=
      fun x y hxy =>
    Subtype.ext (congrArg (fun z : tileSites π A => (z : V)) hxy)
  refine ⟨le_trans ?_ (h b b.2).1, le_trans ?_ (h b b.2).2⟩
  · refine card_le_card_of_injOn (fun x => blockParts π A ⟨b, x⟩) (fun x hx => ?_) fun x _ y _ hxy =>
      hinj x y hxy
    obtain ⟨h1, h2⟩ := mem_inter.mp hx
    have h3 : blockParts π A ⟨b, x⟩ ∈ T := (mem_tilePart (blockParts π A)).mp h1
    refine mem_filter.mpr ⟨h3, ?_, ?_⟩ <;> rw [blockParts_apply]
    exacts [mem_subtype.mp h2, x.2]
  · refine card_le_card_of_injOn (fun x => blockParts π A ⟨b, x⟩) (fun x hx => ?_) fun x _ y _ hxy =>
      hinj x y hxy
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
    have h3 : blockParts π A ⟨b, x⟩ ∈ T := (mem_tilePart (blockParts π A)).mp h1
    refine mem_filter.mpr ⟨h3, ?_, ?_⟩ <;> rw [blockParts_apply]
    exacts [fun h4 => h2 (mem_subtype.mpr h4), x.2]

variable {q J : ℕ} [NeZero q] {D Y : Type*} [Fintype D] [DecidableEq D] [Fintype Y]

/-- **The code of a block of tiles**: independent codes on its tiles. -/
def blockCode {U : Finset V} {good : ∀ b : A, Finset {x // π x = b} → Prop}
    (c : ∀ b : A, Code q {x // π x = b} D Y J (U.subtype fun x => π x = b) (good b)) :
    Code q (tileSites π A) (A × D) (A × Y) J (glueSites (blockParts π A) fun b => U.subtype fun x => π x = b)
      fun T => ∀ b, good b (tilePart (blockParts π A) T b) := glueCode (blockParts π A) c

/-- **The vectors of a block** are the tensor products of the vectors of its tiles. -/
theorem vec_blockCode {U : Finset V} {good : ∀ b : A, Finset {x // π x = b} → Prop}
    (c : ∀ b : A, Code q {x // π x = b} D Y J (U.subtype fun x => π x = b) (good b)) (p : Word (A × D) q)
    (r : tileSites π A × Fin (J + 1) → ZMod q)
    {f : Word (A × Y) q → tileSites π A → Word (Fin (J + 1)) q → Fin q → ℂ}
    {f' : ∀ b : A, Word Y q → {x // π x = b} → Word (Fin (J + 1)) q → Fin q → ℂ} (y : Word (A × Y) q)
    (hf : ∀ b x, f y (blockParts π A ⟨b, x⟩) = f' b (tileWord y b) x) :
    (blockCode π A c).vec p r f y =
      fiberVecOn π A fun b => (c b).vec (tileWord p b) (tileShift (blockParts π A) r b) (f' b)
        (tileWord y b) :=
  vec_glueCode (blockParts π A) c p r y hf

end Tiles

end StorageSites
end GibbsDepth
