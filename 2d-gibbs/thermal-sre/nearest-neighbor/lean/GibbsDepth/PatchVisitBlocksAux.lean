import GibbsDepth.LabelBlocks

/-!
# Tools for `PatchVisitBlocks.lean`

* `FBound`, `Sizes`, `Sizes.exists_exponent`: the costs of all blocks of one visit. The depths are a common
  factor `F` times a polynomial in the sizes and the accuracy `N`, the works are polynomials in the sizes
  times `log N`. One exponent serves all of them.
* `gate_bound`, `gates_scale`, `columns_scale`: the scales on the disc `|t| ≤ X ^ μ`.
* `exists_sub_block`: **small blocks from holomorphy.** If the values of a holomorphic family on a disc of
  radius `ρ` have blocks of bounded scale, then the difference of the values at one and at zero has a block at
  the scale `24 / ρ`.
* `region_gram`, `region_orthogonal`, `region_eq`, `charCol_gram`, `charCol_eq_zero`: the exact columns at `t
  = 0`.
* `differentiable_gopT`, `differentiableAt_rootAmp`, `differentiableAt_charCol`: holomorphy.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace PatchVisit
open ExactCodes CodeCircuits CodeBlocks Blocks WordPhase QuantumCode LabelBlocks GradedGram
    GradedTransport CircuitVisits
  LetterFrames

/-! ### Costs -/

/-- The cost `f` is `F` times a polynomial in the size `s`, for every factor `F ≥ 1`. -/
def FBound {ι : Type*} (s : ι → ℕ) (f : ι → ℕ → ℕ) : Prop :=
  ∃ C K : ℕ, ∀ i F, 1 ≤ F → f i F ≤ F * (C * (s i + 1) ^ K)

namespace FBound
variable {ι : Type*} {s g h : ι → ℕ} {f f' : ι → ℕ → ℕ}

theorem of_poly (hg : PolyBound s g) : FBound s fun i _ => g i := by
  obtain ⟨C, K, hg⟩ := hg
  exact ⟨C, K, fun i F hF => (hg i).trans (Nat.le_mul_of_pos_left _ hF)⟩

theorem base (hg : PolyBound s g) : FBound s fun i F => F * g i := by
  obtain ⟨C, K, hg⟩ := hg
  exact ⟨C, K, fun i F _ => Nat.mul_le_mul_left F (hg i)⟩

theorem add (hf : FBound s f) (hf' : FBound s f') : FBound s fun i F => f i F + f' i F := by
  obtain ⟨C, K, hf⟩ := hf
  obtain ⟨C', K', hf'⟩ := hf'
  refine ⟨C + C', K + K', fun i F hF => (Nat.add_le_add (hf i F hF) (hf' i F hF)).trans ?_⟩
  have h1 : (s i + 1) ^ K ≤ (s i + 1) ^ (K + K') := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (s i + 1) ^ K' ≤ (s i + 1) ^ (K + K') := Nat.pow_le_pow_right (by omega) (by omega)
  rw [← mul_add, add_mul]
  exact Nat.mul_le_mul_left F (Nat.add_le_add (Nat.mul_le_mul_left C h1) (Nat.mul_le_mul_left C' h2))

theorem mul_poly (hf : FBound s f) (hg : PolyBound s g) : FBound s fun i F => f i F * g i := by
  obtain ⟨C, K, hf⟩ := hf
  obtain ⟨C', K', hg⟩ := hg
  refine ⟨C * C', K + K', fun i F hF => (Nat.mul_le_mul (hf i F hF) (hg i)).trans (le_of_eq ?_)⟩
  rw [pow_add]; ring

theorem poly_mul (hf : FBound s f) (hg : PolyBound s g) : FBound s fun i F => g i * f i F := by
  simpa only [mul_comm] using hf.mul_poly hg

theorem sumDepth (q : ℕ) (hg : PolyBound s g) (hh : PolyBound s h) (hf : FBound s f) :
    FBound s fun i F => GibbsDepth.sumDepth q (Blocks.indexSize (g i)) (h i) (f i F) :=
  (of_poly ((PolyBound.const 2).mul (hg.synthDepth q 0))).add
    (hf.mul_poly ((hh.add (.const 1)).mul (hg.synthDepth q 2)))

theorem sumDepth_two (q : ℕ) (hh : PolyBound s h) (hf : FBound s f) :
    FBound s fun i F => GibbsDepth.sumDepth q 2 (h i) (f i F) :=
  (of_poly (PolyBound.const _)).add (hf.mul_poly ((hh.add (.const 1)).mul (.const _)))

theorem prodDepth (hg : PolyBound s g) (hh : PolyBound s h) (hf : FBound s f) :
    FBound s fun i F => GibbsDepth.prodDepth (h i) (Blocks.indexSize (g i)) (f i F) :=
  hf.add (of_poly ((hg.two_pow_indexSize.mono fun _ => Nat.sub_le _ _).mul
    (((PolyBound.const 2).mul ((hh.add hg.indexSize).pow 2)).add (.const 2))))

end FBound

/-- The number of spins of an index register grows like the logarithm. -/
theorem indexSize_add_le (N c : ℕ) : indexSize (N + c) ≤ (c + 1) * (Nat.log 2 (N + 2) + 1) := by
  have h1 : N + c + 2 ≤ 2 ^ (Nat.log 2 (N + 2) + 1 + c) := by
    have h2 : N + 2 < 2 ^ (Nat.log 2 (N + 2) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h3 : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
    calc N + c + 2 ≤ (N + 2) * (c + 1) := by nlinarith
      _ ≤ 2 ^ (Nat.log 2 (N + 2) + 1) * 2 ^ c := Nat.mul_le_mul h2.le h3
      _ = _ := by rw [← pow_add]
  calc indexSize (N + c) ≤ Nat.log 2 (N + 2) + 1 + c := Nat.clog_le_of_le_pow h1
    _ ≤ (c + 1) * (Nat.log 2 (N + 2) + 1) := by nlinarith [Nat.zero_le (Nat.log 2 (N + 2))]

/-- The synthesis on `m` digits is a polynomial in `q ^ m`. -/
theorem synthDepth_le_pow {q : ℕ} (hq : 2 ≤ q) (m c : ℕ) :
    synthDepth q (m + c) ≤ (144 * q ^ 2) ^ c * (q ^ m) ^ 10 := by
  have h1 : 144 * q ^ 2 ≤ q ^ 10 := by
    have h2 : 144 ≤ q ^ 8 := le_trans (by norm_num) (Nat.pow_le_pow_left hq 8)
    calc 144 * q ^ 2 ≤ q ^ 8 * q ^ 2 := Nat.mul_le_mul_right _ h2
      _ = q ^ 10 := by rw [← pow_add]
  calc synthDepth q (m + c) = (144 * q ^ 2) ^ c * (144 * q ^ 2) ^ m := by rw [synthDepth, pow_add, mul_comm]
    _ ≤ (144 * q ^ 2) ^ c * (q ^ 10) ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 m)
    _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm 10 m]

/-- The sizes of one visit: the patch, the region, the digits of the new message, of the old seed, and of the
seeds of the two codes, the label digits, the work of the given blocks, and the numbers of gates. -/
structure Sizes where
  v : ℕ
  u : ℕ
  r : ℕ
  e : ℕ
  d₁ : ℕ
  d₂ : ℕ
  m : ℕ
  w₀ : ℕ
  n₁ : ℕ
  n₂ : ℕ

namespace Sizes

/-- The total size. The label digits enter through `q ^ m`. -/
def tot (q : ℕ) (i : Sizes) : ℕ := i.v + i.u + i.r + i.e + i.d₁ + i.d₂ + q ^ i.m + i.w₀ + i.n₁ + i.n₂

/-- The work and the depth of the block of `L t`. -/
def wL (i : Sizes) : ℕ := gopWork i.n₂ i.w₀ + (encWork 5 i.m i.d₂ + i.u + 1) + 1

def dL (q : ℕ) (i : Sizes) (F : ℕ) : ℕ :=
  gopDepth q i.v i.n₂ (F * i.w₀) i.w₀ + colDepth q 5 i.m i.u (i.d₂ + i.r) + 1

/-- The work and the depth of the block of `M t` for the accuracy `2 ^ (-N)`. -/
def wM (i : Sizes) (N : ℕ) : ℕ :=
  gopWork i.n₁ i.w₀ + (i.e + ((encWork 5 i.m i.d₁ + i.u + 1) +
    ((i.u + i.u) * 2 + (i.u + i.u) * (i.m + 2) + (i.w₀ + indexSize (N + 3) + indexSize (N + 3))))) + 1

def dM (q : ℕ) (i : Sizes) (N F : ℕ) : ℕ :=
  gopDepth q i.v i.n₁ (F * i.w₀) i.w₀ + (colDepth q 5 i.m i.u (i.d₁ + (i.e + i.r)) +
    (ampDepth q i.m i.u (i.e + i.r) (F * i.w₀) i.w₀ (N + 3) (indexSize (N + 3)) + 1)) + 1

/-- The work and the depth for the exact columns at `t = 0`. -/
def w₀₀ (i : Sizes) : ℕ := i.e + (encWork 5 i.m (i.d₁ + i.d₂) + 1)

def d₀₀ (q : ℕ) (i : Sizes) : ℕ :=
  encDepth q 5 i.m i.u (i.d₂ + i.r) + encDepth q 5 i.m i.u (i.d₁ + (i.e + i.r)) + (2 * i.u ^ 2 + 2) + 1

/-- The depth of the difference of the values at one and at zero, from blocks with depth `d` and work `w`. -/
def subDepth (q : ℕ) (i : Sizes) (N d w : ℕ) : ℕ :=
  sumDepth q (indexSize (N + 5)) (i.r + i.v + (w + 2)) ((N + 5) * sumDepth q 2 (i.r + i.v + w) (d + d)) + 1

def subWork (N w : ℕ) : ℕ := w + 2 + indexSize (N + 5) + 1

/-- All depths. -/
def depth (q : ℕ) (i : Sizes) (N F : ℕ) : ℕ :=
  i.dL q F + i.dM q N F + i.d₀₀ q + i.subDepth q N (i.dL q F) i.wL + i.subDepth q N (i.dM q (N + 4) F)
      (i.wM (N + 4))

/-- All works. -/
def work (i : Sizes) (N : ℕ) : ℕ :=
  i.wL + i.wM N + i.w₀₀ + subWork N i.wL + subWork N (i.wM (N + 4))

/-- **All depths are `F` times a polynomial** in the total size and in `N`. -/
theorem exists_depth_bound {q : ℕ} (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (i : Sizes) (N F : ℕ), 1 ≤ F →
    i.depth q N F ≤ F * (C * (i.tot q + N + 1) ^ K) := by
  let s : Sizes × ℕ → ℕ := fun p => p.1.tot q + p.2
  have hc := fun c => PolyBound.const (s := s) c
  have hv : PolyBound s fun p => p.1.v := .of_le fun p => by simp only [s, tot]; omega
  have hu : PolyBound s fun p => p.1.u := .of_le fun p => by simp only [s, tot]; omega
  have hr : PolyBound s fun p => p.1.r := .of_le fun p => by simp only [s, tot]; omega
  have he : PolyBound s fun p => p.1.e := .of_le fun p => by simp only [s, tot]; omega
  have hd₁ : PolyBound s fun p => p.1.d₁ := .of_le fun p => by simp only [s, tot]; omega
  have hd₂ : PolyBound s fun p => p.1.d₂ := .of_le fun p => by simp only [s, tot]; omega
  have hz : PolyBound s fun p => q ^ p.1.m := .of_le fun p => by simp only [s, tot]; omega
  have hm : PolyBound s fun p => p.1.m := hz.mono fun p => (Nat.lt_pow_self (by omega)).le
  have hw₀ : PolyBound s fun p => p.1.w₀ := .of_le fun p => by simp only [s, tot]; omega
  have hn₁ : PolyBound s fun p => p.1.n₁ := .of_le fun p => by simp only [s, tot]; omega
  have hn₂ : PolyBound s fun p => p.1.n₂ := .of_le fun p => by simp only [s, tot]; omega
  have hN : PolyBound s fun p => p.2 := .of_le fun p => by simp only [s]; omega
  have hsyn : PolyBound s fun p => synthDepth q (p.1.m + 4) :=
    ((hc _).mul (hz.pow 10)).mono fun p => synthDepth_le_pow hq p.1.m 4
  have hd₀ : FBound s fun p F => F * p.1.w₀ := .base hw₀
  have hN3 := hN.add (hc 3)
  have hclog : ∀ {g : Sizes × ℕ → ℕ}, PolyBound s g → PolyBound s fun p => Nat.clog 2 (g p) := fun {g} hg =>
    hg.indexSize.mono fun p => Nat.clog_mono_right 2 (Nat.le_add_right _ 2)
  -- the pieces
  have hsite : ∀ {a : Sizes × ℕ → ℕ}, PolyBound s a → PolyBound s fun p => siteDepth 5 p.1.m (a p) :=
      fun ha =>
    (((hc 2).mul (hm.pow 2)).add (hc 1)).add ((((hc 5).add (hc 1)).add (hm.add (hc 2))).mul (ha.add (hc 1)))
  have henc : ∀ {a : Sizes × ℕ → ℕ}, PolyBound s a → PolyBound s fun p => encDepth q 5 p.1.m p.1.u (a p) :=
      fun ha =>
    ((ha.mul (hu.add (hc 1))).add (hu.mul (((hc 2).mul (hsite ha)).add (hc _)))).add (hc 1)
  have hcol : ∀ {a : Sizes × ℕ → ℕ}, PolyBound s a → PolyBound s fun p => colDepth q 5 p.1.m p.1.u (a p) :=
      fun ha =>
    (((ha.mul (hu.add (hc 1))).add (hu.mul (((hc 2).mul (hsite ha)).add (hc _)))).add (hc 1)).add
      (((hc 2).mul (hu.pow 2)).add (hc 2))
  have hlab : ∀ {a : Sizes × ℕ → ℕ}, PolyBound s a → PolyBound s fun p =>
      labDepth q p.1.m (p.1.u + p.1.u) (a p) := fun ha =>
    ((hu.add hu).mul hsyn).add (((hu.add hu).mul (hm.add (hc 2))).mul (ha.add (hc 1)))
  have hgop : ∀ {n : Sizes × ℕ → ℕ}, PolyBound s n → FBound s fun p F =>
      gopDepth q p.1.v (n p) (F * p.1.w₀) p.1.w₀ := fun hn =>
    (((FBound.sumDepth_two q (hv.add hw₀) hd₀).poly_mul hn)).add (.of_poly (((hc 2).mul hn).mul
      (((hc 2).mul (((hw₀.add (hc 2)).add (hclog hn)).pow 2)).add (hc 2))))
  have hamp : FBound s fun p F => ampDepth q p.1.m p.1.u (p.1.e + p.1.r) (F * p.1.w₀) p.1.w₀ (p.2 + 3)
      (indexSize (p.2 + 3)) :=
    ((FBound.of_poly (hlab (he.add hr))).add (FBound.sumDepth q hN3 (((hu.mul (hc 2)).add (hu.mul (hc 2))).add
      (hw₀.add hN3.indexSize)) ((FBound.prodDepth hN3 hw₀ (hd₀.poly_mul hN3)).poly_mul hN3))).add
        (.of_poly (hlab (he.add hr)))
  have hencW : ∀ {d : Sizes × ℕ → ℕ}, PolyBound s d → PolyBound s fun p => encWork 5 p.1.m (d p) := fun hd =>
    hd.add (((hc 5).add (hc 1)).add ((hm.add (hc 2)).add (hc 1)))
  have hwL : PolyBound s fun p => p.1.wL :=
    ((((hw₀.add (hc 2)).add (hclog hn₂))).add (((hencW hd₂).add hu).add (hc 1))).add (hc 1)
  have hwM : ∀ {n : Sizes × ℕ → ℕ}, PolyBound s n → PolyBound s fun p => p.1.wM (n p) := fun hn =>
    (((hw₀.add (hc 2)).add (hclog hn₁)).add (he.add ((((hencW hd₁).add hu).add (hc 1)).add
      ((((hu.add hu).mul (hc 2)).add ((hu.add hu).mul (hm.add (hc 2)))).add
        ((hw₀.add (hn.add (hc 3)).indexSize).add (hn.add (hc 3)).indexSize))))).add (hc 1)
  have hdL : FBound s fun p F => p.1.dL q F :=
    ((hgop hn₂).add (.of_poly (hcol (hd₂.add hr)))).add (.of_poly (hc 1))
  have hdM : ∀ {n : Sizes × ℕ → ℕ}, PolyBound s n → FBound s fun p F => p.1.dM q (n p) F := fun {n} hn => by
    have hn3 := hn.add (hc 3)
    have hamp' : FBound s fun p F => ampDepth q p.1.m p.1.u (p.1.e + p.1.r) (F * p.1.w₀) p.1.w₀ (n p + 3)
        (indexSize (n p + 3)) :=
      ((FBound.of_poly (hlab (he.add hr))).add
        (FBound.sumDepth q hn3 (((hu.mul (hc 2)).add (hu.mul (hc 2))).add
        (hw₀.add hn3.indexSize)) ((FBound.prodDepth hn3 hw₀ (hd₀.poly_mul hn3)).poly_mul hn3))).add
          (.of_poly (hlab (he.add hr)))
    exact ((hgop hn₁).add ((FBound.of_poly (hcol (hd₁.add (he.add hr)))).add
      (hamp'.add (.of_poly (hc 1))))).add
      (.of_poly (hc 1))
  have hd₀₀ : PolyBound s fun p => p.1.d₀₀ q :=
    (((henc (hd₂.add hr)).add (henc (hd₁.add (he.add hr)))).add (((hc 2).mul (hu.pow 2)).add (hc 2))).add
      (hc 1)
  have hsub : ∀ {f : Sizes × ℕ → ℕ → ℕ} {w : Sizes × ℕ → ℕ}, FBound s f → PolyBound s w →
      FBound s fun p F => p.1.subDepth q p.2 (f p F) (w p) := fun hf hw =>
    (FBound.sumDepth q (hN.add (hc 5)) ((hr.add hv).add (hw.add (hc 2)))
      ((FBound.sumDepth_two q ((hr.add hv).add hw) (hf.add hf)).poly_mul (hN.add (hc 5)))).add
        (.of_poly (hc 1))
  have hall : FBound s fun p F => p.1.depth q p.2 F :=
    (((hdL.add (hdM hN)).add (.of_poly hd₀₀)).add (hsub hdL hwL)).add
      (hsub (hdM (hN.add (hc 4))) (hwM (hN.add (hc 4))))
  obtain ⟨C, K, h⟩ := hall
  exact ⟨C, K, fun i N F hF => h (i, N) F hF⟩

/-- **All works are polynomials** in the total size, times the logarithm of `N`. -/
theorem exists_work_bound {q : ℕ} (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (i : Sizes) (N : ℕ),
    i.work N ≤ C * (i.tot q + 1) ^ K * (Nat.log 2 (N + 2) + 1) := by
  let s : Sizes → ℕ := fun i => i.tot q
  have hc := fun c => PolyBound.const (s := s) c
  have hu : PolyBound s fun i => i.u := .of_le fun i => by simp only [s, tot]; omega
  have he : PolyBound s fun i => i.e := .of_le fun i => by simp only [s, tot]; omega
  have hd₁ : PolyBound s fun i => i.d₁ := .of_le fun i => by simp only [s, tot]; omega
  have hd₂ : PolyBound s fun i => i.d₂ := .of_le fun i => by simp only [s, tot]; omega
  have hz : PolyBound s fun i => q ^ i.m := .of_le fun i => by simp only [s, tot]; omega
  have hm : PolyBound s fun i => i.m := hz.mono fun i => (Nat.lt_pow_self (by omega)).le
  have hw₀ : PolyBound s fun i => i.w₀ := .of_le fun i => by simp only [s, tot]; omega
  have hn₁ : PolyBound s fun i => i.n₁ := .of_le fun i => by simp only [s, tot]; omega
  have hn₂ : PolyBound s fun i => i.n₂ := .of_le fun i => by simp only [s, tot]; omega
  have hclog : ∀ {g : Sizes → ℕ}, PolyBound s g → PolyBound s fun i => Nat.clog 2 (g i) := fun {g} hg =>
    hg.indexSize.mono fun i => Nat.clog_mono_right 2 (Nat.le_add_right _ 2)
  have hencW : ∀ {d : Sizes → ℕ}, PolyBound s d → PolyBound s fun i => encWork 5 i.m (d i) := fun hd =>
    hd.add (((hc 5).add (hc 1)).add ((hm.add (hc 2)).add (hc 1)))
  have hwL : PolyBound s fun i => i.wL :=
    ((((hw₀.add (hc 2)).add (hclog hn₂))).add (((hencW hd₂).add hu).add (hc 1))).add (hc 1)
  -- the part of `wM` without the accuracy
  let g : Sizes → ℕ := fun i => gopWork i.n₁ i.w₀ + (i.e + ((encWork 5 i.m i.d₁ + i.u + 1) +
    ((i.u + i.u) * 2 + (i.u + i.u) * (i.m + 2) + i.w₀))) + 1
  have hg : PolyBound s g :=
    (((hw₀.add (hc 2)).add (hclog hn₁)).add (he.add ((((hencW hd₁).add hu).add (hc 1)).add
      ((((hu.add hu).mul (hc 2)).add ((hu.add hu).mul (hm.add (hc 2)))).add hw₀)))).add (hc 1)
  have hwM : ∀ (i : Sizes) N, i.wM N = g i + 2 * indexSize (N + 3) := fun i N => by simp only [wM, g]; ring
  have hw₀₀ : PolyBound s fun i => i.w₀₀ := he.add ((hencW (hd₁.add hd₂)).add (hc 1))
  obtain ⟨C, K, h⟩ := ((((hc 2).mul hwL).add ((hc 2).mul hg)).add hw₀₀).add (hc 42)
  refine ⟨C, K, fun i N => ?_⟩
  have h1 := h i
  dsimp only at h1
  have hI3 := indexSize_add_le N 3
  have hI5 := indexSize_add_le N 5
  have hI7 := indexSize_add_le N 7
  have hT : 1 ≤ Nat.log 2 (N + 2) + 1 := Nat.succ_pos _
  set T := Nat.log 2 (N + 2) + 1 with hTdef
  have h2 : i.work N = 2 * i.wL + 2 * g i + i.w₀₀ + 2 * indexSize (N + 3) + 2 * indexSize (N + 7) +
      2 * indexSize (N + 5) + 6 := by
    simp only [work, subWork, hwM]
    ring_nf
  rw [h2]
  calc _ ≤ (2 * i.wL + 2 * g i + i.w₀₀ + 42) * T := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_right _ h1

/-- **One exponent for all costs**, if the total size is a polynomial in `X`. -/
theorem exists_exponent {q : ℕ} (hq : 2 ≤ q) (A B : ℕ) : ∃ Q : ℕ, ∀ (i : Sizes) (X N F : ℕ), 1 ≤ F →
    i.tot q + 1 ≤ A * (X + 1) ^ B → i.depth q N F ≤ visitDepth Q X F N ∧ i.work N ≤ visitWork Q X N := by
  obtain ⟨C, K, hd⟩ := exists_depth_bound hq
  obtain ⟨C', K', hw⟩ := exists_work_bound hq
  refine ⟨C * (A + 1) ^ K + C' * A ^ K' + (B + 1) * K + B * K', fun i X N F hF hi => ⟨?_, ?_⟩⟩
  · have h1 : i.tot q + N + 1 ≤ (A + 1) * (X + N + 1) ^ (B + 1) := by
      have h2 : (X + 1) ^ B ≤ (X + N + 1) ^ (B + 1) :=
        (Nat.pow_le_pow_left (by omega) B).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have h3 : N ≤ (X + N + 1) ^ (B + 1) := by
        calc N ≤ (X + N + 1) ^ 1 := by rw [pow_one]; omega
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
      calc i.tot q + N + 1 = (i.tot q + 1) + N := by ring
        _ ≤ A * (X + N + 1) ^ (B + 1) + 1 * (X + N + 1) ^ (B + 1) := by
            rw [one_mul]; exact Nat.add_le_add (hi.trans (Nat.mul_le_mul_left A h2)) h3
        _ = _ := by ring
    refine (hd i N F hF).trans (Nat.mul_le_mul_left F ?_)
    calc C * (i.tot q + N + 1) ^ K ≤ C * ((A + 1) * (X + N + 1) ^ (B + 1)) ^ K :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 K)
      _ = C * (A + 1) ^ K * (X + N + 1) ^ ((B + 1) * K) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  · refine (hw i N).trans (Nat.mul_le_mul_right _ ?_)
    calc C' * (i.tot q + 1) ^ K' ≤ C' * (A * (X + 1) ^ B) ^ K' :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi K')
      _ = C' * A ^ K' * (X + 1) ^ (B * K') := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

end Sizes

/-! ### Numbers -/

section Numbers
variable {X : ℕ} {c μ : ℝ}

/-- The graded deviation of a gate is small on the disc of radius `X ^ μ`. -/
theorem gate_bound (hX : 1 ≤ X) (hc : 0 < c) (hμ1 : μ ≤ 1) (hμc : μ ≤ c / 2)
    (hXc : 20 / c ≤ (X : ℝ) ^ (1 / 8 : ℝ)) {E : Type*} (len : E → ℕ) (e : E) {t : ℂ}
      (ht : ‖t‖ ≤ (X : ℝ) ^ μ) :
    ‖t‖ ^ deg X len e * sizeBound c X (len e) ≤ (X : ℝ) ^ (-10 : ℝ) := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  rw [deg, sizeBound]
  split_ifs with h
  · rw [pow_one]
    calc ‖t‖ * (X : ℝ) ^ (-100 : ℝ) ≤ (X : ℝ) ^ μ * (X : ℝ) ^ (-100 : ℝ) := by gcongr
      _ = (X : ℝ) ^ (μ + -100) := (Real.rpow_add hX0 _ _).symm
      _ ≤ (X : ℝ) ^ (-10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  · rw [not_lt] at h
    have h1 : Real.exp (-c * (len e) * Real.log X) = (X : ℝ) ^ (-c * (len e)) := by
      rw [Real.rpow_def_of_pos hX0, mul_comm]
    have h2 : ‖t‖ ^ len e ≤ (X : ℝ) ^ (μ * (len e)) := by
      rw [Real.rpow_mul hX0.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (norm_nonneg _) ht _
    have h3 : 20 ≤ c * (len e) := by
      have h4 := hXc.trans h
      rwa [div_le_iff₀ hc, mul_comm] at h4
    rw [h1]
    calc ‖t‖ ^ len e * (X : ℝ) ^ (-c * (len e)) ≤ (X : ℝ) ^ (μ * (len e)) * (X : ℝ) ^
        (-c * (len e)) := by gcongr
      _ = (X : ℝ) ^ (μ * (len e) + -c * (len e)) := (Real.rpow_add hX0 _ _).symm
      _ ≤ (X : ℝ) ^ (-10 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
          have h5 : μ * (len e) ≤ c / 2 * (len e) := mul_le_mul_of_nonneg_right hμc (Nat.cast_nonneg _)
          linarith

theorem exp_small {x : ℝ} (hx : x ≤ 1 / 20) : Real.exp x ≤ 11 / 10 := by
  have h1 : Real.exp x ≤ Real.exp (1 / 20) := Real.exp_le_exp.mpr hx
  have h2 := Real.exp_bound' (x := 1 / 20) (by norm_num) (by norm_num) (n := 2) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  linarith

/-- The scale of the graded product of the gates. -/
theorem gates_scale (hX : 2 ≤ X) {n : ℕ} (hn : n ≤ X ^ 4) : (1 + (X : ℝ) ^ (-10 : ℝ)) ^ n ≤ 11 / 10 := by
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have h1 : (1 + (X : ℝ) ^ (-10 : ℝ)) ^ n ≤ Real.exp (n * (X : ℝ) ^ (-10 : ℝ)) := by
    rw [mul_comm, Real.exp_mul, Real.rpow_natCast]
    refine pow_le_pow_left₀ (by positivity) ?_ n
    rw [add_comm]
    exact Real.add_one_le_exp _
  refine h1.trans (exp_small ?_)
  have h2 : (n : ℝ) ≤ (X : ℝ) ^ (4 : ℝ) := by
    have : (n : ℝ) ≤ ((X ^ 4 : ℕ) : ℝ) := by exact_mod_cast hn
    refine this.trans (le_of_eq ?_)
    push_cast
    exact_mod_cast (Real.rpow_natCast (X : ℝ) 4).symm
  calc (n : ℝ) * (X : ℝ) ^ (-10 : ℝ) ≤ (X : ℝ) ^ (4 : ℝ) * (X : ℝ) ^ (-10 : ℝ) := by gcongr
    _ = (X : ℝ) ^ (-6 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
    _ ≤ (2 : ℝ) ^ (-6 : ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hX2 (by norm_num)
    _ ≤ 1 / 20 := by
        rw [Real.rpow_neg (by norm_num), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num

/-- The scale of the graded columns. -/
theorem columns_scale {q : ℕ} {C : ℝ} (hX : 2 ≤ X) (hXC : 40 * (q : ℝ) ^ 3 * C ≤ X) (hμ1 : μ ≤ 1)
    {ι : Type*} [Fintype ι]
    (hι : (Fintype.card ι : ℝ) ≤ C * X ^ 4) {η : ι → ℝ} (hη : ∀ x, |η x| ≤ (X : ℝ) ^ (-10 : ℝ)) :
    ∏ x, (1 + (X : ℝ) ^ μ * |η x| * (2 * (q : ℝ) ^ 3)) ≤ 11 / 10 := by
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  set b := (X : ℝ) ^ (-9 : ℝ) * (2 * (q : ℝ) ^ 3) with hb
  have hb0 : 0 ≤ b := by positivity
  have h1 : ∀ x, 1 + (X : ℝ) ^ μ * |η x| * (2 * (q : ℝ) ^ 3) ≤ Real.exp b := fun x => by
    have h2 : (X : ℝ) ^ μ * |η x| ≤ (X : ℝ) ^ (-9 : ℝ) := by
      calc (X : ℝ) ^ μ * |η x| ≤ (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-10 : ℝ) :=
            mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith) hμ1) (hη x) (abs_nonneg _)
              (by positivity)
        _ = (X : ℝ) ^ (-9 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
    calc 1 + (X : ℝ) ^ μ * |η x| * (2 * (q : ℝ) ^ 3) ≤ b + 1 := by
          rw [add_comm]; exact add_le_add_left (mul_le_mul_of_nonneg_right h2 (by positivity)) 1
      _ ≤ Real.exp b := Real.add_one_le_exp b
  calc ∏ x, (1 + (X : ℝ) ^ μ * |η x| * (2 * (q : ℝ) ^ 3)) ≤ ∏ _x : ι, Real.exp b :=
        prod_le_prod (fun x _ => by positivity) fun x _ => h1 x
    _ = Real.exp (Fintype.card ι * b) := by rw [prod_const, card_univ, ← Real.exp_nat_mul]
    _ ≤ 11 / 10 := by
        refine exp_small ?_
        have h3 : (X : ℝ) ^ 4 * (X : ℝ) ^ (-9 : ℝ) = (X : ℝ) ^ (-5 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hX0]; norm_num
        have h4 : (X : ℝ) ^ (-5 : ℝ) ≤ ((X : ℝ))⁻¹ := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hC0 : 0 ≤ C := by
          by_contra h
          push Not at h
          have h5 : C * (X : ℝ) ^ 4 < 0 := mul_neg_of_neg_of_pos h (by positivity)
          linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
        calc (Fintype.card ι : ℝ) * b ≤ C * X ^ 4 * b := mul_le_mul_of_nonneg_right hι hb0
          _ = 2 * (q : ℝ) ^ 3 * C * ((X : ℝ) ^ 4 * (X : ℝ) ^ (-9 : ℝ)) := by rw [hb]; ring
          _ ≤ 2 * (q : ℝ) ^ 3 * C * ((X : ℝ))⁻¹ := by rw [h3]; gcongr
          _ = (40 * (q : ℝ) ^ 3 * C) / X / 20 := by field_simp; ring
          _ ≤ 1 / 20 := by
              have : 40 * (q : ℝ) ^ 3 * C / X ≤ 1 := (div_le_one hX0).mpr hXC
              linarith

end Numbers

/-! ### The difference of two values of a holomorphic family -/

/-- **Small blocks from holomorphy.** Let `Φ` be holomorphic on the disc of radius `ρ`, with blocks at the
scale `2` for its values, up to small errors. Then `Φ 1 - Φ 0` has a block at the scale `24 / ρ`, up to a
small error. -/
theorem exists_sub_block {q : ℕ} [NeZero q] (hq : 2 ≤ q) {W : Type*} [Fintype W] [DecidableEq W]
    {Φ : ℂ → Op W q}
    {ρ : ℝ} (hρ : 4 ≤ ρ) (hdiff : ∀ t, ‖t‖ ≤ ρ → DifferentiableAt ℂ Φ t) {N d w : ℕ}
    (hb : ∀ t, ‖t‖ ≤ ρ → ∃ A : Op W q, HasBlock d w 2 A ∧ ‖A - Φ t‖ ≤ (1 / 2) ^ (N + 4))
      {α : ℝ} (hα : 24 / ρ ≤ α) :
    ∃ B : Op W q, HasBlock (sumDepth q (indexSize (N + 5)) (Fintype.card W + (w + 2))
        ((N + 5) * sumDepth q 2 (Fintype.card W + w) (d + d)) + 1) (w + 2 + indexSize (N + 5) + 1) α B ∧
      ‖B - (Φ 1 - Φ 0)‖ ≤ (1 / 2) ^ N := by
  have hρ0 : 0 < ρ := by linarith
  have h0ρ : ‖(0 : ℂ)‖ ≤ ρ := by rw [norm_zero]; exact hρ0.le
  have hsmall : ((1 : ℝ) / 2) ^ (N + 4) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  choose! A hA hAe using hb
  have hnorm : ∀ t, ‖t‖ ≤ ρ → ‖Φ t‖ ≤ 3 := fun t ht => by
    calc ‖Φ t‖ = ‖A t - (A t - Φ t)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖A t‖ + ‖A t - Φ t‖ := norm_sub_le _ _
      _ ≤ 2 + 1 := add_le_add (hA t ht).norm_le ((hAe t ht).trans hsmall)
      _ = 3 := by norm_num
  obtain ⟨a, ha, hs⟩ := exists_coeffs (F := fun t => Φ t - Φ 0) (T := ρ) (M := 6) hρ0
    (fun t ht => (hdiff t ht).sub_const _) fun t ht => by
      calc ‖Φ t - Φ 0‖ ≤ ‖Φ t‖ + ‖Φ 0‖ := norm_sub_le _ _
        _ ≤ 3 + 3 := add_le_add (hnorm t ht) (hnorm 0 h0ρ)
        _ = 6 := by norm_num
  have ha0 : a 0 = 0 := by
    have h1 := hs 0 (by rw [norm_zero]; exact hρ0)
    rw [sub_self] at h1
    have h2 := hasSum_single (f := fun n => (0 : ℂ) ^ n • a n) 0 fun n hn => by
      dsimp only
      rw [zero_pow hn, zero_smul]
    have h3 := h2.unique h1
    simpa using h3
  set τ := ρ / 2 with hτ
  have hτ2 : 2 ≤ τ := by rw [hτ]; linarith
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ((N + 5 : ℕ) : ℂ))) (N + 5) :=
    Complex.isPrimitiveRoot_exp (N + 5) (by omega)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ((N + 5 : ℕ) : ℂ)) with hζdef
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hpt : ∀ j : Fin (N + 5), ‖(τ : ℂ) * ζ ^ (j : ℕ)‖ = τ := fun j => by
    rw [norm_mul, norm_pow, hζ1, one_pow, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hptρ : ∀ j : Fin (N + 5), ‖(τ : ℂ) * ζ ^ (j : ℕ)‖ ≤ ρ := fun j => by rw [hpt, hτ]; linarith
  have hF : ∀ j : Fin (N + 5), HasBlock (sumDepth q 2 (Fintype.card W + w) (d + d)) (w + 2) 6
      (A ((τ : ℂ) * ζ ^ (j : ℕ)) - A 0) := fun j => by
    have h1 := HasBlock.sum hq (ι := Fin 2) (w := w) (D := ![d, d]) (β := ![2, 2])
      (B := ![A ((τ : ℂ) * ζ ^ (j : ℕ)), A 0]) (fun i => by
        fin_cases i
        · exact hA _ (hptρ j)
        · exact hA 0 h0ρ) (c := ![1, -1]) (α := 6) (by norm_num) (by simp [Fin.sum_univ_two]; norm_num)
            (m := 2) (by simp)
    simpa [Fin.sum_univ_two, sub_eq_add_neg] using h1
  obtain ⟨B, hB, hBe⟩ := HasBlock.of_order hq hτ2 (a := 6) (δ := (1 / 2) ^ (N + 3)) (by norm_num) (n₀ := 1)
    (M := N + 5) (m := indexSize (N + 5)) (by omega) (indexSize_spec _) hζ (A := a) (fun k => by
      have h2 : 2 * τ = ρ := by rw [hτ]; ring
      rw [h2]
      exact (ha k).trans_eq (div_eq_mul_inv _ _)) (fun k hk => by
        rw [show k = 0 by omega]; exact ha0) hF fun j => by
      have h1 := (hs ((τ : ℂ) * ζ ^ (j : ℕ)) (by rw [hpt, hτ]; linarith)).tsum_eq
      rw [h1]
      have h2 : A ((τ : ℂ) * ζ ^ (j : ℕ)) - A 0 - (Φ ((τ : ℂ) * ζ ^ (j : ℕ)) - Φ 0) =
          (A ((τ : ℂ) * ζ ^ (j : ℕ)) - Φ ((τ : ℂ) * ζ ^ (j : ℕ))) - (A 0 - Φ 0) := by abel
      rw [h2]
      refine (norm_sub_le _ _).trans ((add_le_add (hAe _ (hptρ j)) (hAe 0 h0ρ)).trans (le_of_eq ?_))
      rw [pow_succ]; ring
  have h1 := (hs 1 (by rw [norm_one]; linarith)).tsum_eq
  simp only [one_pow, one_smul] at h1
  rw [h1] at hBe
  refine ⟨B, (hB.mono_scale hq (α' := α) ?_).mono le_rfl le_rfl, hBe.trans ?_⟩
  · refine le_trans (le_of_eq ?_) hα
    rw [hτ, pow_one, inv_div]
    ring
  · have h3 : (τ ^ 1)⁻¹ ≤ 1 / 2 := by
      rw [pow_one, one_div]
      exact inv_anti₀ (by norm_num) hτ2
    have h4 : 0 ≤ ((1 : ℝ) / 2) ^ N := by positivity
    calc 2 * (τ ^ 1)⁻¹ * (1 / 2) ^ (N + 3) + 2 * 6 * (1 / 2) ^ (N + 5) ≤
          2 * (1 / 2) * (1 / 2) ^ (N + 3) + 2 * 6 * (1 / 2) ^ (N + 5) := by gcongr
      _ = (1 / 2) ^ N * (1 / 2) := by rw [pow_add, pow_add]; ring
      _ ≤ (1 / 2) ^ N := by linarith

/-! ### Codes, frames and gates -/

/-- The digits of the seed and of the message of a code are at most as many as the storage sites. -/
theorem card_digits_le {q : ℕ} [NeZero q] (hq : 2 ≤ q) {V D Y : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    [DecidableEq D] [Fintype Y] {J : ℕ} {U : Finset V} {good : Finset V → Prop} (c : Code q V D Y J U good) :
    Fintype.card D + Fintype.card Y ≤ #U := by
  classical
  haveI : Fact (1 < q) := ⟨hq⟩
  let φ : (D ⊕ Y → ZMod q) → U → ZMod q := fun v x => (c.G *ᵥ v) (x, 0)
  have hφ : Function.Injective φ := fun v v' h => by
    by_contra hne
    obtain ⟨x, hx, -, h1⟩ := c.far ∅ c.good_empty (v - v') (sub_ne_zero.mpr hne)
    refine h1 ?_
    rw [mulVec_sub, Pi.sub_apply, sub_eq_zero]
    exact congrFun h ⟨x, hx⟩
  have h1 := Fintype.card_le_of_injective φ hφ
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_sum, Fintype.card_coe] at h1
  exact (Nat.pow_le_pow_iff_right (by omega)).mp h1

theorem gradedData_mono {q : ℕ} [NeZero q] {V Z : Type*} [DecidableEq V] {U : Finset V}
    {w : V → Fin q} {η : V → ℝ}
    {R₀ R₁ : V → Z → Matrix (Fin q) (Fin q) ℂ} {τ τ' : ℝ} (h : GradedData U w η R₀ R₁ τ) (h0 : 0 ≤ τ')
      (hτ : τ' ≤ τ) :
    GradedData U w η R₀ R₁ τ' where
  eta x hx := by
    refine le_trans ?_ (h.eta x hx)
    rw [mul_pow, mul_pow]
    gcongr
  mat x hx z := by
    refine le_trans ?_ (h.mat x hx z)
    gcongr
  herm₀ := h.herm₀
  herm₁ := h.herm₁
  trace₀ := h.trace₀
  trace₁ := h.trace₁

section Gop
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {E : Type*} (gate : E → Gate V q)
    (len : E → ℕ) (X : ℕ)

theorem gopT_zero {l : List E} (hl : ∀ e ∈ l, 1 ≤ len e) : gopT gate len X l 0 = 1 := by
  rw [gopT]
  refine List.prod_eq_one fun A hA => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hA
  have h1 : deg X len e ≠ 0 := by
    have := hl e he
    rw [deg]
    split_ifs <;> omega
  rw [zero_pow h1, zero_smul, add_zero]

theorem differentiable_gopT (l : List E) : Differentiable ℂ (gopT gate len X l) := by
  induction l with
  | nil => exact differentiable_const (1 : Op V q)
  | cons e l ih =>
    have h1 : gopT gate len X (e :: l) = fun t => (1 + (t ^ deg X len e) • ((gate e).op - 1)) *
      gopT gate len X l t := by
      funext t
      simp [gopT]
    rw [h1]
    exact (((differentiable_id.pow _).smul_const _).const_add _).mul ih

end Gop

theorem differentiableAt_extendOp {q : ℕ} {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W]
    (e : V ↪ W) {Φ : ℂ → Op V q} {t : ℂ} (h : DifferentiableAt ℂ Φ t) :
    DifferentiableAt ℂ (fun t => extendOp e (Φ t)) t := by
  let f : Op V q →ₗ[ℂ] Op W q := ⟨⟨fun A => extendOp e A, fun A B => map_add _ A B⟩,
      fun z A => map_smul _ z A⟩
  exact (LinearMap.toContinuousLinearMap f).differentiableAt.comp t h

/-! ### Columns on the patch -/

section Region
variable {q : ℕ} [NeZero q] {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R]
    {I : Finset V}

theorem map_region_inr : ((univ : Finset I).map (Function.Embedding.inr : I ↪ R ⊕ I)).map (regionEmb R I) =
    I.map (Function.Embedding.inr : V ↪ R ⊕ V) := by
  ext x
  simp only [mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, y.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨.inr ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩

theorem map_region_inl : ((univ : Finset R).map (Function.Embedding.inl : R ↪ R ⊕ I)).map (regionEmb R I) =
    univ.map (Function.Embedding.inl : R ↪ R ⊕ V) := by
  ext x
  simp only [mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨.inl y, ⟨y, rfl⟩, rfl⟩

theorem extend_region_proj (Z : Finset (R ⊕ I)) : (extendOp (regionEmb R I) (letterProj Z 0) : Op (R ⊕ V) q) =
    letterProj (Z.map (regionEmb R I)) 0 := extendOp_letterProj (regionEmb R I) Z 0

/-- Orthonormal columns give a partial isometry from the blank region. -/
theorem region_gram {T : Op (R ⊕ I) q} (h : Tᴴ * T = letterProj (univ.map Function.Embedding.inr) 0) :
    (extendOp (regionEmb R I) T)ᴴ * extendOp (regionEmb R I) T =
      letterProj (I.map (Function.Embedding.inr : V ↪ R ⊕ V)) 0 := by
  rw [← extendOp_star, ← map_mul, h, extend_region_proj, map_region_inr]

theorem region_orthogonal {T T' : Op (R ⊕ I) q} (h : Tᴴ * T' = 0) :
    (extendOp (regionEmb R I) T)ᴴ * extendOp (regionEmb R I) T' = (0 : Op (R ⊕ V) q) := by
  rw [← extendOp_star, ← map_mul, h, map_zero]

theorem region_eq {C : Matrix (Word I q) (Word R q) ℂ} : extendOp (regionEmb R I) (transferOp C) =
    letterProj (univ.map (Function.Embedding.inl : R ↪ R ⊕ V)) 0 * extendOp (regionEmb R I) (transferOp C) *
      letterProj (I.map (Function.Embedding.inr : V ↪ R ⊕ V)) 0 := by
  conv_lhs => rw [transferOp_eq C]
  rw [map_mul, map_mul, extend_region_proj, extend_region_proj, map_region_inl, map_region_inr]

/-- Columns that vanish at all words without the letter `b` at the site `x`. -/
theorem letterProj_transferOp_of {C : Matrix (Word I q) (Word R q) ℂ} {x : I} {b : Fin q}
    (h1 : ∀ w y, w x ≠ b → C w y = 0) : letterProj {.inr x} (fun _ => b) * transferOp C = transferOp C := by
  ext i j
  rw [letterProj, diagonal_mul]
  split_ifs with h
  · rw [one_mul]
  · rw [zero_mul, transferOp, mul_apply, sum_eq_zero fun y _ => ?_]
    rw [mul_apply, sum_eq_zero fun w _ => ?_, zero_mul]
    by_cases hw : w x = b
    · have h2 : addWord (Function.Embedding.inr : I ↪ R ⊕ I) 0 i w = 0 := by
        rw [addWord, submatrix_apply, id, one_apply, if_neg]
        rintro rfl
        refine h fun s hs => ?_
        rw [mem_singleton.mp hs]
        exact (fillWord_apply _ _ _ x).trans hw
      rw [h2, zero_mul]
    · rw [h1 w y hw, mul_zero]

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The columns collected over the old seed with amplitudes one are orthonormal. -/
theorem charCol_gram {v : Word (S ⊕ R) q → Word I q → ℂ} (k : Word S q)
    (hv : (of fun w y => v y w : Matrix (Word I q) (Word (S ⊕ R) q) ℂ)ᴴ * (of fun w y => v y w) = 1) :
    (of fun w y => charCol I v (fun _ _ => 1) k y w : Matrix (Word I q) (Word R q) ℂ)ᴴ *
      (of fun w y => charCol I v (fun _ _ => 1) k y w) = 1 := by
  have h1 := charCol_eq v (fun _ => (1 : ℂ)) k
  have hone : (diagonal fun _ => (1 : ℂ) : Op (S ⊕ R) q) = 1 := diagonal_one
  rw [hone, Matrix.one_mul] at h1
  rw [h1]
  have hP : (extendOp (Function.Embedding.inl : S ↪ S ⊕ R) (prepS k))ᴴ *
      extendOp (Function.Embedding.inl : S ↪ S ⊕ R) (prepS k) = 1 := by
    rw [← extendOp_star, ← map_mul, ← star_eq_conjTranspose,
      (Unitary.mem_iff.mp (freeDepth_prepS k).unitary).1, map_one]
  have hZ := addWord_star_mul_self (Function.Embedding.inr : R ↪ S ⊕ R) (0 : Word (S ⊕ R) q)
  generalize extendOp (Function.Embedding.inl : S ↪ S ⊕ R) (prepS k) = P at *
  generalize (addWord (Function.Embedding.inr : R ↪ S ⊕ R) 0 : Matrix (Word (S ⊕ R) q) (Word R q) ℂ) = Z at *
  generalize (of fun w y => v y w : Matrix (Word I q) (Word (S ⊕ R) q) ℂ) = W at *
  rw [conjTranspose_mul, conjTranspose_mul]
  calc Zᴴ * (Pᴴ * Wᴴ) * (W * P * Z) = Zᴴ * (Pᴴ * (Wᴴ * W) * P) * Z := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hv, Matrix.mul_one, hP, Matrix.mul_one, hZ]

/-- The collected columns have the letter `b` at `x` if all old vectors have it. -/
theorem charCol_eq_zero {v : Word (S ⊕ R) q → Word I q → ℂ} (A : Word S q → Word R q →
    ℂ) (k : Word S q) {x : I}
    {b : Fin q} (hv : ∀ y w, w x ≠ b → v y w = 0) (y : Word R q) (w : Word I q) (hw : w x ≠ b) :
    charCol I v A k y w = 0 := by
  rw [charCol, Pi.smul_apply, Finset.sum_apply, sum_eq_zero fun l _ => ?_, smul_zero]
  rw [Pi.smul_apply, hv _ _ hw, smul_zero]

end Region

/-! ### Holomorphy of the collected columns -/

section Holo
variable {q : ℕ} [NeZero q] {V S Y : Type*} [Fintype V] [DecidableEq V] {I : Finset V} [Fintype S]
    [DecidableEq S]
  [Fintype Y] [DecidableEq Y] {m : ℕ}

theorem differentiableAt_rootAmp {N₀ : ℕ} {Cc : (I → Fin q × Fin q) → (I → Fin q × Fin q) → ℕ → ℂ}
    (Mg : I → Matrix (Fin (m + 2)) S (ZMod q)) (a' a : I → Fin q × Fin q) (s' s : I → Fin (m + 2) →
      ZMod q) {t : ℂ}
    (h : ∀ z w, ‖evalP N₀ (Cc z w) t - 1‖ < 1) (l : Word S q) (y : Word (S ⊕ Y) q) :
    DifferentiableAt ℂ (fun t => rootAmp N₀ Cc Mg a' a s' s t l y) t := by
  have h1 : DifferentiableAt ℂ (fun t => evalP N₀ (Cc (shortLabel Mg a' (seedOf y) s')
      (shortLabel Mg a (digits l) s)) t -
      1) t := by
    unfold evalP
    exact (DifferentiableAt.fun_sum fun n _ => (differentiableAt_id.pow n).smul_const _).sub_const 1
  exact (differentiableAt_cs (h _ _)).comp t h1

theorem differentiableAt_charCol {R : Type*} [Fintype R] [DecidableEq R] {v : ℂ → Word (S ⊕ R) q → Word I q →
    ℂ}
    {A : ℂ → Word S q → Word R q → ℂ} (k : Word S q) {t : ℂ} (hv : ∀ y w,
      DifferentiableAt ℂ (fun t => v t y w) t)
    (hA : ∀ l y, DifferentiableAt ℂ (fun t => A t l y) t) :
    DifferentiableAt ℂ (fun t => transferOp (of fun w y => charCol I (v t) (A t) k y w)) t := by
  have h1 : DifferentiableAt ℂ (fun t => (of fun w y => charCol I (v t) (A t) k y w :
      Matrix (Word I q) (Word R q) ℂ)) t := differentiableAt_of_entries fun w y => by
    simp only [of_apply, charCol, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact (DifferentiableAt.fun_sum fun l _ => ((hA l y).const_mul _).mul (hv _ w)).const_mul _
  exact (LinearMap.toContinuousLinearMap (transferLin q R I)).differentiableAt.comp t h1

end Holo

end PatchVisit
end GibbsDepth
