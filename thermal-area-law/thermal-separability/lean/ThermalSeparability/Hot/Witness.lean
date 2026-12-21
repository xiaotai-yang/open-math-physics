import ThermalSeparability.Product
import ThermalSeparability.Hot.Polarization

/-!
# A finite family of product tests

Only tensor products of the four-phase vectors in `Polarization` are needed.
Their normalized nonzero products form a finite set. This makes the
separation argument below independent of a compactness theorem for states.
-/
noncomputable section
namespace ThermalSeparability.Hot
open Matrix Finset Gibbs JointAreaLaws
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {D d : ℕ} {Λ : Box D d}

abbrev Colors (Λ : Box D d) := (x : Λ.Point) → Color x
abbrev Test (Λ : Box D d) := Op Λ.Config →ₗ[ℝ] ℝ

def factors (c : Colors Λ) : Factors Λ := fun x t =>
  source x (c x) (fun i => (show i.val = x from mem_singleton.mp i.property).symm ▸ t)

theorem one_site (c : Colors Λ) (x : Λ.Point) :
    partialWord (factors c) {x} = tile x (c x) := by
  suffices h : piece (factors c) {x} = source x (c x) by
    rw [partialWord, h]; rfl
  funext m
  let i : ↥({x} : Λ.Region) := ⟨x, mem_singleton_self _⟩
  have hi : ∀ j : ↥({x} : Λ.Region), j = i := fun j =>
    Subtype.ext (mem_singleton.mp j.property)
  unfold piece
  rw [Fintype.prod_eq_single i (fun j hj => (hj (hi j)).elim)]
  change source x (c x) _ = _
  congr 1
  funext j
  rw [hi j]

/-- The two requirements are local to S, so it makes sense to insert a
positive matrix at a site that has been removed. -/
structure Valid (S : Λ.Region) (F : Test Λ) : Prop where
  symm : ∀ {M}, Λ.Supported S M → F Mᴴ = F M
  pos : ∀ c : Colors Λ, 0 ≤ F (partialWord (factors c) S)

def insertTile (F : Test Λ) (x : Λ.Point) (a : Color x) : Test Λ :=
  F.comp ((LinearMap.mulLeft ℝ (tile x a)))

variable {S : Λ.Region} {F : Test Λ} {x : Λ.Point}

theorem Valid.tile (hF : Valid S F) (hx : x ∈ S) (a : Color x) :
    Valid (S.erase x) (insertTile F x a) := by
  constructor
  · intro M hM
    change F (Hot.tile x a * Mᴴ) = F (Hot.tile x a * M)
    rw [← hF.symm (((tile_local x a).mono_singleton hx).mul (hM.mono (erase_subset _ _))),
      conjTranspose_mul,tile_star]
    exact congrArg F ((tile_local x a).comm hM.star
      (Finset.disjoint_singleton_left.mpr (notMem_erase _ _)))
  · intro c
    let u := Function.update c x a
    have hu' : partialWord (factors u) (S.erase x) = partialWord (factors c) (S.erase x) := by
      apply partialWord_congr
      intro y hy
      have hxy := (mem_erase.mp hy).1
      funext i
      simp only [factors,u, Function.update_of_ne hxy]
    have hv : {x} ∪ S.erase x = S := by simp [hx]
    have ht := hF.pos u
    rw [partialWord_pair _ _ hv (disjoint_singleton_left.mpr (notMem_erase _ _)),
      one_site,hu',show u x = a from Function.update_self _ _ _] at ht
    exact ht

theorem sum_insertTile (F : Test Λ) (x : Λ.Point) (X : Op Λ.Config) :
    ∑ a : Color x, insertTile F x a X = (2 * Fintype.card (Digit x) : ℝ) * F X := by
  change ∑ a : Color x, F (tile x a * X) = _
  rw [← map_sum, ← Finset.sum_mul, tile_total, Matrix.smul_mul, one_mul]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    Complex.coe_smul, map_smul, smul_eq_mul]

theorem Valid.drop (hF : Valid S F) (hx : x ∈ S) : Valid (S.erase x) F := by
  refine ⟨fun hm => hF.symm (hm.mono (erase_subset _ _)), ?_⟩
  intro c
  have hn := sum_nonneg (s := univ) fun (a : Color x) _ => (hF.tile hx a).pos c
  rw [sum_insertTile] at hn
  exact nonneg_of_mul_nonneg_right hn (by positivity)

theorem Valid.scalar {X : Op Λ.Config} (hF : Valid S F)
    (hs : Λ.Supported S X) (hh : X.IsHermitian) (z : ℂ) :
    F (z • X) = z.re * F X := by
  have h := hF.symm (hs.smul z)
  rw [conjTranspose_smul,hh.eq] at h
  have hz : z + star z = ((2*z.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  have e := congrArg F (congrArg (fun c : ℂ => c • X) hz)
  dsimp only at e
  rw [_root_.add_smul, map_add,h, Complex.coe_smul, map_smul F (2*z.re), smul_eq_mul] at e
  linarith

end ThermalSeparability.Hot
