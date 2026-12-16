import Gibbs.Rotation.Boxes

/-! # The two-copy spatial theorem supplies the input to the correction -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
variable {d z M r t : ℕ} {Λ I S W T P Q X Y : Region d} {p : Site d}
  {D : Layout d} {v : Vacuum D} {ρ : State (D.V Λ)}
  {i : I ⊆ Λ} {A B U V : Op (D.V Λ)} {δ ε η : ℝ}
  {b : Site d → Op (D.V Λ)}
variable {G : Layout d} {j : T ⊆ Λ} {a s : ℕ}
  {Ω : Op (D.V Λ × G.V Λ)} {w : Vacuum (D.pair G)}
  {H : Sample d} {F : Family d}

lemma from_double (x : 0 < z) (l : r+6*s+r ≤ z)
    (k : r+6*z+r ≤ a*s) (p : DoubleAt F a 6 s ε) (v : H ∈ F) :
    PairData (Layout.data d) (reference H) z r ε := by
  intro q j T t h
  let X := box H.sites z q
  have i : X ⊆ H.sites := box_sub.trans wide_sub
  have n : X.Nonempty := by
    obtain ⟨y,b,rfl⟩ := mem_image.mp j
    exact ⟨y,box_mem.mpr ⟨b,(index_near x _).mono (by omega)⟩⟩
  have m : Small X (6*z) := fun _ b _ c => wide_small _ (box_sub b) _ (box_sub c)
  have b : Small (hood H.sites X r) (a*s) := fun _ f _ g =>
    (small_hood m _ _ _ f _ g).mono k
  have y : Apart z X T := fun _ b _ g a => box_away le_rfl _ (t g) _ b a.symm
  have z' := (p H v _ hood_sub (n.mono (sub_hood i)) b _ le_rfl le_rfl).2
  exact separated_data z' (right_outside hood_sub (closer y l) le_rfl) h

def Adequate (D : Layout d) (v : Vacuum D) (ρ : State (D.V Λ)) (M z : ℕ)
    (ε : ℝ) : Prop :=
  ∀ ⦃I : Region d⦄ (i : I ⊆ Λ), Small I (M*z) → ∀ ⦃A : Op (D.V Λ)⦄, Local D i A →
    Contraction.Effect A → wt (v.state Λ) A ≤ 4 * wt ρ A + ε

lemma apply_correction {σ : State (D.V Λ)} (u : Range (D.pair G) Ω r)
    (x : 0 < z) (l : 4*r ≤ z) (s : 0 ≤ δ) (q : 0 ≤ ε)
    (j : Sparse w (w.residual u σ) ((M+12)*z) δ)
    (a : PairData D σ z r (ε^2))
    (y : δ^2 + 4 * count d M * δ ≤ 1/2) :
    ∃ V : Op ((D.pair G).V Λ), ∃ v : Range (D.pair G) V (4^d*(6*z)),
      (∃ past, Run (D.pair G) Λ z (field w (w.residual u σ) z past) (2*δ)
        (Λ.image (index z)) V) ∧
      Adequate _ w (adjusted v.unit (w.residual u σ)) M z
        (16*(colCost d M * (δ^2+(δ^2+ε)))^2) := by
  obtain ⟨past,t⟩ := assign w Λ x
  obtain ⟨V,h,v⟩ := implement (source_ready w _ past s (fun p _ => j.boxes p)) x
  refine ⟨V,v,⟨past,h⟩,?_⟩
  intro I i k A b f
  have e := verify_pairs u j a q l i k
  exact corrected_test t h x s b k (j.window k) e (by positivity) y f le_rfl

end Rotation
end Gibbs
