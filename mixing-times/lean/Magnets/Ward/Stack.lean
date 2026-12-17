import Magnets.Ward.Levels

/-! # Scores at a separated list of radii -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}
variable {N i j : ℕ}


structure Stack (X : Stream Λ) (h : Profile) (m : Test (Bits Λ)) (r N : ℕ)
    (K u δ M : ℝ) where
  expansion : Expansion X r K
  positive : 0 < N
  fits : N ≤ r
  profile : ProfileAt h (outer r N) K
  allow : Allow Λ K M (outer r N)
  bound : Controlled m u δ
  real : RealTest m
  small : 0 ≤ δ
  cost : 0 ≤ u
  large : ∀ a, ‖X a h‖ ≤ M
  band : ∀ i, i < N → Band h (outer r N) (side r N i) K
  valid : ∀ i (p : i < N), (band i p).valid X m δ M

variable (D : Stack X h m r N K u δ M)

def Stack.entry (a b : Axis) (i : ℕ) : Op (Bits Λ) :=
  if p : i < N then (D.band i p).combine X a b else 0

lemma Stack.entry_norm (a b : Axis) (v : i < N) : ‖D.entry a b i‖ ≤ 2*M^3 := by
  rw [entry,dif_pos v]
  exact (D.band i v).combine_norm D.allow D.profile.large (D.valid i v) _ _

lemma Stack.ordered (e : Frame a b c 1) (l : i < N) (w : j ≤ i) :
    (m (D.entry a b i ◇ₘ (D.entry a b j)ᴴ)).re ≤
      ((m (leading X h a b c)).re + (23*δ*M^6 + u*multFactor K/N)) +
        if i=j then u*crossFactor K else 0 := by
  have p := D.positive
  have s := w.trans_lt l
  rw [entry,entry,dif_pos l,dif_pos s,add_assoc]
  exact ((D.band i l).two (D.band j s) D.expansion D.profile e
    (side_min p _) (side_le p w) D.allow (D.valid i l) (D.valid j s)
    D.bound D.real D.small D.cost).trans
      (add_le_add le_rfl (many_cross D.profile.large D.cost p D.fits l w))

lemma Stack.double (e : Frame a b c 1) (l : i < N) (v : j < N) :
    (m (D.entry a b i ◇ₘ (D.entry a b j)ᴴ)).re ≤
      ((m (leading X h a b c)).re + (23*δ*M^6 + u*multFactor K/N)) +
        if i=j then u*crossFactor K else 0 := by
  rcases le_total j i with k|k
  · exact D.ordered e l k
  have y := D.ordered e v k
  rw [← cross_flip D.real,conjTranspose_conjTranspose]
  simpa only [eq_comm (a:=i) (b:=j)] using y

lemma Stack.once (e : Frame a b c 1) (l : i < N) :
    (m (D.entry a b i ◇ₘ X c h)).im ≤
      (m (tension X h a b c)).re + (2*δ*M^3 + 2*u*bandFactor K/N) := by
  rw [entry,dif_pos l]
  have y := ((D.band i l).one D.expansion D.profile e (side_min D.positive _) D.allow
    (D.valid i l) D.bound D.small D.cost (D.large c)).trans
      (many_first D.profile.large D.cost D.positive D.fits l)
  have v := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans y)
  rw [Complex.sub_im,map_smul,smul_eq_mul,Complex.mul_im,Complex.I_im,Complex.I_re,
    zero_mul,one_mul,zero_add] at v
  exact sub_le_iff_le_add'.mp v

end Magnets.Ward
