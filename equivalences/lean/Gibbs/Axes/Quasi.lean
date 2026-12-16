import Gibbs.Axes.Telescope

/-! # A polynomial commutator bound on a ball needs only two extra moments -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Axes
open Recovery Double Remote Register
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {A B H P Q U V : Op μ} {a b c δ ε K : ℝ}
  {d p q m n r s : ℕ} {Λ I J : Region d} {x y : Site d}
  {f g : Op (Bits Λ) →⋆ₐ[ℂ] Op μ}

open Patch Direct Weight Sandwich
variable {D G : Layout d} {i : I ⊆ Λ} {u : Op (D.V Λ) →⋆ₐ[ℂ] Op μ}
  {X Y : Op (D.V Λ)}

lemma Ball.quasi (h : Ball H u y p K) (k : 0 ≤ K) (g : Tiny D y (p+2) a X) :
    size H (u X) ≤ 12*K*a := by
  obtain ⟨r,h₀⟩ := hood_all Λ (singleton_nonempty y)
  have l : Local D (hood_sub : each Λ (2*(r+1)) y ⊆ Λ) X :=
    (LocalTest.full D X).up (show Λ ⊆ each Λ (2*(r+1)) y from
      (h₀ _ (by omega : r ≤ 2*(r+1))).symm.subset) hood_sub
  have a₀ := (norm_nonneg _).trans g.1
  apply (telescope h k g (r+1) (by omega) X l (by simpa using a₀)).trans
  calc
    _ ≤ 4*K*a+8*K*a := add_le_add le_rfl
      (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))
    _ = 12*K*a := by ring

def cost (d q : ℕ) := 12 * nearCost d q

lemma cost_strict (d q : ℕ) : 0 < cost d q := mul_pos (by norm_num) (cost_pos _ _)

lemma Bare.quasi [Nonempty μ] {v : Op (Rep Λ) →⋆ₐ[ℂ] Op μ} {Z : Op (Rep Λ)}
    (h : Bare H v x q b) (p : 0 ≤ b) (g : Tiny (Layout.data d) y (d+q+2) a Z) :
    size H (v Z) ≤ cost d q * b * width x y ^ q * a := by
  have k := cost_pos d q
  have z := Weight.pos x y
  exact ((h.ball p y).quasi (by positivity) g).trans_eq (by rw [cost];ring)

lemma Bare.aux [Nonempty μ] {v : Op (Rep Λ) →⋆ₐ[ℂ] Op μ} {Z : Op (Rep Λ × G.V Λ)}
    (h : Bare H v x q b) (p : 0 ≤ b) (g : Tiny ((Layout.data d).pair G) y (d+q+2) a Z) :
    size (leftOp μ (G.V Λ) H) ((tensorOp v (StarAlgHom.id ℂ (Op (G.V Λ)))) Z)
      ≤ cost d q * b * width x y ^ q * a := by
  have k := cost_pos d q
  have z := Weight.pos x y
  exact (((h.ball p y).extend G).quasi (by positivity) g).trans_eq (by rw [cost];ring)

end Gibbs.Axes
