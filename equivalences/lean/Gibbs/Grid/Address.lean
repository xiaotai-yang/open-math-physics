import Gibbs.Geometry.Cubes

/-!
# A regular grid clipped to an arbitrary finite volume

The center of a cell is its index times twice the mesh radius, shifted by
one mesh radius. Euclidean division works for negative coordinates too.
-/
noncomputable section
open Finset
namespace Gibbs
namespace Grid
variable {d r s z k M : ℕ} {Λ X Y I S P Q : Region d} {x y p q : Site d}

def index (z : ℕ) (x : Site d) : Site d := fun i => x i / (2 * (z : ℤ))
def center (z : ℕ) (p : Site d) : Site d := fun i => p i * (2 * (z : ℤ)) + z

abbrev Color (d : ℕ) := Fin d → Fin 4

def color (p : Site d) : Color d := fun i =>
  ⟨(p i % 4).toNat,by omega⟩

lemma colors (d : ℕ) : Fintype.card (Color d) = 4^d := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

lemma index_near (h : 0 < z) (x : Site d) : Near z (center z (index z x)) x := by
  intro i
  have w : (0 : ℤ) < 2 * z := by omega
  have a := Int.ediv_mul_le (x i) w.ne'
  have b := Int.lt_ediv_add_one_mul_self (x i) w
  rw [add_mul,one_mul] at b
  unfold center index
  omega

lemma index_bound (h : 0 < z) (t : Near (M*z) (center z p) (center z q)) : Near M p q := by
  intro i
  have a := t i
  unfold center at a
  push_cast at a
  have pos : (0 : ℤ) < 2 * z := by omega
  constructor
  · apply le_of_mul_le_mul_right _ pos
    nlinarith [Nat.cast_nonneg (α := ℤ) M]
  · apply le_of_mul_le_mul_right _ pos
    nlinarith [Nat.cast_nonneg (α := ℤ) M]

lemma separate_color (h : 0 < z) (j : color p = color q)
    (b : Near (6*z) (center z p) (center z q)) : p = q := by
  funext i
  have a := b i
  unfold center at a
  push_cast at a
  have pos : (0 : ℤ) < 2 * z := by omega
  have u : p i ≤ q i + 3 := by
    apply le_of_mul_le_mul_right _ pos
    linarith
  have v : q i ≤ p i + 3 := by
    apply le_of_mul_le_mul_right _ pos
    linarith
  have c := congrArg Fin.val (congrFun j i)
  simp only [color] at c
  omega

end Grid
end Gibbs
