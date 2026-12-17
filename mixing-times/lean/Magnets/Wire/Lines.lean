import Magnets.Chart.Pixels

/-! # Twenty horizontal and nineteen vertical positions per logical spin

Separate directions use different spins of the same tile. In a given
direction, alternating offsets separate two consecutive cell origins.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

namespace Chiral
namespace Tile
namespace Chart

open AxisOrder Tiny
variable {n k N : ℕ} {t u a x y : Site 2} {s s' : Slot} {b b' : Bool}
  {Λ : Region 2}

variable {i j : Two} {l l' : ℕ}

def color (u : Two) : ℤ := (if u.1 then 4 else 0) + (if u.2 then 2 else 0)
def bias (u : Two) (r : ℤ) := 1 + color u + r%2
def width (b : Bool) : ℕ := if b then 19 else 20

def lineAt (x : Site 2) (i : Two) (b : Bool) (l : ℕ) : Site 2 :=
  if b then vec (10*x 0 + bias i (x 1)) (10*x 1 + l)
  else vec (10*x 0 + l) (10*x 1 + bias i (x 0))

lemma margin (i : Two) (r : ℤ) : 1 ≤ bias i r ∧ bias i r ≤ 8 := by
  rcases i with ⟨_|_,_|_⟩ <;> simp [bias,color] <;> omega

lemma decode_color (x y : ℤ) (e : bias i x = bias j y) : i = j ∧ x%2=y%2 := by
  rcases i with ⟨_|_,_|_⟩ <;> rcases j with ⟨_|_,_|_⟩ <;> simp [bias,color] at * <;> omega

lemma split_minor {a b c d : ℤ} (v : 1 ≤ c ∧ c ≤ 8) (w : 1 ≤ d ∧ d ≤ 8)
    (e : 10*a+c=10*b+d) : a=b ∧ c=d := by omega

lemma split_major {a b : ℤ} (v : l<20) (w : l'<20)
    (p : a%2=b%2) (e : 10*a+l=10*b+l') : a=b ∧ l=l' := by omega

lemma recover (v : l < width b) (w : l' < width b)
    (e : lineAt x i b l = lineAt y j b l') : x=y ∧ i=j ∧ l=l' := by
  have h := congrFun e 0
  have k := congrFun e 1
  cases b <;> simp [lineAt,width] at h k v w
  · obtain ⟨r,p⟩ := split_minor (margin _ _) (margin _ _) k
    obtain ⟨g,a⟩ := decode_color _ _ p
    obtain ⟨z,t⟩ := split_major v w a h
    exact ⟨same z r,g,t⟩
  obtain ⟨r,p⟩ := split_minor (margin _ _) (margin _ _) h
  obtain ⟨g,a⟩ := decode_color _ _ p
  obtain ⟨z,t⟩ := split_major (l:=l) (l':=l') (by omega) (by omega) a k
  exact ⟨same r z,g,t⟩

end Chart
end Tile
end Chiral
end Magnets
