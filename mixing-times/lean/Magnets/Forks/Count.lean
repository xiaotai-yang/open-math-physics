import Magnets.Forks.Terminal
import Magnets.Coins.Average

/-!
# Boundary counting without an infinite-volume uniqueness theorem
Two disjoint branching sets cannot charge the same terminal. Starting
from the terminal, one of the sets can be reached first. Both lower
witnesses of that set then have to reach the other set first.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Percolation
variable {I Q W U V T : Region d} {F G K L : Finset (Edge d)}
  {p q a b z : ℝ} {n r : ℕ}

namespace Forks
variable {z w : Site d} {P : Region d}

lemma cannot_first (g : Disjoint Q P) (u : Charge F Q T z) (v : Charge F P T z)
    (r : Attaches (away F P) Q z) : False := by
  have e {x} (m : End F Q T x) (l : rank x < rank z) : Attaches (away F Q) P x := by
    have i := disjoint_left.mp u.fork.apart m.1
    have j := disjoint_left.mp v.fork.apart m.1
    exact (alternatives g i j m.2).resolve_left fun w =>
      l.not_ge (v.least _ m.1 (u.fork.joins.link g r w))
  obtain ⟨x,y,b,c,j,k,m⟩ := u.lower
  exact m (v.fork.joins.link g.symm (e b j) (e c k))

lemma exclusive (g : Disjoint Q P) (u : Charge F Q T z) (v : Charge F P T z) : False :=
  (alternatives g (disjoint_left.mp u.fork.apart u.tip.1)
    (disjoint_left.mp v.fork.apart v.tip.1) u.tip.2).elim
      (cannot_first g u v) (cannot_first g.symm v u)

variable {ι : Type*} {s : Finset ι} {f : ι → Region d}

lemma count (g : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j))
    (m : ∀ i ∈ s, Fork F (f i) T) : s.card ≤ T.card := by
  classical
  choose! z k using fun i hi => (m i hi).charge
  apply card_le_card_of_injOn z (fun i h => (k i h).tip.1)
  intro i h j r y
  exact Classical.byContradiction fun a => exclusive (g i h j r a) (k i h)
    (y.symm ▸ k j r)

lemma area_bound (h : p ∈ Set.Icc (0:ℝ) 1)
    (g : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j))
    (m : ∀ i ∈ s, a ≤ chance p K (fun F => Fork (inside F U) (f i) T)) :
    s.card * a ≤ T.card := by
  classical
  rw [←nsmul_eq_mul,←sum_const]
  apply (sum_le_sum m).trans
  unfold chance
  rw [←expect_sum]
  refine (expect_le h ?_).trans (expect_const p K _).le
  intro F _
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (count (fun i x j y => g i (mem_filter.mp x).1 j (mem_filter.mp y).1)
    (fun _ h => (mem_filter.mp h).2))

end Forks
end Percolation
end Magnets
