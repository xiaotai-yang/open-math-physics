import Gibbs.Tiling.Hit

/-! # The unpaid band and the set passed to smaller scales -/
noncomputable section
open Finset
namespace Gibbs.Tiling
variable {r s n t l h N R q a b m L w : ℕ} {Λ I W S D U V Z : Region 2}
  {x y z o : Site 2} {p c ε δ : ℝ}
def band (W : Region 2) (n m q : ℕ) (o : Site 2) :=
  hit W (n+m) q o \ hit W n q o

def rest (W : Region 2) (n m q : ℕ) (o : Site 2) := W \ hit W (n+m) q o

def residual (W : Region 2) (n m q : ℕ) (p : ℝ) (o : Site 2) :=
  ((band W n m q o).card:ℝ) + p*(rest W n m q o).card

lemma counts (W : Region 2) (h : 2*n < q) :
    ∑ o ∈ offsets q, ((hit W n q o).card:ℝ) = W.card * (2*(n:ℝ)+1)^2 := by
  exact_mod_cast count h W

lemma difference (a : U ⊆ V) : ((V \ U).card:ℝ) = (V.card:ℝ) - U.card := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast card_sdiff_add_card_eq_card a

lemma residual_sum (W : Region 2) (p : ℝ) (k : 2*(n+m) < q) :
    ∑ o ∈ offsets q, residual W n m q p o =
      W.card * (((2*(n+m:ℝ)+1)^2 - (2*(n:ℝ)+1)^2) +
        p*((q:ℝ)^2-(2*(n+m:ℝ)+1)^2)) := by
  have sub (o) : hit W n q o ⊆ hit W (n+m) q o := hit_mono (by omega)
  simp only [residual,band,rest,difference (sub _),difference hit_subset]
  rw [sum_add_distrib,sum_sub_distrib,←Finset.mul_sum,sum_sub_distrib,counts W k,
    counts W (by omega : 2*n < q),sum_const,nsmul_eq_mul,offsets_card (by omega)]
  push_cast
  ring

end Gibbs.Tiling
