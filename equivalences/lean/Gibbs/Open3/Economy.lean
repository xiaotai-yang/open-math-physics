import Gibbs.Open3.Payments

/-! # The common finite estimates required of the slab scale -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Real
open scoped Classical
namespace Gibbs.Open3
variable {d n : ℕ} {S : Slab d} {Λ C E : Region d} {M : Sensor Λ} {H : Bath Λ}
open Bath

structure Economy (d : ℕ) where
  T : ℕ
  g : Gas.Parameters d 50 480
  fast : Gas.Parameters d 50 480
  W : ℝ
  Wpos : 0 < W
  toll : Toll d (Slab.charge T) W
  b : ℝ
  bpos : 0 ≤ b
  K : ℝ
  Kpos : 1 ≤ K
  margin : 2*W+2 ≤ K/2
  count : b - log g.c.s ≤ K/2 - 1

namespace Economy
variable {e : Economy d}

structure FitsBox (e : Economy d) (Λ : Region d) (n : ℕ) : Prop where
  tails : Tails Λ (n+1) (e.T*(n+1)) e.g e.fast
  large : exp (-e.b*(n+1 : ℕ)) * Λ.card ≤ exp (-10)

structure Admits (e : Economy d) (H : Bath Λ) (M : Sensor Λ) : Prop where
  box : e.FitsBox Λ H.n
  regular : Bath.Regular H
  simple : Simple M
  gas : Fits H M e.g.activity
  fast : Fits H.bare M e.fast.activity

lemma FitsBox.cut {Y : Region d} (h : FitsBox e Λ n) (i : Y ⊆ Λ) :
    FitsBox e Y n := by
  have j : (Y.card : ℝ) ≤ Λ.card := Nat.cast_le.mpr (card_le_card i)
  refine ⟨⟨h.tails.rate,le_trans ?_ h.tails.long,le_trans ?_ h.tails.ordinary⟩,le_trans ?_ h.large⟩
  all_goals gcongr

lemma Admits.weaken (a : e.Admits H M) : Fits H M e.g.c.q :=
  a.gas.mono e.g.activity_le

lemma Admits.adjust (a : e.Admits H M) (s : Bits Λ) : e.Admits (H.adjust s) M :=
  ⟨a.box,a.regular.change s,a.simple,a.gas.change s,a.fast.change s⟩

lemma FitsBox.counted (a : e.FitsBox Λ H.n) (z : H.code.cells ⊆ H.allowedSites) :
    ∑ C ∈ H.objects, priceAt (e.K/2-1) C ≤ exp (-10) :=
  (count_heavy e.g.c e.count e.bpos (Subset.refl H.objects)
    (fun _ i => object_size z i)).trans a.large

lemma FitsBox.with_side (a : e.FitsBox Λ H.n) (z : H.code.cells ⊆ H.allowedSites ∪ C) :
    ∑ D ∈ H.objects, priceAt (e.K/2) D ≤ 1 + C.card := by
  refine (count_with_side e.g.c (le_trans e.count (by linarith)) e.bpos z).trans
    (add_le_add (a.large.trans ?_) le_rfl)
  exact exp_le_one_iff.mpr (by norm_num)

lemma FitsBox.without_side (a : e.FitsBox Λ H.n) (z : H.code.cells ⊆ H.allowedSites) :
    ∑ D ∈ H.objects, priceAt (e.K/2) D ≤ exp (-10) :=
  (count_heavy e.g.c (le_trans e.count (by linarith)) e.bpos (Subset.refl H.objects)
    (fun _ i => object_size z i)).trans a.large

variable {H' : Bath S.sites} {M' : Sensor S.sites}

def Admits.plan (a : e.Admits H' M') (z : H'.code = S.checks E)
    (i : H'.code.cells ⊆ H'.allowedSites)
    (p : ∀ x ∈ H'.code.cells, ‖H'.price x‖ ≤ exp (-e.K))
    (t : S.Tracks E e.T H'.n H'.paths C)
    (bound : ∀ x ∈ C, S.interior e.T H'.n x →
      H'.response M' (S.sheet 1) (S.tube e.T H'.n x) ≤ 0) :
    Optional.Plan H'.objects (body S.sites e.T H'.n) card (Bath.radius e.T) (H'.gain M') :=
  Bath.plan (n' := Gas.count) (k' := area) (b := fun Q => 2*e.g.majorant Q) i
    (by rw [divided]; exact full_eq a.regular a.simple a.gas)
    (Bath.separate S.sites (e.T*(H'.n+1))) (log_reads H' a.simple short_sub)
    (log_reads H' a.simple long_sub) (fun _ j => short_width j)
    (fun _ j => long_width (long_sub j) _) p
    (t.peierls z a.simple a.regular a.gas a.fast a.box.tails e.toll e.margin bound)
    ((a.box.counted i).trans (exp_le_one_iff.mpr (by norm_num)))
    (fun _ _ _ j => entry_bound a.regular a.simple a.gas (long_sub j) _) a.box.tails.sum

end Economy
end Gibbs.Open3
