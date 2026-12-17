import Gibbs.Open3.Laws

/-! # Conditions on the measurements and the small background -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Bicolor
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d k n R L a c r : ℕ} {Λ C X Y D F P T Ω : Region d}
  {A B : Flags d} {U V : Finset (Region d)} {M N : Sensor Λ} {x : Site d}
  {Z : Code Λ} {s t b : Bits Λ} {p : Site d → ℂ} {μ : ℂ} {γ : ℝ}

namespace Bath
variable {H : Bath Λ} {I J : Sensor Λ} {q : ℝ}

open Gluing
structure Regular (H : Bath Λ) : Prop where
  ground : Ground H.code 6
  copies : Copies H.code Λ 2 6 50 120 H.n

structure Simple (M : Sensor Λ) : Prop where
  reader : Profile.Local M Λ ∅ 2
  pair : Profile.Pair M M M Λ 50
  unit : ∀ s, M ∅ s = 1

structure Probe (M N : Sensor Λ) (X : Region d) : Prop where
  sub : X ⊆ Λ
  reader : Profile.Local N Λ X 2
  pair : Profile.PairAt N M N Λ X ∅ 50
  dom : Dominates M N

structure Fits (H : Bath Λ) (M : Sensor Λ) (q : ℝ) : Prop where
  pos : 0 ≤ q
  charge : ∀ x ∈ H.allowedSites, ‖H.price x‖ ≤ q
  discount : 0 ≤ H.discount
  lt : H.discount < 1
  mark : (H.discount+‖H.field‖)/(1-H.discount) ≤ q
  mask : ∀ T ⊆ Λ, ∀ s, ‖M T s‖ ≤ q ^ T.card

lemma Fits.mono {v : ℝ} (h : Fits H M q) (k : q ≤ v) : Fits H M v :=
  ⟨h.pos.trans k,fun _ i => (h.charge _ i).trans k,h.discount,h.lt,h.mark.trans k,
    fun _ i _ => (h.mask _ i _).trans (pow_le_pow_left₀ h.pos k _)⟩

lemma Fits.bound (h : Fits H M q) (U : ListOf d) :
    Bound (flags Λ) q (H.kernel M U) := by
  apply Profile.Controlled.uniform _ h.pos
  exact normal_controlled h.discount h.lt le_rfl h.mark h.pos
    (fun _ i => h.charge _ (mem_sdiff.mp i).1) h.mask

lemma geometry : Sizes 2 6 50 120 480 := ⟨by decide,by decide,by decide,by decide⟩

lemma Regular.split (g : Regular H) (i : X ⊆ Λ) (j : Y ⊆ Λ) (e : Apart 50 X Y) :
    LightSplit H.code Λ 2 6 50 120 480 H.n X Y :=
  g.copies.gluing geometry i j e (Or.inl g.ground)

lemma Regular.splits (g : Regular H) (m : Simple M) (U : ListOf d) :
    Splits loc 50 480 (flags Λ) (H.kernel M U) := by
  have z : (H.profile U).Legal Λ 50 120 H.n := normal_legal (Subset.refl _)
  exact z.splits (by decide) (g.split (empty_subset _) (empty_subset _) (by simp [Apart]))
    (Subset.refl _) (Or.inl g.ground) (shifted_local m.reader _) (shifted_pair m.pair _)

lemma Regular.mass (g : Regular H) (m : Simple M) (U : ListOf d) :
    Splits loc 50 480 (flags Λ) (H.mass M U) := by
  intro A i B j w
  rw [Bath.mass,g.splits m U A i B j w,norm_mul]
  rfl

lemma Regular.factor (g : Regular H) (x : X ⊆ Λ) (y : Y ⊆ Λ) (h : Apart 50 X Y)
    (u : Profile.Local M Λ X 2) (v : Profile.Local N Λ Y 2)
    (b : Profile.PairAt M N J Λ X Y 50)
    (i : A ⊆ flags Λ) (j : B ⊆ flags Λ) (w : Separated loc 50 480 A B)
    (f : Avoids loc 50 480 B X) (t : Avoids loc 50 480 A Y) (U : ListOf d) :
    H.kernel J U (A ∪ B) = H.kernel M U A * H.kernel N U B := by
  have z : (H.profile U).Legal Λ 50 120 H.n := normal_legal (Subset.refl _)
  apply z.factor (by decide) (g.split x y h) (Subset.refl _) (Or.inl g.ground)
    (shifted_local u _) (shifted_local v _) _ i j w f t
  exact fun _ k _ l e a c s => b _ k _ l e a c (s ⊻ H.bits U)

lemma Probe.side (p : Probe M N X) (g : Regular H) (m : Simple M) (h : RealLaw H M)
    (i : A ⊆ flags Λ) (j : B ⊆ flags Λ) (w : Separated loc 50 480 A B)
    (f : Avoids loc 50 480 B X) (U : ListOf d) :
    H.kernel N U (A ∪ B) = H.kernel N U A * Dilute.cx (H.mass M U) B := by
  rw [h.cx j]
  exact g.factor p.sub (empty_subset _) (by simp [Apart]) p.reader m.reader p.pair
    i j w f (absent _ _ _) U

lemma record (g : Regular H) (m : Simple M) (h : RealLaw H M)
    (p : Probe M N X) (q : Probe M I Y) (t : Apart 50 X Y)
    (b : Profile.PairAt N I J Λ X Y 50) (u : Dominates M J) (U : ListOf d) :
    Record loc 50 480 (flags Λ) X Y (H.mass M U) (H.kernel N U)
      (H.kernel I U) (H.kernel J U) := by
  refine ⟨positive _ _ _,g.mass m _,h.dom p.dom _,h.dom q.dom _,h.dom u _,?_⟩
  intro A i B j w f a
  refine ⟨g.factor p.sub q.sub t p.reader q.reader b i j w f a U,p.side g m h i j w f U,?_⟩
  rw [union_comm,q.side g m h j i w.symm a U,mul_comm]

theorem covariance (g : Regular H) (m : Simple M) (h : RealLaw H M)
    (p : Probe M N X) (y : Probe M I Y) (t : Apart 50 X Y)
    (b : Profile.PairAt N I J Λ X Y 50) (u : Dominates M J)
    (s : Scale d 50 480) (l : Fits H M s.q) (e : Apart r X Y) (U : ListOf d) :
    ‖H.mean M J U - H.mean M N U * H.mean M I U‖ ≤
      2 * X.card * Real.exp (-spanRate 50 480 * r) :=
  (record g m h p y t b u U).normalized (by decide) s (sparse _) e
    (mass_bound (l.bound _)) (h.pos _) (h.eval _ _) (h.eval _ _) (h.eval _ _)

end Bath
end Gibbs.Open3
