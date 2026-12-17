import Gibbs.Open3.Average
import Gibbs.Open3.Matched

/-! # The two normalized tube channels on the parity code -/
noncomputable section
open Finset Gibbs.Interval Gibbs.Forms Gibbs.Gauge Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical symmDiff
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d r : ℕ} {Λ E F G U P Y X : Region d} {s t v b : Bits Λ} {Z : Code Λ}
  {x y z : Site d} {w : Bits Λ → ℂ} {μ : ℂ}

namespace Tube

def integrand (P : Region d) (w : Bits Λ → ℂ) (μ : ℂ) (s : Bits Λ) :=
  w s * product P μ (phase s)

def integral (Z : Code Λ) (F P : Region d) (w : Bits Λ → ℂ) (μ : ℂ) :=
  avg Z F (integrand P w μ)

lemma integral_sum (Z : Code Λ) (F P : Region d) (w : Bits Λ → ℂ) (μ : ℂ) :
    integral Z F P w μ =
      ∑ X ∈ P.powerset, μ ^ X.card * avg Z F (fun s => w s * character X s) := by
  have z : integral Z F P w μ = channel P (fiber Z F) w phase μ / multiplicity Z := by
    rw [channel_sum];rfl
  rw [z,channel, Dilute.Z,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun _ _ => by rw [← div_eq_mul_inv,mul_div_assoc]; rfl

lemma integrand_complement (h : μ ≠ 0) (w : Bits Λ → ℂ) (s : Bits Λ) :
    integrand P w μ s = μ ^ P.card * character P s * integrand P w μ⁻¹ s := by
  rw [integrand,integrand,character,complement h _ (fun _ _ => phase_sq _ _)]
  ring

lemma character_constant (h : ∀ v, Z.read v = ∅ → character P v = 1) (e : Z.read b = F)
    (l : μ ≠ 0) (w : Bits Λ → ℂ) : integral Z F P w μ =
      μ ^ P.card * character P b * integral Z F P w μ⁻¹ := by
  rw [integral,integral,← avg_mul_left]
  apply same_avg
  intro s i
  rw [integrand_complement l, char_code h ((in_fiber.mp i).trans e.symm)]

def opposite (Z : Code Λ) (F P : Region d) (t : Bits Λ) (w : Bits Λ → ℂ) (μ : ℂ) :=
  avg Z F (translate t (integrand P w μ))

lemma opposite_constant (h : ∀ v, Z.read v = ∅ → character P v = 1) (e : Z.read b = F)
    (j : character P t = -1) (l : μ ≠ 0) (w : Bits Λ → ℂ) :
    opposite Z F P t w μ = -(μ ^ P.card * character P b) * opposite Z F P t w μ⁻¹ := by
  rw [opposite,opposite,← avg_mul_left]
  apply same_avg
  intro s i
  rw [translate,translate,integrand_complement l, char_add,
    char_code h ((in_fiber.mp i).trans e.symm),j]
  ring

theorem normalized (h : ∀ v, Z.read v = ∅ → character P v = 1) (e : Z.read b = F)
    (j : character P t = -1) (a : x ∈ Z.read t) (r : x ∉ F)
    (l : μ ≠ 0) (w : Bits Λ → ℂ) :
    let A := integral (relax Z x t) F P w μ
    let B := character P b * integral (relax Z x t) F P w μ⁻¹
    integral Z F P w μ = A + μ ^ P.card * B ∧
    opposite Z F P t w μ = A - μ ^ P.card * B := by
  have n (z : ℂ) : integral (relax Z x t) F P w z =
      (integral Z F P w z + opposite Z F P t w z) / 2 :=
    avg_relax a r _
  dsimp only
  rw [n,n,character_constant h e l,opposite_constant h e j l]
  constructor <;> ring

end Tube

namespace Slab
variable {S : Slab d} {p : Site d} {a : ℤ} {w : Bits S.sites → ℂ}

/-- The same intertwiners from the geometric proof give the cancellation
estimate for the actual normalized fiber average. -/
theorem Tube.charge (u : Tube S E x z r Y)
    (e : (S.rel S.F.k).edge a) (j : p ∈ (S.checks E).read (S.sheet a))
    (i : S.path x ⊆ Y) (m : hood S.sites U 2 ⊆ Y)
    (q : Reads (hood S.sites U 2) w) (h : X ⊆ S.path x)
    (l : avg (relax (S.checks E) p (S.sheet a)) F (fun s => w s * character X s) ≠ 0) :
    X.card ≤ 5 * U.card :=
  u.paid_edges e j i m q h (fun a => l (by
    unfold avg
    change Open3.Tube.moment _ _ _ _ / _ = _
    rw [a,zero_div]))

end Slab
end Gibbs.Open3
