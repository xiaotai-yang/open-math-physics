import Gibbs.Open3.LightSum
import Gibbs.Open3.Resolution

/-!
# Separating a fixed background from the small gas

The offset permits the change of variables at the real side field K.
D is the common set of admissible check sites for the small components.
-/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Bicolor
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d k n R L a c r : ℕ} {Λ C X Y D F P T Ω : Region d}
  {A B : Flags d} {U V : Finset (Region d)} {M N : Sensor Λ} {x : Site d}
  {Z : Code Λ} {s t b : Bits Λ} {p : Site d → ℂ} {μ : ℂ} {γ : ℝ}

abbrev ListOf (d : ℕ) := Finset (Region d)

structure Bath (Λ : Region d) where
  code : Code Λ
  n : ℕ
  allowedSites : Region d
  paths : Region d
  price : Site d → ℂ
  discount : ℝ
  field : ℂ
  offset : Bits Λ

namespace Bath
variable (H : Bath Λ)

def objects := large H.code 50 120 H.n H.allowedSites
def free (U : ListOf d) := allowed Λ H.allowedSites 50 U
def bits (U : ListOf d) := shift H.code 120 U ⊻ H.offset
def profile (U : ListOf d) :=
  normal H.code 50 120 H.n (H.free U) H.paths H.price H.discount H.field (H.bits U)
def kernel (M : Sensor Λ) (U : ListOf d) := (H.profile U).weight (shifted M (H.bits U))
def small (M : Sensor Λ) (U : ListOf d) := Dilute.Z (H.kernel M U) (flags Λ)
def cost (U : ListOf d) : ℂ :=
  if Packed (grid id 50) U then ∏ x ∈ flat U, H.price x else 0
def sum (M : Sensor Λ) := ∑ U ∈ H.objects.powerset, H.cost U * H.small M U
def scale : ℂ := (Parity.multiplicity H.code : ℂ) * (1-H.discount)^H.paths.card
def summand (M : Sensor Λ) (s : Bits Λ) (T : Region d) :=
  (∏ x ∈ H.code.read s, H.price x) *
    Tube.integrand H.paths (M T) H.field (s ⊻ H.offset)
def raw (M : Sensor Λ) := ∑ s, ∑ T ∈ Λ.powerset, H.summand M s T

@[simp] lemma bits_empty : H.bits ∅ = H.offset := by simp [bits]
@[simp] lemma free_empty : H.free ∅ = H.allowedSites := by simp [free,allowed,flat,hood]
@[simp] lemma cost_empty : H.cost ∅ = 1 := by simp [cost,Packed,flat]

lemma scale_ne (h : (H.discount : ℂ) ≠ 1) : H.scale ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (multiplicity_pos H.code).ne')
    (pow_ne_zero _ (sub_ne_zero.mpr h.symm))

lemma small_eq (M : Sensor Λ) (U : ListOf d) :
    H.small M U = Tube.ordinary H.code 50 120 H.n (H.free U) H.paths Λ
      H.price H.discount H.field M (H.bits U) := rfl

lemma unit (M : Sensor Λ) (U : ListOf d) (z : ∀ s, M ∅ s = 1) :
    H.kernel M U ∅ = 1 :=
  Profile.weight_empty (H := H.profile U) fee_empty (fun _ => z _)

lemma price_sum (h : U ⊆ H.objects) (q : Packed (grid id 50) U) (i : F ⊆ H.free U)
    (j : F ⊆ Λ) (M : Sensor Λ) (T : Region d) :
    ∑ s ∈ fiber H.code F, H.summand M (s ⊻ shift H.code 120 U) T =
      (Parity.multiplicity H.code : ℂ) * H.cost U * ((∏ x ∈ F, H.price x) *
        Tube.opposite H.code F H.paths (H.bits U) (M T) H.field) := by
  have h' : U ⊆ large H.code 50 120 H.n H.allowedSites := h
  have f : F ⊆ allowed Λ H.allowedSites 50 U := i
  have e := (allowed_remote f j).disjoint.symm
  have z : (Parity.multiplicity H.code : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (multiplicity_pos H.code).ne'
  rw [cost,if_pos q,Tube.opposite,avg,← mul_div_assoc,← mul_div_assoc,
    eq_div_iff z,tally,mul_sum,mul_sum,sum_mul]
  refine sum_congr rfl fun s a => ?_
  rw [summand,(large_translate h' q f j s).mpr (in_fiber.mp a),prod_union e,Parity.assoc,
    translate,bits]
  ring

lemma grouped (h : U ⊆ H.objects) (j : F ⊆ Λ) (M : Sensor Λ) :
    (if Packed (grid id 50) U ∧ F ⊆ H.free U ∧ Light H.code (grid id 50) 120 H.n F
    then ∑ s ∈ fiber H.code F, ∑ T ∈ Λ.powerset, H.summand M (s ⊻ shift H.code 120 U) T else 0) =
    (Parity.multiplicity H.code : ℂ) * H.cost U * ∑ T ∈ Λ.powerset,
      fee H.code 50 120 H.n (H.free U) H.price F *
        Tube.opposite H.code F H.paths (H.bits U) (M T) H.field := by
  by_cases a : Packed (grid id 50) U
  · by_cases i : F ⊆ H.free U ∧ Light H.code (grid id 50) 120 H.n F
    · rw [if_pos ⟨a,i⟩,sum_comm,mul_sum,fee,if_pos i]
      exact sum_congr rfl fun T _ => H.price_sum h a i.1 j M T
    simp only [a,true_and,i,if_false,fee,zero_mul,sum_const_zero,mul_zero]
  simp only [a,false_and,if_false,cost,mul_zero,zero_mul]

theorem formula (h : Complete H.code 50 120) (i : Disjoint H.code.cells H.paths)
    (j : H.paths ⊆ Λ) (k : (H.discount : ℂ) ≠ 1) (M : Sensor Λ) :
    H.raw M = H.scale * H.sum M := by
  rw [raw,light_sum h i H.allowedSites H.n,sum,mul_sum]
  refine sum_congr rfl fun U v => ?_
  have f := collect_normal (Ω := Λ) (P := H.paths) (Z := H.code) (D := H.free U)
    (M := M) (b := H.bits U) (R := 50) (c := 120) (n := H.n) (p := H.price)
    (μ := H.field) k
  rw [inter_eq_right.mpr j] at f
  refine Eq.trans (sum_congr rfl (fun _ t => H.grouped (mem_powerset.mp v)
    ((mem_powerset.mp t).trans sdiff_subset) M)) ?_
  rw [← mul_sum,← f]
  change _ = H.scale * (_ * Dilute.Z
    ((normal H.code 50 120 H.n (H.free U) H.paths H.price H.discount H.field (H.bits U)).weight
      (shifted M (H.bits U))) (flags Λ))
  rw [scale]
  ring

end Bath
end Gibbs.Open3
