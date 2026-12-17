import Gibbs.Open3.Economy

/-! # Altering only the side terms in the small partition function -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open Gibbs.Bicolor hiding count
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d k n R L a c r : ℕ} {Λ C X Y D F P T Ω : Region d}
  {A B : Flags d} {U V : Finset (Region d)} {M N : Sensor Λ} {x : Site d}
  {Z : Code Λ} {s t b : Bits Λ} {p : Site d → ℂ} {μ : ℂ} {γ : ℝ}

namespace Bath
variable {H : Bath Λ} {I J : Sensor Λ} {q : ℝ}

open Gas Real
variable {T₀ : ℕ} {g g' : Gas.Parameters d 50 480}

variable {J' : Bath Λ} {e : Economy d}

structure Edit (H J' : Bath Λ) (M N : Sensor Λ) (F : Region d) : Prop where
  code : H.code = J'.code
  level : H.n = J'.n
  paths : H.paths = J'.paths
  discount : H.discount = J'.discount
  field : H.field = J'.field
  offset : H.offset = J'.offset
  outside : ∀ x ∈ Λ, x ∉ F → (x ∈ H.allowedSites ↔ x ∈ J'.allowedSites)
  price : ∀ x ∈ Λ, x ∉ F → H.price x = J'.price x
  mask : ∀ W ⊆ Λ, Apart 50 F W → ∀ s, M W s = N W s

lemma Edit.symm (p : Edit H J' M N F) : Edit J' H N M F :=
  ⟨p.code.symm,p.level.symm,p.paths.symm,p.discount.symm,p.field.symm,p.offset.symm,
    fun x i t => (p.outside x i t).symm,fun x i t => (p.price x i t).symm,
    fun W i h s => (p.mask W i h s).symm⟩

lemma Edit.agree (p : Edit H J' M N F) :
    AgreesAway loc 50 480 (flags Λ) (H.kernel M ∅) (J'.kernel N ∅) F := by
  intro A i j
  have w := miss j (by decide)
  have h : ∀ x ∈ cell A, x ∉ F := fun _ k f => w _ f _ k (near_self _ _)
  rw [kernel_empty,kernel_empty,p.code,p.level,p.paths,p.discount,p.field,p.offset,
    patch_fee (fun _ k => p.outside _ (flags_in i k) (h _ k))
      (fun _ k => p.price _ (flags_in i k) (h _ k))]
  exact patch_sensor (p.mask _ (mask_sub.trans (flags_in i))
    (fun _ k _ l => w _ k _ (mask_sub l)))

lemma Edit.le (p : Edit H J' M N F) (a : e.Admits H M) (b : e.Admits J' N) :
    ‖H.small M ∅‖ ≤ ‖J'.small N ∅‖ * exp (2*F.card) := by
  have u := a.regular.valid a.simple a.gas ∅
  have v := b.regular.valid b.simple b.gas ∅
  have q := Gas.compare u v (sparse _) p.agree
  have s := (Complex.re_le_norm _).trans q
  rw [Complex.sub_re] at s
  rw [small,small,← u.exp (sparse _),← v.exp (sparse _),Complex.norm_exp,Complex.norm_exp,
    ← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right e.g.small (Nat.cast_nonneg (α := ℝ) F.card)]

end Bath
end Gibbs.Open3
