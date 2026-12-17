import Gibbs.Open3.Bath

/-! # Comparing translated local averages on a patch -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Bicolor
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d k n R L a c r : ℕ} {Λ C X Y D F P T Ω : Region d}
  {A B : Flags d} {U V : Finset (Region d)} {M N : Sensor Λ} {x : Site d}
  {Z : Code Λ} {s t b : Bits Λ} {p : Site d → ℂ} {μ : ℂ} {γ : ℝ}

def patch (Z : Code Λ) (n : ℕ) (D P : Region d) (p : Site d → ℂ) (γ : ℝ) (μ : ℂ)
    (M : Sensor Λ) (b : Bits Λ) :=
  (normal Z 50 120 n D P p γ μ b).weight (shifted M b)

variable {D' : Region d} {p' : Site d → ℂ} {v : Bits Λ}

lemma patch_ground (i : A ⊆ flags Λ) (l : Profile.Local M Λ X 2)
    (u : Z.read v = ∅) (m : Match (window Λ (cell A) X 2) (v ⊻ t) s) :
    patch Z n D P p γ μ M s A = patch Z n D P p γ μ M t A := by
  rw [patch,patch,normal_eval,normal_eval]
  let w := fun b => M (mask A) b * ∏ x ∈ selected P A, marked γ μ b x
  have h : Reads (window Λ (cell A) X 2) w := profile_reads i l
  congr 1
  change avg Z _ (translate s w) = avg Z _ (translate t w)
  rw [← shift_avg u (translate t w)]
  apply same_avg
  intro z _
  rw [translate,translate,translate,Parity.assoc]
  exact h _ _ ((show Match (window Λ (cell A) X 2) z z from fun _ _ => rfl).pair m.symm)

lemma patch_match (i : A ⊆ flags Λ) (l : Profile.Local M Λ X 2)
    (m : Match (window Λ (cell A) X 2) s t) :
    patch Z n D P p γ μ M s A = patch Z n D P p γ μ M t A :=
  patch_ground i l Z.zero (by rw [Parity.zero_add];exact m.symm)

lemma patch_fee (v : ∀ x ∈ cell A, x ∈ D ↔ x ∈ D') (q : ∀ x ∈ cell A, p x = p' x) :
    patch Z n D P p γ μ M s A = patch Z n D' P p' γ μ M s A := by
  have b : syndrome P A ⊆ D ↔ syndrome P A ⊆ D' :=
    ⟨fun h _ j => (v _ (syndrome_sub j)).mp (h j),fun h _ j => (v _ (syndrome_sub j)).mpr (h j)⟩
  simp only [patch,normal_eval,fee,b,
    prod_congr (s₁ := syndrome P A) (g := p') (f := p) rfl (fun x j => q x (syndrome_sub j))]

lemma patch_sensor (v : ∀ s, M (mask A) s = N (mask A) s) :
    patch Z n D P p γ μ M b A = patch Z n D P p γ μ N b A := by
  rw [patch,patch,normal_eval,normal_eval]
  simp_rw [v]

lemma patch_unmarked (v : selected P A = ∅) :
    patch Z n D P p γ μ M b A = patch Z n D P p 0 0 M b A := by
  rw [patch,patch,normal_eval,normal_eval,v]
  simp only [prod_empty]

namespace Bath
variable {H : Bath Λ}

lemma kernel_patch (H : Bath Λ) (M : Sensor Λ) (U : ListOf d) :
    H.kernel M U = patch H.code H.n (H.free U) H.paths H.price H.discount H.field M (H.bits U) :=
  rfl

lemma kernel_empty (H : Bath Λ) (M : Sensor Λ) :
    H.kernel M ∅ =
      patch H.code H.n H.allowedSites H.paths H.price H.discount H.field M H.offset := by
  rw [kernel_patch,free_empty,bits_empty]

lemma free_eq (h : ∀ y ∈ flat U, ¬Near 50 x y) :
    x ∈ H.free U ↔ x ∈ H.allowedSites := by
  rw [free,allowed,mem_sdiff]
  refine ⟨And.left,fun a => ⟨a,?_⟩⟩
  intro j
  obtain ⟨_,y,l,q⟩ := mem_hood.mp j
  exact h _ l q.symm

lemma kernel_ground (i : A ⊆ flags Λ) (l : Profile.Local M Λ ∅ 2)
    (e : ∀ x ∈ cell A, ∀ y ∈ flat U, ¬Near 50 x y)
    (u : H.code.read v = ∅) (m : Match (hood Λ (cell A) 2) (v ⊻ t) (shift H.code 120 U)) :
    H.kernel M U A = patch H.code H.n H.allowedSites H.paths H.price H.discount H.field
      M (t ⊻ H.offset) A := by
  rw [kernel_patch,patch_fee (fun x j => free_eq (H := H) (e x j))
    (fun _ _ => rfl)]
  apply patch_ground i l u
  rw [window,union_empty,bits,← Parity.assoc]
  exact m.pair (fun _ _ => rfl)

lemma kernel_plain (i : A ⊆ flags Λ) (l : Profile.Local M Λ ∅ 2)
    (e : ∀ x ∈ cell A, ∀ y ∈ flat U, ¬Near 50 x y)
    (u : H.code.read v = ∅) (m : Match (hood Λ (cell A) 2) v (shift H.code 120 U)) :
    H.kernel M U A = H.kernel M ∅ A := by
  rw [kernel_empty,← Parity.zero_add H.offset]
  exact kernel_ground i l e u (by rwa [Parity.add_zero])

end Bath
end Gibbs.Open3
