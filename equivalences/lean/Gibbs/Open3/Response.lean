import Gibbs.Open3.Accounting

/-! # Exact comparisons on an induced region -/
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

variable {Q : Index d} {N₀ : ℕ} {w w' : Flags d → ℂ} {K C : ℝ}

def adjust (H : Bath Λ) (s : Bits Λ) := { H with offset := s }
def atOffset (H : Bath Λ) (M : Sensor Λ) (s : Bits Λ) :=
  patch H.code H.n H.allowedSites H.paths H.price H.discount H.field M s
def regionSum (H : Bath Λ) (M : Sensor Λ) (s : Bits Λ) (Ω : Region d) :=
  Dilute.Z (H.atOffset M s) (flags Ω)
def response (H : Bath Λ) (M : Sensor Λ) (s : Bits Λ) (Ω : Region d) :=
  log ‖H.regionSum M (s ⊻ H.offset) Ω‖ - log ‖H.regionSum M H.offset Ω‖

lemma atOffset_eq (H : Bath Λ) (M : Sensor Λ) (s : Bits Λ) :
    H.atOffset M s = (H.adjust s).kernel M ∅ := by
  rw [kernel_empty]; rfl

lemma offset_eq (H : Bath Λ) (M : Sensor Λ) :
    H.atOffset M H.offset = H.kernel M ∅ := (kernel_empty _ _).symm

lemma region_eq (H : Bath Λ) (M : Sensor Λ) (s : Bits Λ) (Ω : Region d) :
    H.regionSum M s Ω = Tube.ordinary H.code 50 120 H.n H.allowedSites H.paths Ω
      H.price H.discount H.field M s := rfl

lemma reverse (H : Bath Λ) (M : Sensor Λ) (s : Bits Λ) (Ω : Region d) :
    (H.adjust s).response M s Ω = -(H.adjust (zeros Λ)).response M s Ω := by
  simp only [response,regionSum,atOffset,adjust,Parity.add_self,Parity.add_zero,neg_sub]

lemma Regular.change (h : Regular H) (s : Bits Λ) : Regular (H.adjust s) :=
  ⟨h.ground,h.copies⟩

lemma Fits.change (f : Fits H M q) (s : Bits Λ) : Fits (H.adjust s) M q :=
  ⟨f.pos,f.charge,f.discount,f.lt,f.mark,f.mask⟩

lemma region_log (r : Regular H) (m : Simple M) (u : Fits H M g.activity)
    (i : Ω ⊆ Λ) (s : Bits Λ) :
    log ‖H.regionSum M s Ω‖ = ∑ Q ∈ book Ω, line (H.atOffset M s) Q := by
  have v := (r.change s).valid m (u.change s) ∅
  have f := flags_mono i
  rw [regionSum,atOffset_eq]
  exact g.real_bound (sparse _)
    (fun _ j _ k => v.1 _ (j.trans f) _ (k.trans f))
    (fun _ j => v.2.1 _ (j.trans f)) v.2.2

lemma response_eq (r : Regular H) (m : Simple M) (u : Fits H M g.activity)
    (i : Ω ⊆ Λ) (s : Bits Λ) :
    H.response M s Ω = ∑ Q ∈ book Ω, (line (H.atOffset M (s ⊻ H.offset)) Q -
      line (H.kernel M ∅) Q) := by
  rw [response,region_log r m u i,region_log r m u i,offset_eq,sum_sub_distrib]

lemma region_change (s : Bits Λ) {J : Bath Λ} (t : Bits Λ)
    (z : H.code = J.code) (e : H.n = J.n) (p : H.paths = J.paths)
    (a : H.discount = J.discount) (b : H.field = J.field)
    (v : ∀ x ∈ Ω, x ∈ H.allowedSites ↔ x ∈ J.allowedSites)
    (k : ∀ x ∈ Ω, H.price x = J.price x)
    (o : ∀ X ⊆ Ω, ∀ u, M X u = N X u) (d : s = t) :
    ∀ A ⊆ flags Ω, H.atOffset M s A = J.atOffset N t A := by
  intro A f
  rw [atOffset,atOffset,z,e,p,a,b,d,
    patch_fee (fun _ j => v _ (flags_in f j)) (fun _ j => k _ (flags_in f j))]
  exact patch_sensor (o _ (mask_sub.trans (flags_in f)))

end Bath
end Gibbs.Open3
