import Gibbs.Open3.Economy

/-! # The empty large-defect sector with a reversed side line -/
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

variable {Q : Index d}

def loss (H : Bath Λ) (M : Sensor Λ) (s : Bits Λ) (Q : Index d) :=
  line (H.kernel M ∅) Q - line (H.atOffset M s) Q

lemma loss_control (r : Regular H) (m : Simple M) (h : Fits H M g.activity)
    (k : Fits H.bare M g'.activity) (s : Bits Λ) :
    Control Λ H.paths g g' (H.loss M s) := by
  constructor
  · intro Q i
    rw [loss,atOffset_eq,two_mul]
    exact (abs_sub ..).trans (add_le_add (line_bound (r.valid m h _) i)
      (line_bound ((r.change s).valid m (h.change s) _) i))
  intro Q i j
  rw [loss,atOffset_eq,bare_line j,bare_line (H := H.adjust s) j,two_mul]
  exact (abs_sub ..).trans (add_le_add (line_bound (r.bare.valid m k _) i)
    (line_bound ((r.bare.change s).valid m (k.change s) _) i))

lemma loss_zero (m : Simple M) (o : H.offset = zeros Λ) (i : Q ∈ book Λ)
    (u : H.code.read t = ∅) (j : Match (hood Λ (area Q) 2) t s) : H.loss M s Q = 0 := by
  rw [loss,kernel_empty,o,atOffset,sub_eq_zero]
  symm
  apply line_eq
  intro A k
  apply patch_ground (k.trans (flat_flags i)) m.reader u
  rw [Parity.add_zero,window,union_empty]
  apply j.shrink
  intro y l
  obtain ⟨a,x,b,h⟩ := mem_hood.mp l
  exact mem_hood.mpr ⟨a,x,cell_in k b,h⟩

lemma loss_eq (r : Regular H) (m : Simple M) (k : Fits H M g.activity)
    (o : H.offset = zeros Λ) (i : Ω ⊆ Λ) (s : Bits Λ) :
    ∑ Q ∈ book Ω, H.loss M s Q = -H.response M s Ω := by
  rw [response_eq r m k i,o,Parity.add_zero,← sum_neg_distrib]
  simp only [neg_sub,loss]

lemma loss_log (r : Regular H) (m : Simple M) (k : Fits H M g.activity) (s : Bits Λ) :
    ∑ Q ∈ book Λ, H.loss M s Q =
      log ‖H.small M ∅‖ - log ‖(H.adjust s).small M ∅‖ := by
  simp only [loss,atOffset_eq,sum_sub_distrib,log_small r m k,log_small (r.change s) m (k.change s)]

end Bath
end Gibbs.Open3
