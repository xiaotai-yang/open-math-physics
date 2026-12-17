import Gibbs.Open3.Book

/-! # Reading the list and suppressing all field flags -/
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

lemma log_reads (H : Bath Λ) (m : Simple M) {L' : Finset (Index d)} (i : L' ⊆ book Λ) :
    Optional.Reads H.objects L' (shadow Λ) area (H.entry M) := by
  refine ⟨fun _ _ => sub_self _,?_⟩
  intro Q t U _ V j v
  have y : Misses Λ (area Q) V :=
    fun _ k => disjoint_left.mpr fun x a b => v _ k ⟨x,a,b⟩
  rw [entry,entry]
  exact congrArg (· - _) (line_eq fun A u =>
    kernel_join y (area_sub (i t)) j m.reader (empty_subset _) (flags_iff.mpr (cell_in u)) U)

def bare (H : Bath Λ) := { H with discount := 0, field := 0 }

lemma Regular.bare (h : Regular H) : Regular H.bare := ⟨h.ground,h.copies⟩

lemma bare_fits (a : ∀ x ∈ H.allowedSites, ‖H.price x‖ ≤ q)
    (b : ∀ T ⊆ Λ, ∀ s, ‖M T s‖ ≤ q ^ T.card) (p : 0 ≤ q) :
    Fits H.bare M q :=
  ⟨p,a,le_rfl,zero_lt_one,by simpa [bare] using p,b⟩

lemma bare_line (h : Disjoint (area Q) H.paths) (M : Sensor Λ) (U : ListOf d) :
    line (H.kernel M U) Q = line (H.bare.kernel M U) Q := by
  apply line_eq
  intro A i
  have o : selected H.paths A = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ j =>
      disjoint_left.mp h (cell_in i (selected_sub j)) (mem_inter.mp j).2
  rw [kernel_patch,kernel_patch,patch_unmarked o]
  rfl

lemma cheap_entry (r : Regular H) (m : Simple M) (b : Fits H.bare M g'.activity)
    (i : Q ∈ book Λ) (h : Disjoint (area Q) H.paths) (U : ListOf d) :
    |H.entry M Q U| ≤ 2 * g'.majorant Q := by
  rw [entry,bare_line h,bare_line h M ∅]
  exact entry_bound r.bare m b i U

lemma log_local (i : Q ∈ book Λ) (m : Simple M)
    (e : ∀ x ∈ area Q, ∀ y ∈ flat U, ¬Near 50 x y)
    (u : H.code.read t = ∅) (j : Match (hood Λ (area Q) 2) (t ⊻ b) (shift H.code 120 U)) :
    line (H.kernel M U) Q =
    line (patch H.code H.n H.allowedSites H.paths H.price H.discount H.field
      M (b ⊻ H.offset)) Q := by
  apply line_eq
  intro A z
  apply kernel_ground (z.trans (flat_flags i)) m.reader (fun x k => e x (cell_in z k)) u
  apply j.shrink
  intro y k
  obtain ⟨a,x,v,g⟩ := mem_hood.mp k
  exact mem_hood.mpr ⟨a,x,cell_in z v,g⟩

lemma entry_zero (i : Q ∈ book Λ) (m : Simple M)
    (e : ∀ x ∈ area Q, ∀ y ∈ flat U, ¬Near 50 x y)
    (u : H.code.read t = ∅) (j : Match (hood Λ (area Q) 2) t (shift H.code 120 U)) :
    H.entry M Q U = 0 := by
  have v := log_local (b := zeros Λ) i m e u (by rwa [Parity.add_zero])
  rw [entry,v,Parity.zero_add,kernel_empty,sub_self]

theorem long_tail (a : 1 ≤ g.a) (Λ : Region d) (N₀ : ℕ) :
    ∑ Q ∈ long Λ N₀, 2 * g.majorant Q * exp (count Q) ≤
      2 * (exp (-(g.a-1)*N₀) * Λ.card) := by
  simp only [mul_assoc,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  simpa only [one_mul] using g.total_tail (sparse _) (flags_loc (Λ := Λ)) a
    (long_sub (Λ := Λ) (N₀ := N₀)) (fun Q i => Nat.cast_le.mpr (mem_filter.mp i).2)

theorem long_cost (r : Regular H) (m : Simple M) (h : Fits H M g.activity)
    (e : ∑ Q ∈ long Λ N₀, 2 * g.majorant Q * exp (count Q) ≤ C) (U : ListOf d) :
    |∑ Q ∈ long Λ N₀, H.entry M Q U| ≤ C := by
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ e)
  exact sum_le_sum fun _ i => (entry_bound r m h (long_sub i) U).trans
    (le_mul_of_one_le_right (mul_nonneg zero_le_two (g.majorant_nonneg _))
      (one_le_exp (Nat.cast_nonneg _)))

end Bath
end Gibbs.Open3
