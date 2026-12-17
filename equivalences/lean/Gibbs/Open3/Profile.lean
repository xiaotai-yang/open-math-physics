import Gibbs.Open3.Palette
import Gibbs.Open3.Average

/-! # A scalar profile evaluated on each syndrome fiber

A zero price excludes an inadmissible defect configuration. The mask
profile may include a test, and a translated background is absorbed in
the two functions of the input bits.
-/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Parity Gibbs.Bicolor Gibbs.Polymer
open scoped Classical
namespace Gibbs.Open3
variable {d k n R L a c : ℕ} {Λ X Y A B D P T F G Ω : Region d}
  {U V : Flags d} {Z : Code Λ} {s t : Bits Λ} {x : Site d}

abbrev Sensor (Λ : Region d) := Region d → Bits Λ → ℂ
structure Profile (Λ : Region d) where
  code : Code Λ
  paths : Region d
  price : Region d → ℂ
  mark : Site d → Bits Λ → ℂ

namespace Profile
variable {Ω' : Region d} {H : Profile Λ} {M N J : Sensor Λ}

def tags (H : Profile Λ) (A : Region d) (s : Bits Λ) : ℂ :=
  ∏ x ∈ A, H.mark x s
def value (H : Profile Λ) (M : Sensor Λ) (U : Flags d) (s : Bits Λ) :=
  M (mask U) s * H.tags (selected H.paths U) s
def weight (H : Profile Λ) (M : Sensor Λ) (U : Flags d) :=
  H.price (syndrome H.paths U) *
    avg H.code (syndrome H.paths U) (H.value M U)

def Local (M : Sensor Λ) (Ω X : Region d) (k : ℕ) :=
  ∀ A ⊆ Ω, Reads (window Λ A X k) (M A)

def Pair (M N J : Sensor Λ) (Ω : Region d) (R : ℕ) :=
  ∀ A ⊆ Ω, ∀ B ⊆ Ω, Apart R A B → ∀ s, J (A ∪ B) s = M A s * N B s

def PairAt (M N J : Sensor Λ) (Ω X Y : Region d) (R : ℕ) :=
  ∀ A ⊆ Ω, ∀ B ⊆ Ω, Apart R A B → Apart R X B → Apart R Y A →
    ∀ s, J (A ∪ B) s = M A s * N B s

lemma Pair.at_tests (h : Pair M N J Ω R) : PairAt M N J Ω X Y R :=
  fun _ i _ j a _ _ => h _ i _ j a

structure Legal (H : Profile Λ) (Ω : Region d) (R c n : ℕ) : Prop where
  inside : Ω ⊆ Λ
  reads : ∀ x ∈ H.paths, Reads {x} (H.mark x)
  unit : H.price ∅ = 1
  factors : ∀ A ⊆ Ω, ∀ B ⊆ Ω, Apart R A B → H.price (A ∪ B) = H.price A * H.price B
  admissible : ∀ A ⊆ Ω, H.price A ≠ 0 → Light H.code (grid id R) c n A

lemma weight_empty (h : H.price ∅ = 1) (z : ∀ s, M ∅ s = 1) : H.weight M ∅ = 1 := by
  have k : H.value M ∅ = fun _ => 1 := by
    funext s
    simp [value,selected,tags,mask,defects,z]
  rw [weight,k]
  simp only [syndrome,defects,pick_nil,empty_sdiff,h,one_mul]
  exact avg_one H.code.zero

lemma Legal.reader (h : H.Legal Ω R c n) (l : Local M Ω X k) (i : U ⊆ flags Ω) :
    Reads (window Λ (cell U) X k) (H.value M U) := by
  intro s t e
  have m : Match (window Λ (mask U) X k) s t :=
    e.shrink (union_subset (window_mask _ _ _ _) subset_union_right)
  rw [value,value,l _ (mask_sub.trans (flags_in i)) _ _ m]
  refine congrArg (_ * ·) (prod_congr rfl fun x j => h.reads x (mem_inter.mp j).2 _ _
    (e.shrink (singleton_subset_iff.mpr (mem_union_left _ ?_))))
  exact sub_hood ((flags_in i).trans h.inside) (selected_sub j)

lemma weight_join (r : R ≤ L) (i : U ⊆ flags Ω) (j : V ⊆ flags Ω)
    (m : Separated loc R L U V) (b : PairAt M N J Ω X Y R)
    (v : Avoids loc R L V X) (u : Avoids loc R L U Y) (H : Profile Λ) (s : Bits Λ) :
    H.value J (U ∪ V) s = H.value M U s * H.value N V s := by
  have g := b _ (mask_sub.trans (flags_in i)) _ (mask_sub.trans (flags_in j))
    (fun _ a _ z => far m r _ (mask_sub a) _ (mask_sub z))
    (fun _ a _ z => miss v r _ a _ (mask_sub z))
    (fun _ a _ z => miss u r _ a _ (mask_sub z)) s
  have u := (Bicolor.disjoint m r).mono (selected_sub (P := H.paths)) (selected_sub (P := H.paths))
  simp only [value,mask,pick_join,g,tags,selected_join,prod_union u]
  rw [mul_mul_mul_comm]

/-- Only nonzero prices require representatives. -/
lemma Legal.factor (h : H.Legal Ω R c n) (r : R ≤ L)
    (l : Gluing.LightSplit H.code Ω' k a R c L n X Y)
    (v : Ω ⊆ Ω') (t : Gluing.Ground H.code a ∨ Small Ω (L*(n+1)))
    (p : Local M Ω X k) (q : Local N Ω Y k) (b : PairAt M N J Ω X Y R)
    (i : U ⊆ flags Ω) (j : V ⊆ flags Ω) (m : Separated loc R L U V)
    (u : Avoids loc R L V X) (w : Avoids loc R L U Y) :
    H.weight J (U ∪ V) = H.weight M U * H.weight N V := by
  have f := flags_in i
  have g := flags_in j
  have x := (syndrome_sub (P := H.paths)).trans f
  have y := (syndrome_sub (P := H.paths)).trans g
  have a' := h.factors _ x _ y (fun _ e _ d => far m r _ (syndrome_sub e) _ (syndrome_sub d))
  rw [weight,weight,weight,syndrome_join,a']
  by_cases o : H.price (syndrome H.paths U) = 0
  · rw [o,zero_mul,zero_mul,zero_mul,zero_mul]
  by_cases z : H.price (syndrome H.paths V) = 0
  · rw [z,mul_zero,zero_mul,zero_mul,mul_zero]
  have d := l _ (f.trans h.inside) _ (g.trans h.inside) (f.trans v) (g.trans v)
    (separate m) (avoids u) (avoids w)
    (t.imp_right fun e => fun _ j _ k => e _ (union_subset f g j) _ (union_subset f g k))
    _ syndrome_sub _ syndrome_sub (h.admissible _ x o) (h.admissible _ y z)
  rw [show H.value J (U ∪ V) = _ from funext (weight_join r i j m b u w H)]
  rw [d.factor ((Bicolor.disjoint m r).mono syndrome_sub syndrome_sub)
    (h.reader p i) (h.reader q j),mul_mul_mul_comm]

lemma Legal.splits (h : H.Legal Ω R c n) (r : R ≤ L)
    (l : Gluing.LightSplit H.code Ω' k a R c L n ∅ ∅)
    (v : Ω ⊆ Ω') (t : Gluing.Ground H.code a ∨ Small Ω (L*(n+1)))
    (p : Local M Ω ∅ k) (b : Pair M M M Ω R) :
    Splits loc R L (flags Ω) (H.weight M) :=
  fun _ i _ j m => h.factor r l v t p p b.at_tests i j m (absent _ _ _) (absent _ _ _)

end Profile
end Gibbs.Open3
