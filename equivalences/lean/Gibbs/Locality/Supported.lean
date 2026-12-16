import Gibbs.Locality.Support

/-!
# Support calculus on the ambient algebra
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs
variable {α : Type*} [DecidableEq α] {Λ X Y : Finset α}
  {A B : Op (Bits Λ)}

def Supported (X : Finset α) (A : Op (Bits Λ)) := Central (Λ \ X) A

lemma Supported.off (h : Supported X A) (x : Λ) (hx : x.val ∉ X) : CentralAt x A :=
  h x (mem_sdiff.mpr ⟨x.property,hx⟩)

lemma Supported.of_local (h : X ⊆ Λ) (A : Op (Bits X)) :
    Supported X (localOp h A) := fun x hx =>
  ⟨onsite_disjoint x 0 h (mem_sdiff.mp hx).2 _, onsite_disjoint x 2 h (mem_sdiff.mp hx).2 _⟩

lemma Supported.onsite (x : Λ) (hx : x.val ∈ X) (a : Axis) :
    Supported X (Gibbs.onsite Λ (x,a)) := by
  intro y hy
  have n : x.val ≠ y.val := fun e => (mem_sdiff.mp hy).2 (e ▸ hx)
  exact ⟨onsite_commute n _ _, onsite_commute n _ _⟩

lemma Supported.weaken (h : Supported X A) (u : X ⊆ Y) : Supported Y A :=
  fun x hx => h.off x (fun e => (mem_sdiff.mp hx).2 (u e))

lemma Supported.full (A : Op (Bits Λ)) : Supported Λ A :=
  fun x hx => ((mem_sdiff.mp hx).2 x.property).elim

lemma Supported.one (X : Finset α) : Supported X (1 : Op (Bits Λ)) :=
  fun _ _ => ⟨Commute.one_left _,Commute.one_left _⟩


lemma Supported.mul (h : Supported X A) (k : Supported X B) : Supported X (A*B) :=
  fun x hx => ⟨(h x hx).1.mul_left (k x hx).1, (h x hx).2.mul_left (k x hx).2⟩

lemma Supported.product (h : Supported X A) (k : Supported Y B) : Supported (X ∪ Y) (A*B) :=
  (h.weaken subset_union_left).mul (k.weaken subset_union_right)

lemma Supported.sub (h : Supported X A) (k : Supported X B) : Supported X (A-B) :=
  fun x hx => ⟨(h x hx).1.sub_left (k x hx).1,(h x hx).2.sub_left (k x hx).2⟩

lemma Supported.pinch (h : Supported X A) (k : Supported X B) :
    Supported X (Gibbs.pinch A B) :=
  fun x hx => ⟨commute_pinch (k x hx).1 (h x hx).1,commute_pinch (k x hx).2 (h x hx).2⟩

lemma Supported.twirl (h : Supported X A) (x : Λ) :
    Supported (X.erase x.val) (Gibbs.twirl x A) := by
  intro y hy
  by_cases p : x = y
  · subst y
    exact twirl_central _ _
  · have e : x.val ≠ y.val := fun u => p (Subtype.ext u)
    exact (h.off y (fun v => (mem_sdiff.mp hy).2
      (mem_erase.mpr ⟨Ne.symm e,v⟩))).twirl_other e

theorem Supported.scalar (h : Supported ∅ A) : ∃ z : ℂ, A = z • (1 : Op (Bits Λ)) := by
  obtain ⟨B,rfl⟩ := Central.support h (empty_subset _)
  let s : Bits (∅ : Finset α) := fun _ => false
  have u (v : Bits (∅ : Finset α)) : v = s := by
    funext i
    exact (notMem_empty _ i.property).elim
  have e : B = B s s • (1 : Op (Bits (∅ : Finset α))) := by
    ext i j : 1
    rw [u i, u j, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  exact ⟨B s s, by nth_rw 1 [e]; rw [map_smul, map_one]⟩

end Gibbs
