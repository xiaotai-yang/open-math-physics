import Gibbs.Recovery.Bootstrap

/-!
# A network of elementary interactions

There is one label per Pauli term. Each label has a pulse P and a
commutator G. The pulse flips the sign of some commutators. The two end
generators need not have bounded strength.
-/
noncomputable section
open Real Set
namespace Gibbs.Recovery

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A common family of controls for the two cuts and the full evolution. -/
structure Network (X ι : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  left : Set (Endo X)
  right : Set (Endo X)
  P : ι → Endo X
  G : ι → Endo X
  cost : ι → ℝ
  near : Finset ι
  far : Finset ι
  flips : ι → Finset ι

namespace Network

variable (n : Network X ι)

def mix (a : ι → ℝ) : Endo X := ∑ j, (a j:ℂ) • n.G j

omit [DecidableEq ι] in
lemma mix_apply (a : ι → ℝ) (x : X) :
    n.mix a x = ∑ j, (a j:ℂ) • n.G j x := by
  simp only [mix, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]

def allowed (a : ι → ℝ) : Prop := ∀ j, |a j| ≤ n.cost j

def full : Moves X :=
  ⟨{K | ∃ L ∈ n.left, ∃ R ∈ n.right, ∃ a, n.allowed a ∧ K = L + R + n.mix a}, range n.P⟩

def cut : Moves X :=
  ⟨{K | ∃ L ∈ n.left, ∃ a, n.allowed a ∧ (∀ i ∈ n.far, a i = 0) ∧ K = L + n.mix a},
    range n.P⟩

def source : Moves X := ⟨n.left,range n.P⟩

def trimmed (a : ι → ℝ) := fun i => if i ∈ n.far then 0 else a i

def change (i : ι) (a : ι → ℝ) := fun j => if j ∈ n.flips i then -a j else a j

def startCost := 2 * ∑ i ∈ n.near, n.cost i
def endCost (w : ι → ℝ) := ∑ i ∈ n.far, n.cost i * w i

def SpeedAt (w : ι → ℝ) (v : ℝ) :=
  0 ≤ v ∧ (∀ i, 0 < w i) ∧ (∀ i ∈ n.near, 1 ≤ w i) ∧
    ∀ i ∉ n.near, 4 * ∑ j ∈ n.flips i, n.cost j * w j ≤ v*w i

structure Rules : Prop where
  pos : ∀ i, 0 ≤ n.cost i
  zero : (0 : Endo X) ∈ n.right
  commute : ∀ i j x, n.P i (n.P j x) = n.P j (n.P i x)
  internal : ∀ i ∉ n.near, ∀ L ∈ n.left, ∀ x, n.P i (L x) = L (n.P i x)
  sign : ∀ i j x, n.P i (n.G j x) =
    if j ∈ n.flips i then -(n.G j (n.P i x)) else n.G j (n.P i x)

structure Data (A B : Set X) (V : Set (Probe X)) : Prop where
  seeds : ∀ ⦃s x⦄, Path n.source A s x → x ∈ A
  inside : ∀ ⦃s x⦄, Path n.cut A s x → x ∈ B
  local_read : ∀ φ ∈ V, ∀ x ∈ B, ‖φ x‖ ≤ 1
  remote : ∀ R ∈ n.right, ∀ x ∈ B, R x = 0
  quiet : ∀ i ∉ n.near, ∀ x ∈ A, n.P i x = x
  test : ∀ ⦃u φ⦄, Back n.full V u φ → ∀ i x, ∃ ψ, Back n.full V u ψ ∧
    ‖φ (n.G i x)‖ ≤ ‖ψ ((n.P i - 1) x)‖

lemma Rules.below (r : n.Rules) : n.cut.below n.full := by
  refine ⟨?_,Subset.rfl⟩
  rintro _ ⟨L,l,a,h,_,rfl⟩
  exact ⟨L,l,0,r.zero,a,h,by rw [add_zero]⟩

omit [Fintype ι] in
lemma allowed.trim {n : Network X ι} {a : ι → ℝ} (h : n.allowed a) :
    n.allowed (n.trimmed a) := by
  intro i
  unfold trimmed
  split
  · rw [abs_zero]
    exact (abs_nonneg _).trans (h i)
  · exact h i

omit [Fintype ι] in
lemma allowed.toggle {n : Network X ι} {a : ι → ℝ} (h : n.allowed a) (i) :
    n.allowed (n.change i a) := by
  intro j
  unfold change
  split <;> simpa using h j

lemma Rules.flip (r : n.Rules) (i) (a : ι → ℝ) (x : X) :
    n.P i (n.mix a x) = n.mix (n.change i a) (n.P i x) := by
  rw [mix_apply, map_sum, mix_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, r.sign, change]
  split <;> simp

lemma Rules.defect (r : n.Rules) {i} (hi : i ∉ n.near) {L} (l : L ∈ n.left)
    (a : ι → ℝ) (x : X) :
    Gibbs.defect (L+n.mix a) (L+n.mix (n.change i a)) (n.P i-1) x =
      n.mix (n.change i a) x - n.mix a x := by
  simp only [Gibbs.defect, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, map_add, map_sub, r.internal i hi L l, r.flip]
  abel

end Network
end Gibbs.Recovery
