import Gibbs.Geometry.Assembly
import Gibbs.Tables.Spatial

/-!
# Site fields on edge qubits

The support assigned to every term is the singleton containing its qubit.
The coefficient may vary from site to site and may be complex.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator Classical
namespace Gibbs.Open3
variable {d : ℕ} {Λ E : Region d} {a : Axis} {c : Site d → ℂ} {J : ℝ}

def spin (x : Site d) (a : Axis) : Op (Bits ({x} : Region d)) :=
  renameOp (readBit x) (pauli a)

def field (E : Region d) (a : Axis) (c : Site d → ℂ) : Interaction d :=
  Assembly.make (fun x : E => {x.val}) (fun x => c x.val • spin x.val a)

lemma spin_self (x : Site d) (a : Axis) : (spin x a).IsHermitian :=
  embed_hermitian _ (pauli_hermitian _)

lemma spin_norm (x : Site d) (a : Axis) : ‖spin x a‖ = 1 := by
  apply CStarRing.norm_of_mem_unitary
  rw [Unitary.mem_iff,star_eq_conjTranspose,(spin_self x a).eq]
  have w : spin x a * spin x a = 1 := by
    unfold spin
    rw [← map_mul,pauli_square,map_one]
  exact ⟨w,w⟩

lemma field_self (t : ∀ x ∈ E, IsSelfAdjoint (c x)) : HermitianOn Λ (field E a c) :=
  Assembly.hermitian _ _ (fun x => (spin_self _ _).smul (t _ x.property)) _

lemma field_real (c : Site d → ℝ) : HermitianOn Λ (field E a (fun x => c x)) :=
  field_self (fun x _ => by simp [IsSelfAdjoint])

lemma field_range : RangeOn Λ (field E a c) 0 := by
  apply Assembly.finite_range
  intro i x hx y hy
  rw [mem_singleton.mp hx,mem_singleton.mp hy]
  exact near_self _ _

lemma field_incident (p : 0 ≤ J) (h : ∀ x ∈ E, ‖c x‖ ≤ J) :
    Incident Λ (field E a c) J := by
  have n : ∀ x : Site d, (univ.filter fun i : E => x ∈ ({i.val} : Region d)).card ≤ 1 := by
    intro x
    refine card_le_one.mpr fun i u j v => Subtype.ext ?_
    exact (mem_singleton.mp (mem_filter.mp u).2).symm.trans
      (mem_singleton.mp (mem_filter.mp v).2)
  have b (x : E) : ‖c x.val • spin x.val a‖ ≤ J := by
    rw [norm_smul,spin_norm,mul_one]
    exact h _ x.property
  simpa only [Nat.cast_one,one_mul] using
    Assembly.incident (fun x : E => {x.val}) (fun x => c x.val • spin x.val a) p b n Λ

def liftSite (u : E ⊆ Λ) (x : E) : Λ := ⟨x.val,u x.property⟩

lemma field_total (u : E ⊆ Λ) (a : Axis) (c : Site d → ℂ) :
    total Λ (field E a c) = ∑ x : E, c x.val • onsite Λ (liftSite u x,a) := by
  rw [field,Assembly.retain _ _ (fun i => singleton_subset_iff.mpr (u i.property))
    (fun _ => singleton_nonempty _)]
  refine sum_congr rfl fun _ _ => ?_
  rw [map_smul]
  rfl

lemma field_zero (u : E ⊆ Λ) (h : ∀ x ∈ E, c x = 0) (a : Axis) :
    total Λ (field E a c) = 0 := by
  rw [field_total u]
  exact sum_eq_zero fun i _ => by simp [h _ i.property]

def zValue (u : E ⊆ Λ) (c : Site d → ℂ) (s : Bits Λ) :=
  ∑ x : E, c x.val * (if s (liftSite u x) then -1 else 1)

lemma z_site (x : Λ) (s t : Bits Λ) :
    onsite Λ (x,2) s t = if s = t then (if s x then -1 else 1) else 0 := by
  rw [onsite,atSite_apply]
  by_cases e : s = t
  · subst t
    simp [AgreeOff,pauli]
  rw [if_neg e]
  split
  · rename_i a
    have w : s x ≠ t x := by
      intro k
      apply e
      funext y
      by_cases v : y = x
      · rwa [v]
      exact a y (fun j => v (Subtype.ext (mem_singleton.mp j)))
    simp [pauli,w]
  rfl

lemma z_total (u : E ⊆ Λ) (c : Site d → ℂ) :
    total Λ (field E 2 c) = diagonal (zValue u c) := by
  rw [field_total u]
  ext s t : 1
  rw [Matrix.sum_apply,diagonal_apply]
  by_cases e : s = t
  · subst t
    simp [zValue,Matrix.smul_apply,z_site]
  simp [Matrix.smul_apply,z_site,e]

end Gibbs.Open3
