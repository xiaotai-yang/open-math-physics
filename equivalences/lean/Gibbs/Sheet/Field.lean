import Gibbs.Sheet.Family

/-! # The weak complex zero-free property fails on the open restrictions -/
noncomputable section
open Matrix Real Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Sheet
open Peierls
variable {d n : ℕ} {t δ : ℝ}

def row (d : ℕ) (i : Index n) : Site d := face d (i,0)

lemma row_inside (d : ℕ) (i : Index n) : {row d i} ⊆ innerCube d n :=
  singleton_subset_iff.mpr (face_mem _ _)

lemma row_count (hd : 3 ≤ d) (x : Site d) :
    (univ.filter fun i : Index n => x ∈ ({row d i}:Region d)).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro a b ha hb
  have e : face d (a,0) = face d (b,0) :=
    (mem_singleton.mp (mem_filter.mp ha).2).symm.trans (mem_singleton.mp (mem_filter.mp hb).2)
  exact congrArg (fun v : Vertex n => v.1) (face_injective hd e)

def singleField (d : ℕ) (t : ℝ) (i : Index n) : Op (Bits ({row d i}:Region d)) :=
  diagonal fun s => -(t:ℂ)*Complex.I*(spin (s ⟨row d i,mem_singleton_self _⟩):ℂ)

def perturbation (d n : ℕ) (t : ℝ) : Interaction d :=
  Assembly.make (fun i : Index n => {row d i}) (singleField d t)

lemma field_strength (d : ℕ) (i : Index n) (ht : 0 ≤ t) : ‖singleField d t i‖ ≤ t := by
  refine norm_diagonal_bound ht ?_
  intro s
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_real,Complex.norm_I,Complex.norm_real,
    Real.norm_of_nonneg ht,Real.norm_eq_abs,spin_abs,mul_one,mul_one]

lemma field_incident (hd : 3 ≤ d) (n : ℕ) (ht : 0 ≤ t) (u : t ≤ δ) :
    Incident (innerCube d n) (perturbation d n t) δ := by
  have a := Assembly.incident (fun i : Index n => {row d i}) (singleField d t)
    (ht.trans u) (fun i => (field_strength d i ht).trans u) (row_count hd) (innerCube d n)
  rw [Nat.cast_one,one_mul] at a
  exact a

lemma singleton_small (x : Site d) (r : ℕ) : Small {x} r := by
  intro a ha b hb
  rw [mem_singleton.mp ha,mem_singleton.mp hb]
  exact near_self _ _

lemma field_range (d n : ℕ) (t : ℝ) :
    RangeOn (innerCube d n) (perturbation d n t) 0 :=
  Assembly.finite_range _ _ (fun _ => singleton_small _ _) _

lemma field_sum (d n : ℕ) (t : ℝ) :
    plane (readout d n) + total (innerCube d n) (perturbation d n t) =
      diagonal (fun s => complexEnergy t (readout d n s)) := by
  rw [perturbation,Assembly.retain _ _ (row_inside d) (fun _ => singleton_nonempty _)]
  simp only [singleField,localOp_diagonal]
  rw [sum_diagonal,plane,diagonal_add]
  congr 1
  funext s
  rw [complexEnergy,mag,Complex.ofReal_mul,Complex.ofReal_sum,← mul_sum]
  change (energy (readout d n s):ℂ) + -(t:ℂ) * Complex.I *
    (∑ i : Index n, (spin (readout d n s (i,0)):ℂ)) = _
  ring

theorem no_local_zero_free (hd : 3 ≤ d) : ¬ZeroFree (localize (family d)) := by
  intro h
  obtain ⟨δ,hδ,k⟩ := h 0
  obtain ⟨n,hn⟩ := exists_nat_gt (π/δ)
  obtain ⟨t,ht,e⟩ := (flip_symmetry hd n).has_zero
  have u : field n ≤ δ := by
    apply (div_le_iff₀' (by positivity : 0 < (n:ℝ)+1)).mpr
    linarith [(div_lt_iff₀ hδ).mp hn]
  have p := k (exposed d n) (exposed_mem d n) (perturbation d n t) (field_range _ _ _)
    (field_incident hd n ht.1 (ht.2.trans u))
  rw [exposed_mat hd] at p
  change partition (plane (readout d n) +
    total (innerCube d n) (perturbation d n t)) ≠ 0 at p
  rw [field_sum,partition_diagonal] at p
  exact p e

end Gibbs.Sheet
