import Gibbs.Sheet.Table
import Gibbs.Small.Complete
import Gibbs.Small.ZeroFree
import Gibbs.Small.Neighborhood

/-! # The original uncoupled family and its exposed restrictions -/
noncomputable section
namespace Gibbs.Sheet
open Finset Peierls
variable {d n : ℕ}

def full (d n : ℕ) : Sample d :=
  ⟨outerCube d n,⟨0,n+1,rfl⟩,table d n,table_herm _ _⟩

def exposed (d n : ℕ) : Sample d :=
  (full d n).cut (innerCube d n) ⟨0,n,rfl⟩ (inside d n)

def family (d : ℕ) : Family d := Set.range (full d)

lemma full_mem (d n : ℕ) : full d n ∈ family d := ⟨n,rfl⟩

lemma exposed_mem (d n : ℕ) : exposed d n ∈ localize (family d) :=
  ⟨full d n,full_mem _ _,inside d n,rfl⟩

lemma flat (d : ℕ) : ∀ S ∈ family d, S.energy.mat = 0 := by
  rintro S ⟨n,rfl⟩
  rw [Sample.energy_mat]
  exact full_total d n

lemma exposed_mat (hd : 3 ≤ d) (n : ℕ) : (exposed d n).energy.mat = plane (readout d n) := by
  rw [Sample.energy_mat]
  exact cut_total hd n

theorem bounds (hd : 3 ≤ d) : Bounds (family d) 2 (budget d) := by
  refine ⟨budget_nonneg d,?_,?_⟩
  · rintro S ⟨n,rfl⟩
    exact table_range (outerCube d n) n
  · rintro S ⟨n,rfl⟩
    exact table_incident hd (outerCube d n) n

lemma regular (hd : 3 ≤ d) : Regular (family d) := ⟨_,_,bounds hd⟩

theorem complete (d : ℕ) : CompleteMLSI (family d) := complete_of_zero (flat d)
theorem mlsi (d : ℕ) : MLSI (family d) := (complete d).ordinary
theorem gap (d : ℕ) : Gap (family d) := (mlsi d).gap
theorem rapid (hd : 3 ≤ d) : Rapid (family d) := (mlsi d).rapid (regular hd)
theorem boundary (hd : 3 ≤ d) : Boundary (family d) := (mlsi d).boundary (regular hd)
theorem robust (hd : 3 ≤ d) : Robust (family d) := robust_of_zero (regular hd) (flat d)
theorem zero_free (d : ℕ) : ZeroFree (family d) := Weak.zeroFree_of_zero (flat d)

end Gibbs.Sheet
