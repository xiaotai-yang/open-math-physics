import Magnets

/-!
# The eight one-sided statements

Run `lake env lean CheckMixing.lean` from this directory. Each example
checks a bound on the actual infimum of the mixing times. The main
theorems give the two bounds on the same sample. The easy-axis examples
even allow both magnets to be tested on one draw of the bonds.
-/

noncomputable section
open Real Filter Gibbs
namespace Magnets

-- 1a. Every allowed planar unfrustrated sample, lower bound.
example (R : ℕ) (β J : ℝ) (h : 0 < β) (k : 0 < J) :
    ∃ c : ℝ, 0 < c ∧ ∀ S ∈ unfrustrated 2 R β J, 2 ≤ S.size →
      c * log S.size ≤ time S := by
  obtain ⟨c,_,q,_,b⟩ := planar_heisenberg R β J h k
  exact ⟨c,q,fun S a n => (b S a n).1⟩

-- 1b. Every allowed planar unfrustrated sample, upper bound.
example (R : ℕ) (β J : ℝ) (h : 0 < β) (k : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∀ S ∈ unfrustrated 2 R β J, 2 ≤ S.size →
      time S ≤ C * log S.size := by
  obtain ⟨_,C,_,q,b⟩ := planar_heisenberg R β J h k
  exact ⟨C,q,fun S a n => (b S a n).2⟩

section Axis
variable {d : ℕ} {p K g A : ℝ}

-- 2a. Independent dilution, lower bound for XXZ and transverse-field Ising.
example (u : 2 ≤ d) (z : 0 < p) (t : p < pc d)
    (k : AxisOrder.cold d ≤ K) (v : 0 < g) (w : g ≤ AxisOrder.ratio d * K)
    (a : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      chance p (keys (box d n) .iid) (fun F => ∃ r : Anisotropy,
        time (sample d n .iid r K g F) <
          exp (c * (log (volume d n)) ^ (((d-1:ℕ):ℝ)/d))) ≤ (volume d n)^(-A) := by
  obtain ⟨c,s,h⟩ := simultaneous (l:=.iid) u z t k v.le w
  obtain ⟨C,b,h'⟩ := h A a
  refine ⟨c,s,h'.mono fun n f => le_trans (chance_mono ⟨z.le,t.le.trans (pc_le_one _)⟩ ?_) f⟩
  rintro F _ ⟨r,e⟩ q
  exact e.not_ge (q r).1

-- 2b. Independent dilution, upper bound for XXZ and transverse-field Ising.
example (u : 2 ≤ d) (z : 0 < p) (t : p < pc d)
    (k : AxisOrder.cold d ≤ K) (v : 0 < g) (w : g ≤ AxisOrder.ratio d * K)
    (a : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      chance p (keys (box d n) .iid) (fun F => ∃ r : Anisotropy,
        exp (C * (log (volume d n)) ^ (((d-1:ℕ):ℝ)/d)) <
          time (sample d n .iid r K g F)) ≤ (volume d n)^(-A) := by
  obtain ⟨c,s,h⟩ := simultaneous (l:=.iid) u z t k v.le w
  obtain ⟨C,b,h'⟩ := h A a
  refine ⟨C,b,h'.mono fun n f => le_trans (chance_mono ⟨z.le,t.le.trans (pc_le_one _)⟩ ?_) f⟩
  rintro F _ ⟨r,e⟩ q
  exact e.not_ge (q r).2

-- 3a. Columnar dilution, lower bound for XXZ and transverse-field Ising.
example (u : 2 ≤ d) (z : 0 < p) (t : p < pc (d-1))
    (k : AxisOrder.cold d ≤ K) (v : 0 < g) (w : g ≤ AxisOrder.ratio d * K)
    (a : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      chance p (keys (box d n) .column) (fun F => ∃ r : Anisotropy,
        time (sample d n .column r K g F) <
          (volume d n)^c) ≤ (volume d n)^(-A) := by
  obtain ⟨c,s,h⟩ := simultaneous (l:=.column) u z t k v.le w
  obtain ⟨C,b,h'⟩ := h A a
  refine ⟨c,s,h'.mono fun n f => le_trans (chance_mono ⟨z.le,t.le.trans (pc_le_one _)⟩ ?_) f⟩
  rintro F _ ⟨r,e⟩ q
  exact e.not_ge (q r).1

-- 3b. Columnar dilution, upper bound for XXZ and transverse-field Ising.
example (u : 2 ≤ d) (z : 0 < p) (t : p < pc (d-1))
    (k : AxisOrder.cold d ≤ K) (v : 0 < g) (w : g ≤ AxisOrder.ratio d * K)
    (a : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      chance p (keys (box d n) .column) (fun F => ∃ r : Anisotropy,
        (volume d n)^C <
          time (sample d n .column r K g F)) ≤ (volume d n)^(-A) := by
  obtain ⟨c,s,h⟩ := simultaneous (l:=.column) u z t k v.le w
  obtain ⟨C,b,h'⟩ := h A a
  refine ⟨C,b,h'.mono fun n f => le_trans (chance_mono ⟨z.le,t.le.trans (pc_le_one _)⟩ ?_) f⟩
  rintro F _ ⟨r,e⟩ q
  exact e.not_ge (q r).2

end Axis

-- 4a. Uniform signed nearest-neighbor exchange, lower bound.
example : ∃ B : ℝ, 0 < B ∧ ∀ p : ℝ, 0 < p → p < 1/2 → ∀ β : ℝ, B ≤ β →
    ∀ A : ℝ, 0 < A → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      joint p (axial (box 2 n)) (fun F j =>
        time (squareSample n β F j) < exp (c * √(log (volume 2 n)))) ≤
        (volume 2 n)^(-A) := by
  obtain ⟨B,b,h⟩ := subcritical_heisenberg
  refine ⟨B,b,?_⟩
  intro p z t β k A a
  obtain ⟨c,C,s,u,q⟩ := h p z t β k A a
  refine ⟨c,s,q.mono fun n f => le_trans (joint_mono ⟨z.le,by linarith⟩ ?_) f⟩
  intro F _ j _ e g
  exact e.not_ge g.1

-- 4b. Uniform signed nearest-neighbor exchange, upper bound.
example : ∃ B : ℝ, 0 < B ∧ ∀ p : ℝ, 0 < p → p < 1/2 → ∀ β : ℝ, B ≤ β →
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      joint p (axial (box 2 n)) (fun F j =>
        exp (C * √(log (volume 2 n))) < time (squareSample n β F j)) ≤
        (volume 2 n)^(-A) := by
  obtain ⟨B,b,h⟩ := subcritical_heisenberg
  refine ⟨B,b,?_⟩
  intro p z t β k A a
  obtain ⟨c,C,s,u,q⟩ := h p z t β k A a
  refine ⟨C,u,q.mono fun n f => le_trans (joint_mono ⟨z.le,by linarith⟩ ?_) f⟩
  intro F _ j _ e g
  exact e.not_ge g.2

end Magnets
