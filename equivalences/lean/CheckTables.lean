import Gibbs

/-!
## Cell-by-cell statement checks

The 45 examples below use the exact propositions in the tables. They are
tests of the theorem interfaces, separate from the audit of proof bodies.
In Table 1 the planar column checks both scopes. The two other columns
separate global and local uniformity. A counterexample is existential.
The three unproved claims are listed only in comments.
-/

namespace Gibbs

-- 1.1.1  2D, both scopes
example {F : Family 2} (u : Regular F) :
    (Boundary F ↔ MLSI F) ∧ (Boundary (localize F) ↔ MLSI (localize F)) :=
  ⟨boundary_iff_mlsi u, boundary_iff_mlsi u.localize⟩

-- 1.1.2  higher dimensions, global
example {d : ℕ} (_hd : 3 ≤ d) {F : Family d} (u : Regular F) :
    Boundary F ↔ MLSI F :=
  boundary_iff_mlsi u

-- 1.1.3  higher dimensions, local
example {d : ℕ} (_hd : 3 ≤ d) {F : Family d} (u : Regular F) :
    Boundary (localize F) ↔ MLSI (localize F) :=
  boundary_iff_mlsi u.localize

-- 1.2.1  2D, both scopes
example {F : Family 2} (u : Regular F) :
    (MLSI F ↔ CompleteMLSI F) ∧ (MLSI (localize F) ↔ CompleteMLSI (localize F)) :=
  ⟨mlsi_iff_complete u, mlsi_iff_complete u.localize⟩

-- 1.2.2  higher dimensions, global
example {d : ℕ} (_hd : 3 ≤ d) {F : Family d} (u : Regular F) :
    MLSI F ↔ CompleteMLSI F :=
  mlsi_iff_complete u

-- 1.2.3  higher dimensions, local
example {d : ℕ} (_hd : 3 ≤ d) {F : Family d} (u : Regular F) :
    MLSI (localize F) ↔ CompleteMLSI (localize F) :=
  mlsi_iff_complete u.localize

-- 1.3.1  2D, both scopes
example {F : Family 2} (u : Regular F) :
    (MLSI F → Rapid F) ∧ (MLSI (localize F) → Rapid (localize F)) :=
  ⟨fun h => h.rapid u, fun h => h.rapid u.localize⟩

-- 1.3.2  higher dimensions, global
example {d : ℕ} (_hd : 3 ≤ d) {F : Family d} (u : Regular F) :
    MLSI F → Rapid F :=
  fun h => h.rapid u

-- 1.3.3  higher dimensions, local
example {d : ℕ} (_hd : 3 ≤ d) {F : Family d} (u : Regular F) :
    MLSI (localize F) → Rapid (localize F) :=
  fun h => h.rapid u.localize

-- 1.4.1  2D, both scopes
example {F : Family 2} (_u : Regular F) :
    (Rapid F → Gap F) ∧ (Rapid (localize F) → Gap (localize F)) :=
  ⟨Rapid.gap, Rapid.gap⟩

-- 1.4.2  higher dimensions, global
example {d : ℕ} (_hd : 3 ≤ d) {F : Family d} (_u : Regular F) :
    Rapid F → Gap F :=
  Rapid.gap

-- 1.4.3  higher dimensions, local
example {d : ℕ} (_hd : 3 ≤ d) {F : Family d} (_u : Regular F) :
    Rapid (localize F) → Gap (localize F) :=
  Rapid.gap

-- 1.5.1  2D, both scopes
example {F : Family 2} (u : Regular F) :
    (Rapid F → MLSI F) ∧ (Rapid (localize F) → MLSI (localize F)) :=
  ⟨fun h => h.planar_mlsi u, fun h => h.planar_mlsi u.localize⟩

-- 1.5.2  higher dimensions, global    Open  Rapid F → MLSI F

-- 1.5.3  higher dimensions, local
example {d : ℕ} (_hd : 3 ≤ d) {F : Family d} (u : Regular F) :
    Rapid (localize F) → MLSI (localize F) :=
  local_rapid_mlsi u

-- 1.6.1  2D, both scopes
example {F : Family 2} (u : Regular F) :
    (Gap F → MLSI F) ∧ (Gap (localize F) → MLSI (localize F)) :=
  ⟨fun h => h.planar_mlsi u, fun h => h.planar_mlsi u.localize⟩

-- 1.6.2  higher dimensions, global    Open  Gap F → MLSI F

-- 1.6.3  higher dimensions, local    Open  Gap (localize F) → MLSI (localize F)

-- 1.7.1  2D, both scopes
example {F : Family 2} (u : Regular F) :
    (MLSI F → Stable F) ∧ (MLSI (localize F) → Stable (localize F)) :=
  ⟨fun h => h.stable u, fun h => h.stable u.localize⟩

-- 1.7.2  higher dimensions, global
example {d : ℕ} (_hd : 3 ≤ d) {F : Family d} (u : Regular F) :
    MLSI F → Stable F :=
  fun h => h.stable u

-- 1.7.3  higher dimensions, local
example {d : ℕ} (_hd : 3 ≤ d) {F : Family d} (u : Regular F) :
    MLSI (localize F) → Stable (localize F) :=
  fun h => h.stable u.localize

-- 1.8.1  2D, both scopes
example {F : Family 2} (u : Regular F) :
    (Boundary F → Robust F) ∧ (Boundary (localize F) → Robust (localize F)) :=
  ⟨fun h => h.robust u, fun h => h.robust u.localize⟩

-- 1.8.2  higher dimensions, global
example {d : ℕ} (_hd : 3 ≤ d) {F : Family d} (u : Regular F) :
    Boundary F → Robust F :=
  fun h => h.robust u

-- 1.8.3  higher dimensions, local
example {d : ℕ} (_hd : 3 ≤ d) {F : Family d} (u : Regular F) :
    Boundary (localize F) → Robust (localize F) :=
  fun h => h.robust u.localize

-- 1.9.1  2D, both scopes
example {F : Family 2} (u : Regular F) :
    (Robust F → Boundary F) ∧ (Robust (localize F) → Boundary (localize F)) :=
  ⟨fun h => h.planar_boundary u, fun h => h.planar_boundary u.localize⟩

-- 1.9.2  higher dimensions, global
example {d : ℕ} (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ Robust F ∧ ¬Boundary F := by
  obtain ⟨F,u,g,_⟩ := (Verified.gauge hd).1
  exact ⟨F,u,g⟩

-- 1.9.3  higher dimensions, local
example {d : ℕ} (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ Robust (localize F) ∧ ¬Boundary (localize F) := by
  obtain ⟨F,u,_,l⟩ := (Verified.gauge hd).1
  exact ⟨F,u,l⟩

-- 1.10.1  2D, both scopes
example {F : Family 2} (u : Regular F) :
    (Boundary F → ZeroFree F) ∧ (Boundary (localize F) → ZeroFree (localize F)) :=
  ⟨fun h => h.zeroFree u, fun h => h.zeroFree u.localize⟩

-- 1.10.2  higher dimensions, global
example {d : ℕ} (_hd : 3 ≤ d) {F : Family d} (u : Regular F) :
    Boundary F → ZeroFree F :=
  fun h => h.zeroFree u

-- 1.10.3  higher dimensions, local
example {d : ℕ} (_hd : 3 ≤ d) {F : Family d} (u : Regular F) :
    Boundary (localize F) → ZeroFree (localize F) :=
  fun h => h.zeroFree u.localize

-- 1.11.1  2D, both scopes
example {F : Family 2} (u : Regular F) :
    (Robust F → ZeroFree F) ∧ (Robust (localize F) → ZeroFree (localize F)) :=
  ⟨fun h => h.planar_zeroFree u, fun h => h.planar_zeroFree u.localize⟩

-- 1.11.2  higher dimensions, global
example {d : ℕ} (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ Robust F ∧ ¬ZeroFree F := by
  obtain ⟨F,u,g,_⟩ := robust_not_zeroFree hd
  exact ⟨F,u,g⟩

-- 1.11.3  higher dimensions, local
example {d : ℕ} (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ Robust (localize F) ∧ ¬ZeroFree (localize F) := by
  obtain ⟨F,u,_,l⟩ := robust_not_zeroFree hd
  exact ⟨F,u,l⟩

-- 1.12.1  2D, both scopes
example : ∃ F : Family 2, Regular F ∧ (ZeroFree F ∧ ¬Robust F) ∧
    ZeroFree (localize F) ∧ ¬Robust (localize F) := by
  obtain ⟨F,u,_,a,b⟩ := Verified.planar_zero_robust
  exact ⟨F,u,a,b⟩

-- 1.12.2  higher dimensions, global
example {d : ℕ} (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ ZeroFree F ∧ ¬Robust F := by
  obtain ⟨F,u,_,g,_⟩ := (Verified.gauge hd).2
  exact ⟨F,u,g⟩

-- 1.12.3  higher dimensions, local
example {d : ℕ} (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ ZeroFree (localize F) ∧ ¬Robust (localize F) := by
  obtain ⟨F,u,_,_,l⟩ := (Verified.gauge hd).2
  exact ⟨F,u,l⟩

-- 2.1.1  2D inheritance
example {F : Family 2} (u : Regular F) : Gap F → Gap (localize F) :=
  (gap_planar_iff u).mp

-- 2.1.2  Higher-dimensional inheritance
example {d : ℕ} (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ Gap F ∧ ¬Gap (localize F) := by
  obtain ⟨F,u,p,_,_,_,_,_⟩ := Verified.failures hd
  exact ⟨F,u,p⟩

-- 2.2.1  2D inheritance
example {F : Family 2} (u : Regular F) : Rapid F → Rapid (localize F) :=
  (rapid_planar_iff u).mp

-- 2.2.2  Higher-dimensional inheritance
example {d : ℕ} (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ Rapid F ∧ ¬Rapid (localize F) := by
  obtain ⟨F,u,_,p,_,_,_,_⟩ := Verified.failures hd
  exact ⟨F,u,p⟩

-- 2.3.1  2D inheritance
example {F : Family 2} (u : Regular F) : MLSI F → MLSI (localize F) :=
  (mlsi_planar_iff u).mp

-- 2.3.2  Higher-dimensional inheritance
example {d : ℕ} (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ MLSI F ∧ ¬MLSI (localize F) := by
  obtain ⟨F,u,_,_,p,_,_,_⟩ := Verified.failures hd
  exact ⟨F,u,p⟩

-- 2.4.1  2D inheritance
example {F : Family 2} (u : Regular F) : Boundary F → Boundary (localize F) :=
  (boundary_planar_iff u).mp

-- 2.4.2  Higher-dimensional inheritance
example {d : ℕ} (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ Boundary F ∧ ¬Boundary (localize F) := by
  obtain ⟨F,u,_,_,_,p,_,_⟩ := Verified.failures hd
  exact ⟨F,u,p⟩

-- 2.5.1  2D inheritance
example {F : Family 2} (u : Regular F) : Robust F → Robust (localize F) :=
  (robust_planar_iff u).mp

-- 2.5.2  Higher-dimensional inheritance
example {d : ℕ} (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ Robust F ∧ ¬Robust (localize F) := by
  obtain ⟨F,u,_,_,_,_,p,_⟩ := Verified.failures hd
  exact ⟨F,u,p⟩

-- 2.6.1  2D inheritance
example : ∃ F : Family 2, Regular F ∧ ZeroFree F ∧ ¬ZeroFree (localize F) :=
  Verified.planar_zero_local

-- 2.6.2  Higher-dimensional inheritance
example {d : ℕ} (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ ZeroFree F ∧ ¬ZeroFree (localize F) := by
  obtain ⟨F,u,_,_,_,_,_,p⟩ := Verified.failures hd
  exact ⟨F,u,p⟩

end Gibbs

