import JointAreaLaws.Numeric.Atoms

/-! Linear test bounds for arbitrary intervals. Certified relative errors compose for any parenthesization of a product. -/
noncomputable section
namespace JointAreaLaws.Numeric
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Port
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {L R : List (Source J)} {M N : Op J} {x y C Z : ℝ}

def Test (L : List (Source J)) (C : ℝ) (f : Op J →ₗ[ℂ] ℂ) (Z : ℝ) :=
  ∀ (M : Op J) (k : ℕ), Atom L M k → ‖f M‖ ≤ C^k*Z

def Close (L : List (Source J)) (M : Op J) (C x : ℝ) :=
  ∀ (f : Op J →ₗ[ℂ] ℂ) (Z : ℝ),0 ≤ Z → Test L C f Z →
    ‖f (M-usual L)‖ ≤ (exp x-1)*Z

def tr : Op J →ₗ[ℂ] ℂ where
  toFun := Matrix.trace
  map_add' _ _ := trace_add _ _
  map_smul' _ _ := trace_smul _ _

theorem trace_test {m : ℕ} (hn : 0 < m) (A : Fin m → Source J) (hc : 1 ≤ C) (hz : 0 ≤ Z)
    (h : Guard (finRotate m) (fun i => (A i).row) (fun i => (A i).raw) C Z) :
    Test (List.ofFn A) C tr Z := by
  intro M k hd
  obtain ⟨D,hs,rfl,ht⟩ := hd
  have hl : D.length = m := by simpa [sites] using congrArg List.length hs
  subst m
  have hm : Cell.fromSite ∘ D.get = A := List.ofFn_injective
    (by rw [← List.map_ofFn,List.ofFn_get];exact hs)
  subst A
  have hb := h.bound hc hz (fun i => (D.get i).fromSite.unit)
    (L := fun i => (D.get i).L) (R := fun i => (D.get i).R)
    (k := fun i => (D.get i).k) (l := fun i => (D.get i).l)
    (fun i => (D.get i).before) (fun i => (D.get i).after)
  rw [Loop.trace_eq hn] at hb
  have hu : ∑ i, ((D.get i).k + (D.get i).l) = total D := by
    change (∑ i, (Cell.cost ∘ D.get) i) = _
    rw [← List.sum_ofFn,← List.map_ofFn,List.ofFn_get];rfl
  change ‖trace (List.ofFn (Cell.matrix ∘ D.get)).prod‖ ≤ _ at hb
  rw [← List.map_ofFn,List.ofFn_get,hu] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc ht) hz)

omit [Nonempty J] in
theorem Test.usual {f : Op J →ₗ[ℂ] ℂ} (h : Test L C f Z) :
    ‖f (Numeric.usual L)‖ ≤ Z := by simpa using h _ _ (normal L)

omit [Nonempty J] in
theorem Close.bound (h : Close L M C x) (f : Op J →ₗ[ℂ] ℂ) (hz : 0 ≤ Z)
    (ht : Test L C f Z) : ‖f M‖ ≤ exp x*Z := by
  have hu := (norm_add_le (f (M-usual L)) (f (usual L))).trans
    (add_le_add (h _ _ hz ht) ht.usual)
  rw [← map_add,sub_add_cancel] at hu;linarith

omit [Nonempty J] in
theorem Close.self (L : List (Source J)) (C : ℝ) : Close L (usual L) C 0 := by
  intro _ _ _ _;simp

omit [Nonempty J] in
theorem Close.mono (h : Close L M C x) (hxy : x ≤ y) : Close L M C y :=
  fun f _ hz ht => (h f _ hz ht).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub (exp_le_exp.mpr hxy) le_rfl) hz)

omit [Nonempty J] in
theorem Close.mul (h : Close L M C x) (g : Close R N C y) (hc : 0 ≤ C) :
    Close (L++R) (M*N) C (x+y) := by
  intro f Z hz ht
  have hn : Test L C (f.comp (LinearMap.mulRight ℂ N)) (exp y * Z) := by
    intro Q k hq
    have hh : Test R C (f.comp (LinearMap.mulLeft ℂ Q)) (C^k*Z) := by
      intro B l hb
      exact (ht _ _ (hq.mul hb)).trans_eq (by rw [pow_add];ring)
    exact (g.bound _ (by positivity) hh).trans_eq (by ring)
  have hm : Test R C (f.comp (LinearMap.mulLeft ℂ (usual L))) Z := by
    intro Q k hq
    exact (ht _ _ ((normal L).mul hq)).trans_eq (by simp)
  have he := add_le_add (h _ _ (by positivity) hn) (g _ _ hz hm)
  change ‖f ((M-usual L)*N)‖ + ‖f (usual L*(N-usual R))‖ ≤ _ at he
  have hv := (norm_add_le _ _).trans he
  rw [← map_add,Matrix.sub_mul,Matrix.mul_sub,sub_add_sub_cancel] at hv
  rw [show usual (L++R) = usual L * usual R by simp [usual],exp_add]
  exact hv.trans_eq (by ring)


end JointAreaLaws.Numeric
