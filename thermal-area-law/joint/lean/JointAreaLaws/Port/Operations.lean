import JointAreaLaws.Port.Cost

/-! Stability certificates for products, adjoints and traces of operator-valued transfers. The budget for the final contraction uses the same cuts throughout. -/
noncomputable section
namespace JointAreaLaws.Port
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Loop Boundary
variable {I J K X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Nonempty X]
    {p : Perm I} {s : I → J → ℂ} {r : I → K → ℂ} {T : I → Tile J X} {U : I → Tile K X}
    {a b C D M N : ℝ} {j : J} {k : K}

def combine (s : I → J → ℂ) (r : I → K → ℂ) (i : I) (z : J × K) := s i z.1*r i z.2

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [DecidableEq X] [Nonempty X] in
theorem gate_product (s : I → J → ℂ) (r : I → K → ℂ) (T : I → Tile J X) (U : I → Tile K X) :
    gate (combine s r) (fun i => product (T i) (U i)) =
      fun i => product (gate s T i) (gate r U i) := by
  funext i l m
  simp only [gate,combine,product,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm (s i _)]

omit [Fintype I] [Fintype J] [Fintype K] [Nonempty X] in
theorem mod_product (p : Perm I) (s : I → J → ℂ) (r : I → K → ℂ)
    (T : I → Tile J X) (U : I → Tile K X)
    (S : Finset I) (j : J) (k : K) (f g : I → J × K) :
    modify p (combine s r) S (j,k) f g (fun i => product (T i) (U i)) =
      fun i => product
        (modify p s S j (Prod.fst ∘ f) (Prod.fst ∘ g) T i)
        (modify p r S k (Prod.snd ∘ f) (Prod.snd ∘ g) U i) := by
  funext i x y
  by_cases hi : i ∈ S
  · by_cases hp : p i ∈ S <;>
      simp [modify,openTile,hi,hp,atLabel,product,Prod.ext_iff] <;>
      split_ifs <;> simp_all
  by_cases hp : p i ∈ S <;>
    simp [modify,openTile,atLabel,product,combine,hi,hp,smul_smul,mul_comm (s i _)]

omit [Nonempty X] in
theorem sx_adj (P : Op X) (a : ℝ) : sx a Pᴴ = sx a P := by
  simp [sx,opNorm_conjTranspose,schattenNorm_conjTranspose]

omit [Nonempty X] in
theorem Physical.product (h : Physical p s T j a C M) (g : Physical p r U k b D N)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) :
    Physical p (combine s r) (fun i => Loop.product (T i) (U i)) (j,k) (a+b) (C*D) (M*N) := by
  intro S f l
  rw [mod_product,evaluate_product,mul_pow,mul_mul_mul_comm]
  have ht := h S (Prod.fst ∘ f) (Prod.fst ∘ l)
  exact (sx_mul ha hb hab _ _).trans (mul_le_mul ht (g S _ _) (sx_nonneg _ _)
    ((sx_nonneg _ _).trans ht))

omit [Nonempty X] in
theorem Physical.adjoint (h : Physical p s T j a C M) :
    Physical p (star s) (fun i => adj (T i)) j a C M := by
  intro S f g
  have he : modify p (star s) S j f g (fun i => adj (T i)) =
      fun i => adj (modify p s S j f g T i) := by
    funext i x y
    simp only [modify,openTile,adj,Pi.star_apply];split_ifs <;> simp [conjTranspose_smul]
  rw [he,evaluate_adj,sx_adj]
  exact h _ _ _

theorem Physical.trace (h : Physical p s T j 1 C M) : Guard p s (fun i => Loop.transfer (T i)) C M := by
  intro S f g
  have he : Port.change p s S j f g (fun i => Loop.transfer (T i)) =
      fun i => Loop.transfer (modify p s S j f g T i) := by
    funext i;ext a b
    simp only [Port.change,broken,Loop.transfer,modify,openTile,of_apply,trace_smul,smul_eq_mul]
    split_ifs <;> simp
  rw [rewire p _ _ j,he,← evaluate_trace]
  exact (trace_le_sx _).trans (h _ _ _)


end JointAreaLaws.Port
