import ThermalSeparability.Signals.Test

/-! Compare the two temporal orders by replacing the columns from
last to first. A comparison with a common unitary on the environment
uses only a square-root commutator. -/
noncomputable section
namespace ThermalSeparability.Columns
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]
  {ρ : State X} {F G : I → Op X} {U : Op X}

variable {L L' : I → Op X} {R R' : J → Op X}

variable {V : Op X} {ε : ℝ}

def Exchange (ρ : State X) (L : I → Op X) (R : J → Op X) (ε : ℝ) :=
  ∃ S : J → Op X, Iso S ∧ (∀ i j, Commute (L i) (S j)) ∧ size ρ (R-S) ≤ ε

omit [DecidableEq I] [DecidableEq J] in
theorem reorder (a : Stationary ρ L) (b : Iso L') (r : Iso R)
    (k : Exchange ρ L' R ε) :
    size ρ (rl L' R - lr L' R) ≤ 2*(size ρ (L-L') + ε) := by
  obtain ⟨S,hs,hc,he⟩ := k
  have u := replace_rl (R:=R) (L':=L') a hs
  have t := triangle ρ (rl L R) (rl L' S) (lr L' R)
  have s := triangle ρ (rl L' R) (rl L R) (lr L' R)
  rw [replace_first ρ r,flip_size ρ L' L] at s
  have h : size ρ (rl L' S - lr L' R) = size ρ (R-S) := by
    rw [←order_free hc,show lr L' S-lr L' R = lr L' (S-R) by
      funext p;rw [Pi.sub_apply,lr,lr,lr,Pi.sub_apply,Matrix.mul_sub],iso_change b,flip_size]
  rw [h] at t
  linarith only [he,u,t,s]

def post (U : Op X) (L : I → Op X) := fun i => U * L i
def pre (L : I → Op X) (U : Op X) := fun i => L i * U

omit [DecidableEq I] in
theorem Iso.post (h : Iso F) (k : U ∈ unitaryGroup _ ℂ) : Iso (Columns.post U F) := by
  apply Iso.of_sum
  unfold Columns.post
  simp only [conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [←Matrix.mul_assoc Uᴴ U,unitaryGroup_conjTranspose_mul k,one_mul]
  exact h.sum

omit [DecidableEq I] in
theorem Iso.pre (h : Iso F) (k : U ∈ unitaryGroup _ ℂ) : Iso (Columns.pre F U) := by
  apply Iso.of_sum
  simp only [Columns.pre,conjTranspose_mul,←Matrix.mul_assoc]
  simp_rw [Matrix.mul_assoc Uᴴ]
  rw [← Matrix.mul_sum,← Matrix.sum_mul,h.sum,one_mul,unitaryGroup_conjTranspose_mul k]

omit [DecidableEq I] in
theorem post_size (k : U ∈ unitaryGroup _ ℂ) (ρ : State X) (F : I → Op X) :
    size ρ (post U F) = size ρ F := by
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (matHsNorm_nonneg _)).mp
  change size ρ (post U F)^2 = size ρ F^2
  simp only [post,size_sum,Matrix.mul_assoc,matHsNorm_mul_unitary_left k]

omit [DecidableEq J] in
theorem under_stationary (k : Stationary ρ R) (U : Op X) :
    size ρ (post U R) = matHsNorm (U*ρ.eval sqrt) := by
  let M := fun _ : Unit => U
  have e := stationary_change k M
  have he : size ρ (lr M R) = size ρ (post U R) := by
    apply (sq_eq_sq₀ (matHsNorm_nonneg _) (matHsNorm_nonneg _)).mp
    change size ρ (lr M R)^2 = size ρ (post U R)^2
    rw [size_sum,size_sum,Fintype.sum_prod_type,Fintype.sum_unique];rfl
  rw [he] at e
  rw [e]
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (matHsNorm_nonneg _)).mp
  change size ρ M^2 = _
  rw [size_sum,Fintype.sum_unique]

omit [DecidableEq I] [Fintype I] in
theorem record_before (ρ : State X) (F : I → Op X) (k : U*ρ.mat*Uᴴ = ρ.mat) :
    record ρ (pre F U) = record ρ F := by
  ext i j : 1
  rw [record,gram,packet_cross,record,gram,packet_cross,pre,pre,conjTranspose_mul,
    ←Matrix.mul_assoc,Matrix.mul_assoc (F i) U ρ.mat, Matrix.mul_assoc (F i),k]

omit [DecidableEq I] [Fintype I] in
theorem record_after (ρ : State X) (F : I → Op X) (k : U ∈ unitaryGroup _ ℂ) :
    record ρ (post U F) = record ρ F := by
  ext i j : 1
  rw [record_entry,record_entry,post,post,conjTranspose_mul,←Matrix.mul_assoc,
    Matrix.mul_assoc (F j)ᴴ,unitaryGroup_conjTranspose_mul k,Matrix.mul_one]

theorem record_change (ρ : State X) (hf : Iso F) (hg : Iso G) :
    trNorm (record ρ F - record ρ G) ≤ 2*size ρ (F-G) := by
  have e := hf.near hg ρ
  rwa [dist₁,label_mat,label_mat] at e

theorem record_shift (ρ : State X) (hf : Iso F) (hu : U ∈ unitaryGroup _ ℂ) :
    trNorm (record ρ (pre F U) - record ρ F) ≤
      2*matHsNorm (U*ρ.eval sqrt-ρ.eval sqrt*U) := by
  let Z := pack (amp ρ F * U)
  have e : gram Z = record ρ F := by
    ext i j : 1
    unfold Z
    rw [amp,←col_mul,← col_mul,gram,pack_cross,record,packet,amp,← col_mul,gram,pack_cross,
      conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc U Uᴴ,unitaryGroup_mul_conjTranspose hu,one_mul]
  have b : matHsNorm Z = 1 := by
    unfold Z
    rw [pack_hs,matHsNorm_mul_unitary_right hu]
    exact hf.size_eq _
  have h : matHsNorm (packet ρ (pre F U) - Z) = matHsNorm (U*ρ.eval sqrt - ρ.eval sqrt*U) := by
    have g : packet ρ (pre F U) - Z = pack (col F * (U*ρ.eval sqrt - ρ.eval sqrt*U)) := by
      rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc]
      rfl
    rw [g,pack_hs,hf.apply]
  have a := gram_error (packet ρ (pre F U)) Z
  rwa [h,e,packet_hs,(hf.pre hu).size_eq,b,one_add_one_eq_two] at a

end ThermalSeparability.Columns
