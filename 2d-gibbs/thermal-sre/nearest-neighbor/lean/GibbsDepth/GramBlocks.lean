import GibbsDepth.GramBlocksAux

/-!
# Lemma 23 and Lemma 33 with blocks

`gramBlocks q hq : GramBlocksStatement q`; the statement is in `ColumnEncoders.lean`.

**Construction.** `P = letterProj Sin 0`, `Q = letterProj Sout 0`, `L = L₀ + EL`, `M = M₀ + EM`, so that
`L† L = P + ELp`, `M† M = P + EMp` and the Gram difference is `Δ = ELp - EMp`.
* `A = L (1 + ELp)^(-1/2)` is an isometry on the range of `P` (`isom_of`). With `Ki₁ = P (1 - Cf† A)⁻¹`, the
  operator `U₁ = 1 - (A - Cf) Ki₁ (A - Cf)†` is unitary and `U₁ A = Cf` (Lemma 33 with a projection,
  `extP_mul`). Since `Cf† L₀ = 0`, `Cf† A = Cf† EL (1 + ELp)^(-1/2)` is small.
* `D = M (1 + EMp)⁻¹`, `X = D Δ D†`, `Q½ = (1 + X)^(1/2)`. Then `M† (1 + X) M = L† L`, so
  `Bp = Q½ M (1 + ELp)^(-1/2)` is an isometry on the range of `P`, and
  `U₂ = 1 - (Cf - Bp) Ki₂ (Cf - Bp)†` maps `Cf` to `Bp`. The unitary `W₀ = U₂ U₁` satisfies `W₀ L = Q½ M`.
* `B = cmp Sout (1 + X)^(-1/2)`, `Bi = cmp Sout Q½`, `W = cmp Sout W₀`: the matrix elements between blank
  letters on `Sout`, extended by the identity there. Then `M = B W L`, Eq. (18) of Lemma 23.
All square roots and inverses are binomial series (`GramBlocksAux.lean`). The partial sums with `N` terms
are polynomials in blocks (`Data.Hyp.blocks`, levels of `Gd`), with errors `2^(-N)` from the truncation and
`O(δ)` from the approximations of `EL`, `EM` and `Δ`. The circuit of `W` is the amplification
(Proposition 4) of the compression of the partial sums of `W₀`; the compression costs the spins of `Sout`
as work.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
namespace GramBlocks

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- The data of `GramBlocksStatement`. -/
structure Data (V : Type*) [Fintype V] [DecidableEq V] (q : ℕ) where
  Sin : Finset V
  Sout : Finset V
  L₀ : Op V q
  M₀ : Op V q
  EL : Op V q
  EM : Op V q
  Cf : Op V q

namespace Data
variable (G : Data V q)

/-- The input projection: blank letters on `Sin`. -/
def P : Op V q := letterProj G.Sin 0
/-- The output projection: blank letters on `Sout`. -/
def Q : Op V q := letterProj G.Sout 0
/-- The first column map. -/
def L : Op V q := G.L₀ + G.EL
/-- The second column map. -/
def M : Op V q := G.M₀ + G.EM
/-- `L† L - P`. -/
def ELp : Op V q := G.L₀ᴴ * G.EL + G.ELᴴ * G.L₀ + G.ELᴴ * G.EL
/-- `M† M - P`. -/
def EMp : Op V q := G.M₀ᴴ * G.EM + G.EMᴴ * G.M₀ + G.EMᴴ * G.EM
/-- The Gram difference. -/
def Δ : Op V q := G.Lᴴ * G.L - G.Mᴴ * G.M
/-- `(L† L)^(-1/2)` on the range of `P`. -/
def GLm : Op V q := ser (bc (-1 / 2)) G.ELp
/-- `(L† L)^(1/2)` on the range of `P`. -/
def GLh : Op V q := ser (bc (1 / 2)) G.ELp
/-- The isometry `L (L† L)^(-1/2)`. -/
def A : Op V q := G.L * G.GLm
/-- `Cf† A`. -/
def Y₁ : Op V q := G.Cfᴴ * G.EL * G.GLm
/-- `(1 - Y₁)⁻¹`. -/
def N₁ : Op V q := ser (bc (-1)) (-G.Y₁)
/-- The inverse of `P - Cf† A` on the range of `P`. -/
def Ki₁ : Op V q := G.P * G.N₁
/-- `A - Cf`. -/
def D₁ : Op V q := G.A - G.Cf
/-- The first unitary of Lemma 33: `U₁ A = Cf`. -/
def U₁ : Op V q := extP G.A G.Cf G.Ki₁
/-- `(M† M)⁻¹` on the range of `P`. -/
def GMi : Op V q := ser (bc (-1)) G.EMp
/-- `M (M† M)⁻¹`, so that `M† D = P`. -/
def D : Op V q := G.M * G.GMi
/-- The corrected form on the output space is `1 + X`, with `M† (1 + X) M = L† L`. -/
def X : Op V q := G.D * G.Δ * G.Dᴴ
/-- `(1 + X)^(1/2)`. -/
def Qh : Op V q := ser (bc (1 / 2)) G.X
/-- `(1 + X)^(-1/2)`. -/
def Qmh : Op V q := ser (bc (-1 / 2)) G.X
/-- The isometry `(1 + X)^(1/2) M (L† L)^(-1/2)`. -/
def Bp : Op V q := G.Qh * G.M * G.GLm
/-- `Bp† Cf`. -/
def Y₂ : Op V q := G.Bpᴴ * G.Cf
/-- `(1 - Y₂)⁻¹`. -/
def N₂ : Op V q := ser (bc (-1)) (-G.Y₂)
/-- The inverse of `P - Bp† Cf` on the range of `P`. -/
def Ki₂ : Op V q := G.P * G.N₂
/-- `Cf - Bp`. -/
def D₂ : Op V q := G.Cf - G.Bp
/-- The second unitary of Lemma 33: `U₂ Cf = Bp`. -/
def U₂ : Op V q := extP G.Cf G.Bp G.Ki₂
/-- The unitary `W₀ = U₂ U₁` with `W₀ L = (1 + X)^(1/2) M`. -/
def W₀ : Op V q := G.U₂ * G.U₁
/-- The weak factor `B = (1 + X)^(-1/2)`, off the register. -/
def B : Op V q := cmp G.Sout G.Qmh
/-- The inverse of `B`. -/
def Bi : Op V q := cmp G.Sout G.Qh
/-- The unitary, off the register. -/
def W : Op V q := cmp G.Sout G.W₀

theorem PP : G.P * G.P = G.P := (letterProj_isProj _ _).sq
theorem P_adj : G.Pᴴ = G.P := (letterProj_isProj _ _).adj
theorem QQ : G.Q * G.Q = G.Q := (letterProj_isProj _ _).sq
theorem Q_adj : G.Qᴴ = G.Q := (letterProj_isProj _ _).adj

/-- The hypotheses of `GramBlocksStatement`, with small norms. -/
structure Hyp : Prop where
  hL₀ : G.L₀ = G.Q * G.L₀ * G.P
  hM₀ : G.M₀ = G.Q * G.M₀ * G.P
  hEL : G.EL = G.Q * G.EL * G.P
  hEM : G.EM = G.Q * G.EM * G.P
  hCf : G.Cf = G.Q * G.Cf * G.P
  LL : G.L₀ᴴ * G.L₀ = G.P
  MM : G.M₀ᴴ * G.M₀ = G.P
  CC : G.Cfᴴ * G.Cf = G.P
  CL : G.Cfᴴ * G.L₀ = 0
  CM : G.Cfᴴ * G.M₀ = 0
  smallL : ‖G.EL‖ ≤ 1 / 1000
  smallM : ‖G.EM‖ ≤ 1 / 1000
  smallΔ : ‖G.Δ‖ ≤ 1 / 1000

end Data

/-! ### Projections and norms -/

omit [NeZero q] in
theorem norm_proj_le {P : Op V q} (h1 : P * P = P) (h2 : Pᴴ = P) : ‖P‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [h2, h1] at h
  nlinarith [norm_nonneg P]

omit [NeZero q] in
theorem norm_le_one_of_gram {P Z : Op V q} (h1 : P * P = P) (h2 : Pᴴ = P) (hZ : Zᴴ * Z = P) : ‖Z‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self Z
  rw [hZ] at h
  have := norm_proj_le h1 h2
  nlinarith [norm_nonneg Z]

omit [NeZero q] in
theorem absorb {P Q Z : Op V q} (hP : P * P = P) (hQ : Q * Q = Q) (hZ : Z = Q * Z * P) :
    Z * P = Z ∧ Q * Z = Z := by
  constructor
  · rw [hZ, Matrix.mul_assoc, hP]
  · rw [hZ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ]

omit [NeZero q] in
theorem absorb_adj {P Q Z : Op V q} (hP : P * P = P) (hQ : Q * Q = Q) (hP' : Pᴴ = P) (hQ' : Qᴴ = Q)
    (hZ : Z = Q * Z * P) : P * Zᴴ = Zᴴ ∧ Zᴴ * Q = Zᴴ := by
  obtain ⟨h1, h2⟩ := absorb hP hQ hZ
  constructor
  · conv_lhs => rw [← hP', ← conjTranspose_mul, h1]
  · conv_lhs => rw [← hQ', ← conjTranspose_mul, h2]

omit [NeZero q] in
theorem norm_mul3_le (A B C : Op V q) : ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-! ### The binomial series of the exponents used here -/

theorem norm_half : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
theorem norm_mhalf : ‖(-1 / 2 : ℂ)‖ ≤ 1 := by norm_num
theorem norm_mone : ‖(-1 : ℂ)‖ ≤ 1 := by norm_num

theorem ser_mhalf_sq {X : Op V q} (hX : ‖X‖ < 1) :
    ser (bc (-1 / 2)) X * ser (bc (-1 / 2)) X * (1 + X) = 1 := by
  rw [ser_bc_mul norm_mhalf norm_mhalf hX, ← ser_bc_one, ser_bc_mul (by norm_num) (by norm_num) hX]
  norm_num
  exact ser_bc_zero X

theorem ser_half_sq {X : Op V q} (hX : ‖X‖ < 1) : ser (bc (1 / 2)) X * ser (bc (1 / 2)) X = 1 + X := by
  rw [ser_bc_mul norm_half norm_half hX, ← ser_bc_one]
  norm_num

theorem ser_mhalf_half {X : Op V q} (hX : ‖X‖ < 1) : ser (bc (-1 / 2)) X * ser (bc (1 / 2)) X = 1 := by
  rw [ser_bc_mul norm_mhalf norm_half hX]
  norm_num
  exact ser_bc_zero X

theorem ser_half_mhalf {X : Op V q} (hX : ‖X‖ < 1) : ser (bc (1 / 2)) X * ser (bc (-1 / 2)) X = 1 := by
  rw [ser_bc_mul norm_half norm_mhalf hX]
  norm_num
  exact ser_bc_zero X

theorem one_add_mul_inv {X : Op V q} (hX : ‖X‖ < 1) : (1 + X) * ser (bc (-1)) X = 1 := by
  rw [← ser_bc_one, ser_bc_mul (by norm_num) norm_mone hX]
  norm_num
  exact ser_bc_zero X

omit [NeZero q] in
theorem herm_ser {X : Op V q} (hX : Xᴴ = X) (a : ℝ) {a' : ℂ} (ha : a' = a) :
    (ser (bc a') X)ᴴ = ser (bc a') X := by
  subst ha; exact ser_bc_hermitian a hX

theorem bdd_mhalf : Bdd (bc (-1 / 2)) := bdd_bc norm_mhalf
theorem bdd_half : Bdd (bc (1 / 2)) := bdd_bc norm_half
theorem bdd_mone : Bdd (bc (-1)) := bdd_bc norm_mone

/-- **The isometric part.** If `Z† Z = P + E` with `E` small on the range of `P`, then `Z (1 + E)^(-1/2)`
is an isometry on the range of `P`. -/
theorem isom_of {P E Z : Op V q} (hPE : P * E = E) (hEP : E * P = E) (hE : ‖E‖ < 1)
    (hEh : Eᴴ = E) (hZ : Zᴴ * Z = P + E) : (Z * ser (bc (-1 / 2)) E)ᴴ * (Z * ser (bc (-1 / 2)) E) = P := by
  set S := ser (bc (-1 / 2)) E with hS
  have hSh : Sᴴ = S := herm_ser hEh (-1 / 2) (by push_cast; ring)
  have hc : Commute P S := commute_ser (show P * E = E * P by rw [hPE, hEP]) _
  have hc' : Commute (1 + E) S := commute_ser (Commute.add_left (Commute.one_left E) (Commute.refl E)) _
  have e1 : P + E = P * (1 + E) := by rw [Matrix.mul_add, Matrix.mul_one, hPE]
  calc (Z * S)ᴴ * (Z * S) = S * (Zᴴ * Z) * S := by
        rw [conjTranspose_mul, hSh]; simp only [Matrix.mul_assoc]
    _ = S * P * (1 + E) * S := by rw [hZ, e1]; simp only [Matrix.mul_assoc]
    _ = P * (S * ((1 + E) * S)) := by rw [← hc.eq]; simp only [Matrix.mul_assoc]
    _ = P * (S * S * (1 + E)) := by rw [hc'.eq]; simp only [Matrix.mul_assoc]
    _ = P := by rw [hS, ser_mhalf_sq hE, Matrix.mul_one]

/-! ### The exact identities -/

namespace Data
namespace Hyp
variable {G : Data V q} (h : G.Hyp)
include h

theorem L₀_P : G.L₀ * G.P = G.L₀ := (absorb G.PP G.QQ h.hL₀).1
theorem Q_L₀ : G.Q * G.L₀ = G.L₀ := (absorb G.PP G.QQ h.hL₀).2
theorem M₀_P : G.M₀ * G.P = G.M₀ := (absorb G.PP G.QQ h.hM₀).1
theorem Q_M₀ : G.Q * G.M₀ = G.M₀ := (absorb G.PP G.QQ h.hM₀).2
theorem EL_P : G.EL * G.P = G.EL := (absorb G.PP G.QQ h.hEL).1
theorem Q_EL : G.Q * G.EL = G.EL := (absorb G.PP G.QQ h.hEL).2
theorem EM_P : G.EM * G.P = G.EM := (absorb G.PP G.QQ h.hEM).1
theorem Q_EM : G.Q * G.EM = G.EM := (absorb G.PP G.QQ h.hEM).2
theorem Cf_P : G.Cf * G.P = G.Cf := (absorb G.PP G.QQ h.hCf).1
theorem Q_Cf : G.Q * G.Cf = G.Cf := (absorb G.PP G.QQ h.hCf).2

theorem L_P : G.L * G.P = G.L := by rw [Data.L, Matrix.add_mul, h.L₀_P, h.EL_P]
theorem Q_L : G.Q * G.L = G.L := by rw [Data.L, Matrix.mul_add, h.Q_L₀, h.Q_EL]
theorem M_P : G.M * G.P = G.M := by rw [Data.M, Matrix.add_mul, h.M₀_P, h.EM_P]
theorem Q_M : G.Q * G.M = G.M := by rw [Data.M, Matrix.mul_add, h.Q_M₀, h.Q_EM]
theorem P_Lh : G.P * G.Lᴴ = G.Lᴴ := by
  conv_lhs => rw [← G.P_adj, ← conjTranspose_mul, h.L_P]
theorem P_Mh : G.P * G.Mᴴ = G.Mᴴ := by
  conv_lhs => rw [← G.P_adj, ← conjTranspose_mul, h.M_P]
theorem P_Cfh : G.P * G.Cfᴴ = G.Cfᴴ := by
  conv_lhs => rw [← G.P_adj, ← conjTranspose_mul, h.Cf_P]

theorem gramL : G.Lᴴ * G.L = G.P + G.ELp := by
  rw [Data.L, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h.LL, Data.ELp]; abel

theorem gramM : G.Mᴴ * G.M = G.P + G.EMp := by
  rw [Data.M, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h.MM, Data.EMp]; abel

theorem ELp_eq : G.ELp = G.Lᴴ * G.L - G.P := by rw [h.gramL]; abel
theorem EMp_eq : G.EMp = G.Mᴴ * G.M - G.P := by rw [h.gramM]; abel

theorem ELp_herm : G.ELpᴴ = G.ELp := by
  rw [h.ELp_eq, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, G.P_adj]
theorem EMp_herm : G.EMpᴴ = G.EMp := by
  rw [h.EMp_eq, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, G.P_adj]

theorem P_ELp : G.P * G.ELp = G.ELp := by
  rw [h.ELp_eq, Matrix.mul_sub, ← Matrix.mul_assoc, h.P_Lh, G.PP]
theorem ELp_P : G.ELp * G.P = G.ELp := by
  rw [h.ELp_eq, Matrix.sub_mul, Matrix.mul_assoc, h.L_P, G.PP]
theorem P_EMp : G.P * G.EMp = G.EMp := by
  rw [h.EMp_eq, Matrix.mul_sub, ← Matrix.mul_assoc, h.P_Mh, G.PP]
theorem EMp_P : G.EMp * G.P = G.EMp := by
  rw [h.EMp_eq, Matrix.sub_mul, Matrix.mul_assoc, h.M_P, G.PP]

theorem Δ_eq : G.Δ = G.ELp - G.EMp := by rw [Data.Δ, h.gramL, h.gramM]; abel
theorem Δ_herm : G.Δᴴ = G.Δ := by rw [h.Δ_eq, conjTranspose_sub, h.ELp_herm, h.EMp_herm]
theorem P_Δ : G.P * G.Δ = G.Δ := by rw [h.Δ_eq, Matrix.mul_sub, h.P_ELp, h.P_EMp]
theorem Δ_P : G.Δ * G.P = G.Δ := by rw [h.Δ_eq, Matrix.sub_mul, h.ELp_P, h.EMp_P]

/-! #### Norms -/

omit h in
theorem nP : ‖G.P‖ ≤ 1 := norm_proj_le G.PP G.P_adj
omit h in
theorem nQ : ‖G.Q‖ ≤ 1 := norm_proj_le G.QQ G.Q_adj
theorem nL₀ : ‖G.L₀‖ ≤ 1 := norm_le_one_of_gram G.PP G.P_adj h.LL
theorem nM₀ : ‖G.M₀‖ ≤ 1 := norm_le_one_of_gram G.PP G.P_adj h.MM
theorem nCf : ‖G.Cf‖ ≤ 1 := norm_le_one_of_gram G.PP G.P_adj h.CC
theorem nL : ‖G.L‖ ≤ 2 := (norm_add_le _ _).trans (by linarith [h.nL₀, h.smallL])
theorem nM : ‖G.M‖ ≤ 2 := (norm_add_le _ _).trans (by linarith [h.nM₀, h.smallM])

theorem nELp : ‖G.ELp‖ ≤ 3 * ‖G.EL‖ := by
  have h1 := h.nL₀
  have h2 := h.smallL
  have h3 : ‖G.L₀ᴴ‖ = ‖G.L₀‖ := Matrix.l2_opNorm_conjTranspose _
  have h4 : ‖G.ELᴴ‖ = ‖G.EL‖ := Matrix.l2_opNorm_conjTranspose _
  have e1 := norm_mul_le G.L₀ᴴ G.EL
  have e2 := norm_mul_le G.ELᴴ G.L₀
  have e3 := norm_mul_le G.ELᴴ G.EL
  rw [h3] at e1
  rw [h4] at e2 e3
  have e4 := norm_add_le (G.L₀ᴴ * G.EL + G.ELᴴ * G.L₀) (G.ELᴴ * G.EL)
  have e5 := norm_add_le (G.L₀ᴴ * G.EL) (G.ELᴴ * G.L₀)
  rw [Data.ELp]
  have hE := norm_nonneg G.EL
  nlinarith

theorem nEMp : ‖G.EMp‖ ≤ 3 * ‖G.EM‖ := by
  have h1 := h.nM₀
  have h2 := h.smallM
  have h3 : ‖G.M₀ᴴ‖ = ‖G.M₀‖ := Matrix.l2_opNorm_conjTranspose _
  have h4 : ‖G.EMᴴ‖ = ‖G.EM‖ := Matrix.l2_opNorm_conjTranspose _
  have e1 := norm_mul_le G.M₀ᴴ G.EM
  have e2 := norm_mul_le G.EMᴴ G.M₀
  have e3 := norm_mul_le G.EMᴴ G.EM
  rw [h3] at e1
  rw [h4] at e2 e3
  have e4 := norm_add_le (G.M₀ᴴ * G.EM + G.EMᴴ * G.M₀) (G.EMᴴ * G.EM)
  have e5 := norm_add_le (G.M₀ᴴ * G.EM) (G.EMᴴ * G.M₀)
  rw [Data.EMp]
  have hE := norm_nonneg G.EM
  nlinarith

theorem nELp' : ‖G.ELp‖ ≤ 1 / 2 := by linarith [h.nELp, h.smallL]
theorem nEMp' : ‖G.EMp‖ ≤ 1 / 2 := by linarith [h.nEMp, h.smallM]

theorem nGLm : ‖G.GLm‖ ≤ 2 := norm_ser_le bdd_mhalf h.nELp'
theorem nGLh : ‖G.GLh‖ ≤ 2 := norm_ser_le bdd_half h.nELp'
theorem nGMi : ‖G.GMi‖ ≤ 2 := norm_ser_le bdd_mone h.nEMp'

theorem nA : ‖G.A‖ ≤ 4 :=
  (norm_mul_le _ _).trans (by nlinarith [h.nL, h.nGLm, norm_nonneg G.L, norm_nonneg G.GLm])

theorem nY₁ : ‖G.Y₁‖ ≤ 2 * ‖G.EL‖ := by
  have h1 : ‖G.Cfᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact h.nCf
  refine (norm_mul3_le _ _ _).trans ?_
  have h2 := norm_nonneg G.EL
  have h5 : ‖G.Cfᴴ‖ * ‖G.EL‖ ≤ ‖G.EL‖ := mul_le_of_le_one_left h2 h1
  calc ‖G.Cfᴴ‖ * ‖G.EL‖ * ‖G.GLm‖ ≤ ‖G.EL‖ * 2 := mul_le_mul h5 h.nGLm (norm_nonneg _) h2
    _ = 2 * ‖G.EL‖ := by ring

theorem nY₁' : ‖G.Y₁‖ ≤ 1 / 2 := by linarith [h.nY₁, h.smallL]

theorem nN₁ : ‖G.N₁‖ ≤ 2 := norm_ser_le bdd_mone (by rw [norm_neg]; exact h.nY₁')
theorem nKi₁ : ‖G.Ki₁‖ ≤ 2 :=
  (norm_mul_le _ _).trans (by nlinarith [(nP (G := G)), h.nN₁, norm_nonneg G.P, norm_nonneg G.N₁])
theorem nD₁ : ‖G.D₁‖ ≤ 5 := (norm_sub_le _ _).trans (by linarith [h.nA, h.nCf])
theorem nD : ‖G.D‖ ≤ 4 :=
  (norm_mul_le _ _).trans (by nlinarith [h.nM, h.nGMi, norm_nonneg G.M, norm_nonneg G.GMi])

theorem nX : ‖G.X‖ ≤ 16 * ‖G.Δ‖ := by
  have h1 : ‖G.Dᴴ‖ ≤ 4 := by rw [Matrix.l2_opNorm_conjTranspose]; exact h.nD
  refine (norm_mul3_le _ _ _).trans ?_
  have := h.nD
  have h2 := norm_nonneg G.Δ
  have h3 := norm_nonneg G.D
  have h4 := norm_nonneg G.Dᴴ
  have h5 : ‖G.D‖ * ‖G.Δ‖ ≤ 4 * ‖G.Δ‖ := mul_le_mul_of_nonneg_right this h2
  nlinarith

theorem nX' : ‖G.X‖ ≤ 1 / 2 := by linarith [h.nX, h.smallΔ]

theorem nQh : ‖G.Qh‖ ≤ 2 := norm_ser_le bdd_half h.nX'

theorem ELp_lt : ‖G.ELp‖ < 1 := by linarith [h.nELp']
theorem EMp_lt : ‖G.EMp‖ < 1 := by linarith [h.nEMp']
theorem X_lt : ‖G.X‖ < 1 := by linarith [h.nX']

/-! #### The first step: from `A` to the flag -/

theorem A_gram : G.Aᴴ * G.A = G.P :=
  isom_of h.P_ELp h.ELp_P h.ELp_lt h.ELp_herm h.gramL

theorem GLm_herm : G.GLmᴴ = G.GLm := herm_ser h.ELp_herm (-1 / 2) (by push_cast; ring)

theorem P_GLm : Commute G.P G.GLm := commute_ser (show G.P * G.ELp = G.ELp * G.P by rw [h.P_ELp, h.ELp_P]) _

theorem A_P : G.A * G.P = G.A := by
  rw [Data.A, Matrix.mul_assoc, ← h.P_GLm.eq, ← Matrix.mul_assoc, h.L_P]

theorem Q_A : G.Q * G.A = G.A := by rw [Data.A, ← Matrix.mul_assoc, h.Q_L]

theorem Cf_A : G.Cfᴴ * G.A = G.Y₁ := by
  rw [Data.A, Data.L, Data.Y₁, ← Matrix.mul_assoc, Matrix.mul_add, h.CL, zero_add]

theorem P_Y₁ : G.P * G.Y₁ = G.Y₁ := by rw [Data.Y₁, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.P_Cfh]

theorem Y₁_P : G.Y₁ * G.P = G.Y₁ := by
  rw [Data.Y₁, Matrix.mul_assoc, ← h.P_GLm.eq, ← Matrix.mul_assoc, Matrix.mul_assoc _ G.EL, h.EL_P]

theorem Ki₁_inv : G.Ki₁ * (G.P - G.Cfᴴ * G.A) = G.P ∧ G.Ki₁ * G.P = G.Ki₁ := by
  rw [h.Cf_A]
  exact inv_proj G.PP h.P_Y₁ h.Y₁_P (by linarith [h.nY₁'])

theorem U₁_A : G.U₁ * G.A = G.Cf := extP_mul h.A_gram h.A_P h.Cf_P h.Ki₁_inv.1

theorem U₁_unitary : G.U₁ ∈ unitary (Op V q) :=
  extP_mem_unitary G.P_adj h.A_gram h.CC h.Ki₁_inv.1 h.Ki₁_inv.2

/-! #### The corrected form on the output space -/

theorem MD : G.Mᴴ * G.D = G.P := by
  have hc : Commute G.EMp G.GMi := commute_ser (Commute.refl _) _
  rw [Data.D, ← Matrix.mul_assoc, h.gramM, show G.P + G.EMp = G.P * (1 + G.EMp) by
    rw [Matrix.mul_add, Matrix.mul_one, h.P_EMp], Matrix.mul_assoc, Data.GMi, one_add_mul_inv h.EMp_lt,
    Matrix.mul_one]

theorem DM : G.Dᴴ * G.M = G.P := by
  rw [← G.P_adj, ← h.MD, conjTranspose_mul, conjTranspose_conjTranspose]

theorem Q_D : G.Q * G.D = G.D := by rw [Data.D, ← Matrix.mul_assoc, h.Q_M]

theorem Dh_Q : G.Dᴴ * G.Q = G.Dᴴ := by
  conv_lhs => rw [← G.Q_adj, ← conjTranspose_mul, h.Q_D]

theorem X_herm : G.Xᴴ = G.X := by
  rw [Data.X, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h.Δ_herm, Matrix.mul_assoc]

theorem Q_X : G.Q * G.X = G.X := by rw [Data.X, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.Q_D]

theorem X_Q : G.X * G.Q = G.X := by rw [Data.X, Matrix.mul_assoc, h.Dh_Q]

theorem Q_comm_X : Commute G.Q G.X := by
  change G.Q * G.X = G.X * G.Q
  rw [h.Q_X, h.X_Q]

theorem M_one_X_M : G.Mᴴ * (1 + G.X) * G.M = G.Lᴴ * G.L := by
  have e1 : G.Mᴴ * G.X * G.M = G.Δ := by
    rw [Data.X]
    calc G.Mᴴ * (G.D * G.Δ * G.Dᴴ) * G.M = (G.Mᴴ * G.D) * G.Δ * (G.Dᴴ * G.M) := by
          simp only [Matrix.mul_assoc]
      _ = G.Δ := by rw [h.MD, h.DM, h.P_Δ, h.Δ_P]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, e1, Data.Δ]
  abel

theorem Qh_herm : G.Qhᴴ = G.Qh := herm_ser h.X_herm (1 / 2) (by push_cast; ring)

theorem Qh_sq : G.Qh * G.Qh = 1 + G.X := ser_half_sq h.X_lt

theorem Q_comm_Qh : Commute G.Q G.Qh := commute_ser h.Q_comm_X _

theorem Q_comm_Qmh : Commute G.Q G.Qmh := commute_ser h.Q_comm_X _

/-! #### The second step: from the flag to `Bp` -/

theorem Bp_gram : G.Bpᴴ * G.Bp = G.P := by
  have hZ : (G.Qh * G.M)ᴴ * (G.Qh * G.M) = G.P + G.ELp := by
    rw [conjTranspose_mul, h.Qh_herm, ← h.gramL, ← h.M_one_X_M, ← h.Qh_sq]
    simp only [Matrix.mul_assoc]
  exact isom_of h.P_ELp h.ELp_P h.ELp_lt h.ELp_herm hZ

theorem Bp_P : G.Bp * G.P = G.Bp := by
  rw [Data.Bp, Matrix.mul_assoc, ← h.P_GLm.eq, ← Matrix.mul_assoc, Matrix.mul_assoc G.Qh, h.M_P]

theorem Q_Bp : G.Q * G.Bp = G.Bp := by
  rw [Data.Bp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.Q_comm_Qh.eq, Matrix.mul_assoc G.Qh, h.Q_M]

theorem Y₂_eq : G.Y₂ = G.GLm * (G.EMᴴ * G.Cf + G.Mᴴ * (G.Qh - 1) * G.Cf) := by
  have e1 : G.Mᴴ * G.Cf = G.EMᴴ * G.Cf := by
    rw [Data.M, conjTranspose_add, Matrix.add_mul, ← conjTranspose_conjTranspose G.Cf, ← conjTranspose_mul,
      conjTranspose_conjTranspose, h.CM, conjTranspose_zero, zero_add]
  rw [Data.Y₂, Data.Bp, conjTranspose_mul, conjTranspose_mul, h.GLm_herm, h.Qh_herm, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_one, ← e1]
  simp only [Matrix.mul_assoc]
  congr 1
  abel

theorem P_Y₂ : G.P * G.Y₂ = G.Y₂ := by
  rw [Data.Y₂, ← Matrix.mul_assoc]
  congr 1
  conv_lhs => rw [← G.P_adj, ← conjTranspose_mul, h.Bp_P]

theorem Y₂_P : G.Y₂ * G.P = G.Y₂ := by rw [Data.Y₂, Matrix.mul_assoc, h.Cf_P]

/-! #### Norms of the second step -/

theorem Qh_sub_one : G.Qh - 1 = ser (drop0 (bc (1 / 2))) G.X := by
  rw [ser_drop0 bdd_half h.X_lt, bc_zero, one_smul]; rfl

theorem Qmh_sub_one : G.Qmh - 1 = ser (drop0 (bc (-1 / 2))) G.X := by
  rw [ser_drop0 bdd_mhalf h.X_lt, bc_zero, one_smul]; rfl

theorem nQh1 : ‖G.Qh - 1‖ ≤ 32 * ‖G.Δ‖ := by
  rw [h.Qh_sub_one]
  exact (norm_ser_le' (bdd_drop0 bdd_half) (by simp [drop0]) h.nX').trans (by linarith [h.nX])

theorem nQmh1 : ‖G.Qmh - 1‖ ≤ 32 * ‖G.Δ‖ := by
  rw [h.Qmh_sub_one]
  exact (norm_ser_le' (bdd_drop0 bdd_mhalf) (by simp [drop0]) h.nX').trans (by linarith [h.nX])

theorem nBp : ‖G.Bp‖ ≤ 8 := by
  refine (norm_mul3_le _ _ _).trans ?_
  have h1 := h.nQh
  have h2 := h.nM
  have h3 := h.nGLm
  have h4 : ‖G.Qh‖ * ‖G.M‖ ≤ 2 * 2 := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
  calc ‖G.Qh‖ * ‖G.M‖ * ‖G.GLm‖ ≤ (2 * 2) * 2 := mul_le_mul h4 h3 (norm_nonneg _) (by norm_num)
    _ = 8 := by norm_num

theorem nInner : ‖G.EMᴴ * G.Cf + G.Mᴴ * (G.Qh - 1) * G.Cf‖ ≤ ‖G.EM‖ + 64 * ‖G.Δ‖ := by
  have h1 : ‖G.EMᴴ * G.Cf‖ ≤ ‖G.EM‖ := by
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_of_le_one_right (norm_nonneg _) h.nCf
  have h2 : ‖G.Mᴴ * (G.Qh - 1) * G.Cf‖ ≤ 64 * ‖G.Δ‖ := by
    refine (norm_mul3_le _ _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    have e1 : ‖G.M‖ * ‖G.Qh - 1‖ ≤ 2 * (32 * ‖G.Δ‖) :=
      mul_le_mul h.nM h.nQh1 (norm_nonneg _) (by norm_num)
    calc ‖G.M‖ * ‖G.Qh - 1‖ * ‖G.Cf‖ ≤ 2 * (32 * ‖G.Δ‖) * 1 :=
          mul_le_mul e1 h.nCf (norm_nonneg _) (by positivity)
      _ = 64 * ‖G.Δ‖ := by ring
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem nY₂ : ‖G.Y₂‖ ≤ 1 / 2 := by
  rw [h.Y₂_eq]
  refine (norm_mul_le _ _).trans ?_
  have h1 := h.nInner
  have h2 := h.smallM
  have h3 := h.smallΔ
  have h4 : ‖G.EMᴴ * G.Cf + G.Mᴴ * (G.Qh - 1) * G.Cf‖ ≤ 1 / 4 := by linarith
  calc ‖G.GLm‖ * ‖G.EMᴴ * G.Cf + G.Mᴴ * (G.Qh - 1) * G.Cf‖ ≤ 2 * (1 / 4) :=
        mul_le_mul h.nGLm h4 (norm_nonneg _) (by norm_num)
    _ = 1 / 2 := by norm_num

theorem nN₂ : ‖G.N₂‖ ≤ 2 := norm_ser_le bdd_mone (by rw [norm_neg]; exact h.nY₂)
theorem nKi₂ : ‖G.Ki₂‖ ≤ 2 :=
  (norm_mul_le _ _).trans (by nlinarith [nP (G := G), h.nN₂, norm_nonneg G.P, norm_nonneg G.N₂])
theorem nD₂ : ‖G.D₂‖ ≤ 9 := (norm_sub_le _ _).trans (by linarith [h.nBp, h.nCf])

theorem Ki₂_inv : G.Ki₂ * (G.P - G.Bpᴴ * G.Cf) = G.P ∧ G.Ki₂ * G.P = G.Ki₂ :=
  inv_proj G.PP h.P_Y₂ h.Y₂_P (by linarith [h.nY₂])

theorem U₂_Cf : G.U₂ * G.Cf = G.Bp := extP_mul h.CC h.Cf_P h.Bp_P h.Ki₂_inv.1

theorem U₂_unitary : G.U₂ ∈ unitary (Op V q) :=
  extP_mem_unitary G.P_adj h.CC h.Bp_gram h.Ki₂_inv.1 h.Ki₂_inv.2

theorem W₀_unitary : G.W₀ ∈ unitary (Op V q) := Submonoid.mul_mem _ h.U₂_unitary h.U₁_unitary

theorem W₀_L : G.W₀ * G.L = G.Qh * G.M := by
  have e1 : G.GLm * G.GLh = 1 := ser_mhalf_half h.ELp_lt
  have e2 : G.L = G.A * G.GLh := by rw [Data.A, Matrix.mul_assoc, e1, Matrix.mul_one]
  rw [Data.W₀, e2, Matrix.mul_assoc, ← Matrix.mul_assoc G.U₁, h.U₁_A, ← Matrix.mul_assoc, h.U₂_Cf, Data.Bp,
    Matrix.mul_assoc, e1, Matrix.mul_one]

end Hyp
end Data

omit [NeZero q] in
/-- The unitaries of Lemma 33 act on the output space. -/
theorem commute_extP {Q A C K : Op V q} (hQ : Qᴴ = Q) (hA : Q * A = A) (hC : Q * C = C) :
    Commute Q (extP A C K) := by
  have h1 : Q * (A - C) = A - C := by rw [Matrix.mul_sub, hA, hC]
  have h2 : (A - C)ᴴ * Q = (A - C)ᴴ := by
    conv_lhs => rw [← hQ, ← conjTranspose_mul, h1]
  change Q * extP A C K = extP A C K * Q
  rw [extP, Matrix.mul_sub, Matrix.sub_mul (1 : Op V q) ((A - C) * K * (A - C)ᴴ) Q, Matrix.mul_one,
    Matrix.one_mul]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc _ _ Q, h2]

namespace Data
variable (G : Data V q)

theorem cmp_Q (Y : Op V q) : cmp G.Sout Y * G.Q = G.Q * Y * G.Q := cmp_mul_proj _ _

end Data

namespace Data
namespace Hyp
variable {G : Data V q} (h : G.Hyp)
include h

theorem Q_comm_W₀ : Commute G.Q G.W₀ :=
  (commute_extP G.Q_adj h.Q_Cf h.Q_Bp).mul_right (commute_extP G.Q_adj h.Q_A h.Q_Cf)

/-! #### The operators off the register -/

theorem B_Bi : G.B * G.Bi = 1 := by
  rw [Data.B, Data.Bi, cmp_mul, ← Data.Q, ← h.Q_comm_Qmh.eq, Matrix.mul_assoc, Data.Qmh, Data.Qh,
    ser_mhalf_half h.X_lt, Matrix.mul_one, Data.Q, cmp_proj]

theorem W_unitary : G.W ∈ unitary (Op V q) := by
  have hW := Unitary.mem_iff.mp h.W₀_unitary
  rw [star_eq_conjTranspose] at hW
  have h1 : G.W * G.Wᴴ = 1 := by
    rw [Data.W, cmp_conjTranspose, cmp_mul, ← Data.Q, ← h.Q_comm_W₀.eq, Matrix.mul_assoc, hW.2,
      Matrix.mul_one,
      Data.Q, cmp_proj]
  rw [Unitary.mem_iff, star_eq_conjTranspose]
  exact ⟨mul_eq_one_comm.mp h1, h1⟩

theorem M_eq : G.M = G.B * G.W * G.L := by
  have e1 : G.W * G.L = G.Q * (G.Qh * G.M) := by
    rw [← h.Q_L, ← Matrix.mul_assoc, Data.W, G.cmp_Q, Matrix.mul_assoc (G.Q * G.W₀) G.Q G.L, h.Q_L,
      Matrix.mul_assoc, h.W₀_L]
  rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Data.B, G.cmp_Q]
  have e2 : G.Qmh * G.Qh = 1 := ser_mhalf_half h.X_lt
  calc G.M = G.Q * G.M := h.Q_M.symm
    _ = G.Q * (G.Qmh * G.Qh) * (G.Q * G.M) := by rw [e2, Matrix.mul_one, ← Matrix.mul_assoc, G.QQ]
    _ = G.Q * G.Qmh * G.Q * (G.Qh * G.M) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc G.Qh G.Q G.M, ← h.Q_comm_Qh.eq, Matrix.mul_assoc]

theorem norm_B : ‖G.B - 1‖ + ‖G.Bi - 1‖ ≤ 64 * ‖G.Δ‖ := by
  have h1 : ‖G.B - 1‖ ≤ 32 * ‖G.Δ‖ := by
    rw [Data.B, ← cmp_one G.Sout, ← cmp_sub]
    exact (norm_cmp_le _ _).trans h.nQmh1
  have h2 : ‖G.Bi - 1‖ ≤ 32 * ‖G.Δ‖ := by
    rw [Data.Bi, ← cmp_one G.Sout, ← cmp_sub]
    exact (norm_cmp_le _ _).trans h.nQh1
  linarith

end Hyp
end Data



/-! ### The blocks -/

namespace Data
namespace Hyp
variable {G : Data V q} (h : G.Hyp)
include h

/-- **The approximate blocks** of `Q^(-1/2) - 1` and of the unitary `W₀`, at the levels `8` and `18`. -/
theorem blocks {d w s l N : ℕ} (hc : Ctx V q w s l) (hN : N + 2 ≤ 2 ^ l)
    {ε ζ δ β : ℝ} {EL' EM' Δ' : Op V q}
    (hL₀ : HasBlock d w 1 G.L₀) (hM₀ : HasBlock d w 1 G.M₀) (hCf : HasBlock d w 1 G.Cf)
    (hEL : HasBlock d w ε EL') (eL : ‖EL' - G.EL‖ ≤ δ) (hEM : HasBlock d w ε EM') (eM : ‖EM' - G.EM‖ ≤ δ)
    (hε : ε ≤ 1 / 1000) (hΔ : HasBlock d w ζ Δ') (eΔ : ‖Δ' - G.Δ‖ ≤ δ) (hζ : ζ ≤ 1 / 1000)
    (hδ : 0 ≤ δ) (hδζ : δ ≤ ζ) (hβ : 32 * ζ ≤ β) :
    AB d w s l 8 β (84 * δ + 22 * (1 / 2) ^ N) (G.Qmh - 1) ∧
      AB d w s l 18 8313 (300000 * (δ + (1 / 2) ^ N)) G.W₀ := by
  set η := (1 / 2 : ℝ) ^ N with hη
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hε0 : 0 < ε := hEL.pos
  have hζ0 : 0 < ζ := hΔ.pos
  -- exact norms
  have nΔ : ‖G.Δ‖ ≤ 2 * ζ := by
    have := hΔ.norm_le
    calc ‖G.Δ‖ = ‖Δ' - (Δ' - G.Δ)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖Δ'‖ + ‖Δ' - G.Δ‖ := norm_sub_le _ _
      _ ≤ 2 * ζ := by linarith only [this, eΔ, hδζ]
  have nEL := h.smallL
  have nEM := h.smallM
  have nCfh : ‖G.Cfᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact h.nCf
  have nU₁ : ‖G.U₁‖ ≤ 1 := norm_isometry_le (Unitary.mem_iff.mp h.U₁_unitary).1
  -- the base blocks
  have b0 (Z : Op V q) {α : ℝ} (hZ : HasBlock d w α Z) : AB d w s l 0 α 0 Z :=
    AB.of_gd (Gd.of_hasBlock hc hZ)
  have bL₀ := b0 _ hL₀
  have bM₀ := b0 _ hM₀
  have bCf := b0 _ hCf
  have bEL : AB d w s l 0 ε δ G.EL := ⟨EL', Gd.of_hasBlock hc hEL, by rw [norm_sub_rev]; exact eL⟩
  have bEM : AB d w s l 0 ε δ G.EM := ⟨EM', Gd.of_hasBlock hc hEM, by rw [norm_sub_rev]; exact eM⟩
  have bΔ : AB d w s l 0 ζ δ G.Δ := ⟨Δ', Gd.of_hasBlock hc hΔ, by rw [norm_sub_rev]; exact eΔ⟩
  have bP : AB d w s l 0 1 0 G.P := AB.of_gd (Gd.letterProj hc G.Sin 0)
  have b1 : AB d w s l 0 1 0 (1 : Op V q) := AB.of_gd Gd.one
  have up {j j' : ℕ} {α e : ℝ} {Z : Op V q} (hZ : AB d w s l j α e Z) (hj : j ≤ j') : AB d w s l j' α e Z :=
    hZ.mono hc hj le_rfl le_rfl
  -- products of small numbers
  have hεδ : ε * δ ≤ δ / 1000 := by
    have := mul_le_mul_of_nonneg_right hε hδ; linarith only [this]
  have hεη : ε * η ≤ η / 1000 := by
    have := mul_le_mul_of_nonneg_right hε hη0; linarith only [this]
  have hζδ : ζ * δ ≤ δ / 1000 := by
    have := mul_le_mul_of_nonneg_right hζ hδ; linarith only [this]
  have hζη : ζ * η ≤ η / 1000 := by
    have := mul_le_mul_of_nonneg_right hζ hη0; linarith only [this]
  have hεε : ε * ε ≤ ε / 1000 := by
    have := mul_le_mul_of_nonneg_right hε hε0.le; linarith only [this]
  have nDh : ‖G.Dᴴ‖ ≤ 4 := by rw [Matrix.l2_opNorm_conjTranspose]; exact h.nD
  have nD₁h : ‖G.D₁ᴴ‖ ≤ 5 := by rw [Matrix.l2_opNorm_conjTranspose]; exact h.nD₁
  have nD₂h : ‖G.D₂ᴴ‖ ≤ 9 := by rw [Matrix.l2_opNorm_conjTranspose]; exact h.nD₂
  have nQh1 : ‖G.Qh - 1‖ ≤ 64 * ζ := h.nQh1.trans (by linarith only [nΔ])
  have nInner : ‖G.EMᴴ * G.Cf + G.Mᴴ * (G.Qh - 1) * G.Cf‖ ≤ 1 / 4 :=
    h.nInner.trans (by linarith only [h.smallΔ, h.smallM])
  -- level 1
  have bL : AB d w s l 1 2 δ G.L :=
    (AB.add hc (by norm_num) bL₀ bEL).mono hc le_rfl (by linarith only [hε]) (by linarith only [])
  have bM : AB d w s l 1 2 δ G.M :=
    (AB.add hc (by norm_num) bM₀ bEM).mono hc le_rfl (by linarith only [hε]) (by linarith only [])
  have bLE : AB d w s l 1 ε δ (G.L₀ᴴ * G.EL) :=
    (AB.mul hc (by norm_num) bL₀.conjTranspose bEL nEL).mono hc le_rfl (by linarith only [])
      (by linarith only [])
  have bEL₀ : AB d w s l 1 ε δ (G.ELᴴ * G.L₀) :=
    (AB.mul hc (by norm_num) bEL.conjTranspose bL₀ h.nL₀).mono hc le_rfl (by linarith only [])
      (by linarith only [])
  have bEE : AB d w s l 1 ε δ (G.ELᴴ * G.EL) :=
    (AB.mul hc (by norm_num) bEL.conjTranspose bEL nEL).mono hc le_rfl (by linarith only [hεε, hε0])
      (by linarith only [hεδ, hδ])
  have bME : AB d w s l 1 ε δ (G.M₀ᴴ * G.EM) :=
    (AB.mul hc (by norm_num) bM₀.conjTranspose bEM nEM).mono hc le_rfl (by linarith only [])
      (by linarith only [])
  have bEM₀ : AB d w s l 1 ε δ (G.EMᴴ * G.M₀) :=
    (AB.mul hc (by norm_num) bEM.conjTranspose bM₀ h.nM₀).mono hc le_rfl (by linarith only [])
      (by linarith only [])
  have bFF : AB d w s l 1 ε δ (G.EMᴴ * G.EM) :=
    (AB.mul hc (by norm_num) bEM.conjTranspose bEM nEM).mono hc le_rfl (by linarith only [hεε, hε0])
      (by linarith only [hεδ, hδ])
  have bCE : AB d w s l 1 ε δ (G.Cfᴴ * G.EL) :=
    (AB.mul hc (by norm_num) bCf.conjTranspose bEL nEL).mono hc le_rfl (by linarith only [])
      (by linarith only [])
  have bEC : AB d w s l 1 ε δ (G.EMᴴ * G.Cf) :=
    (AB.mul hc (by norm_num) bEM.conjTranspose bCf h.nCf).mono hc le_rfl (by linarith only [])
      (by linarith only [])
  -- level 3: the Gram corrections
  have bELp : AB d w s l 3 (3 * ε) (3 * δ) G.ELp :=
    (AB.add hc (by norm_num) (AB.add hc (by norm_num) bLE bEL₀) (up bEE (by norm_num))).mono hc le_rfl
      (by linarith only []) (by linarith only [])
  have bEMp : AB d w s l 3 (3 * ε) (3 * δ) G.EMp :=
    (AB.add hc (by norm_num) (AB.add hc (by norm_num) bME bEM₀) (up bFF (by norm_num))).mono hc le_rfl
      (by linarith only []) (by linarith only [])
  -- level 4: the series of the Gram matrices
  have bGLm : AB d w s l 4 2 (2 * η + 12 * δ) G.GLm :=
    (AB.ser hc (by norm_num) bELp h.nELp' (by linarith only [hε]) bdd_mhalf hN (by norm_num)
      (sum_norm_mul_pow_le bdd_mhalf (by positivity) (by linarith only [hε]) N)).mono hc le_rfl le_rfl
      (by linarith only [])
  have bGMi : AB d w s l 4 2 (2 * η + 12 * δ) G.GMi :=
    (AB.ser hc (by norm_num) bEMp h.nEMp' (by linarith only [hε]) bdd_mone hN (by norm_num)
      (sum_norm_mul_pow_le bdd_mone (by positivity) (by linarith only [hε]) N)).mono hc le_rfl le_rfl
      (by linarith only [])
  -- level 5
  have bA : AB d w s l 5 4 (26 * δ + 4 * η) G.A :=
    (AB.mul hc (by norm_num) (up bL (by norm_num)) bGLm h.nGLm).mono hc le_rfl (by norm_num)
      (by linarith only [])
  have bY₁ : AB d w s l 5 (2 * ε) (3 * δ + η) G.Y₁ :=
    (AB.mul hc (by norm_num) (up bCE (by norm_num)) bGLm h.nGLm).mono hc le_rfl (by linarith only [])
      (by linarith only [hεδ, hεη, hδ, hη0])
  have bD : AB d w s l 5 4 (26 * δ + 4 * η) G.D :=
    (AB.mul hc (by norm_num) (up bM (by norm_num)) bGMi h.nGMi).mono hc le_rfl (by norm_num)
      (by linarith only [])
  -- level 6
  have bN₁ : AB d w s l 6 2 (12 * δ + 6 * η) G.N₁ := by
    have := AB.ser hc (by norm_num) bY₁ h.nY₁' (by linarith only [hε]) (bdd_neg bdd_mone) hN (by norm_num)
      (sum_norm_mul_pow_le (bdd_neg bdd_mone) (by positivity) (by linarith only [hε]) N)
    rw [← ser_neg] at this
    exact this.mono hc le_rfl le_rfl (by linarith only [])
  have bD₁ : AB d w s l 6 5 (26 * δ + 4 * η) G.D₁ :=
    (AB.sub hc (by norm_num) bA (up bCf (by norm_num))).mono hc le_rfl (by norm_num) (by linarith only [])
  have bDΔ : AB d w s l 6 (4 * ζ) (5 * δ + η) (G.D * G.Δ) :=
    (AB.mul hc (by norm_num) bD (up bΔ (by norm_num)) nΔ).mono hc le_rfl le_rfl
      (by linarith only [hζδ, hζη, hδ, hη0])
  -- level 7
  have bKi₁ : AB d w s l 7 2 (12 * δ + 6 * η) G.Ki₁ :=
    (AB.mul hc (by norm_num) (up bP (by norm_num)) bN₁ h.nN₁).mono hc le_rfl (by norm_num)
      (by linarith only [])
  have bX : AB d w s l 7 (16 * ζ) (21 * δ + 5 * η) G.X :=
    (AB.mul hc (by norm_num) bDΔ (up bD (by norm_num)).conjTranspose nDh).mono hc le_rfl
      (by linarith only []) (by linarith only [hζδ, hζη, hδ, hη0])
  -- level 8
  have bDK : AB d w s l 8 10 (112 * δ + 38 * η) (G.D₁ * G.Ki₁) :=
    (AB.mul hc (by norm_num) (up bD₁ (by norm_num)) bKi₁ h.nKi₁).mono hc le_rfl (by norm_num)
      (by linarith only [])
  have bQh : AB d w s l 8 2 (84 * δ + 22 * η) G.Qh :=
    (AB.ser hc (by norm_num) bX h.nX' (by linarith only [hζ]) bdd_half hN (by norm_num)
      (sum_norm_mul_pow_le bdd_half (by positivity) (by linarith only [hζ]) N)).mono hc le_rfl le_rfl
      (by linarith only [])
  have bQh1 : AB d w s l 8 (32 * ζ) (84 * δ + 22 * η) (G.Qh - 1) := by
    have := AB.ser hc (by norm_num) bX h.nX' (by linarith only [hζ]) (bdd_drop0 bdd_half) hN (by positivity)
      ((sum_norm_mul_pow_le' (bdd_drop0 bdd_half) (by simp [drop0]) (by positivity) (by linarith only [hζ])
        N).trans (by linarith only [] : 2 * (16 * ζ) ≤ 32 * ζ))
    rw [← h.Qh_sub_one] at this
    exact this.mono hc le_rfl le_rfl (by linarith only [])
  have bQmh1 : AB d w s l 8 β (84 * δ + 22 * η) (G.Qmh - 1) := by
    have := AB.ser hc (by norm_num) bX h.nX' (by linarith only [hζ]) (bdd_drop0 bdd_mhalf) hN
      (by linarith only [hβ, hζ0])
      ((sum_norm_mul_pow_le' (bdd_drop0 bdd_mhalf) (by simp [drop0]) (by positivity) (by linarith only [hζ])
        N).trans (by linarith only [hβ] : 2 * (16 * ζ) ≤ β))
    rw [← h.Qmh_sub_one] at this
    exact this.mono hc le_rfl le_rfl (by linarith only [])
  refine ⟨bQmh1, ?_⟩
  -- level 9
  have bDKD : AB d w s l 9 50 (820 * δ + 230 * η) (G.D₁ * G.Ki₁ * G.D₁ᴴ) :=
    (AB.mul hc (by norm_num) bDK (up bD₁ (by norm_num)).conjTranspose nD₁h).mono hc le_rfl (by norm_num)
      (by linarith only [])
  have bQhM : AB d w s l 9 4 (170 * δ + 44 * η) (G.Qh * G.M) :=
    (AB.mul hc (by norm_num) bQh (up bM (by norm_num)) h.nM).mono hc le_rfl (by norm_num)
      (by linarith only [])
  have bMQ : AB d w s l 9 (64 * ζ) (169 * δ + 44 * η) (G.Mᴴ * (G.Qh - 1)) :=
    (AB.mul hc (by norm_num) (up bM (by norm_num)).conjTranspose bQh1 nQh1).mono hc le_rfl
      (by linarith only []) (by linarith only [hζδ, hδ])
  -- level 10
  have bU₁ : AB d w s l 10 51 (820 * δ + 230 * η) G.U₁ :=
    (AB.sub hc (by norm_num) (up b1 (by norm_num)) bDKD).mono hc le_rfl (by norm_num) (by linarith only [])
  have bBp : AB d w s l 10 8 (388 * δ + 96 * η) G.Bp :=
    (AB.mul hc (by norm_num) bQhM (up bGLm (by norm_num)) h.nGLm).mono hc le_rfl (by norm_num)
      (by linarith only [])
  have bMQC : AB d w s l 10 (64 * ζ) (169 * δ + 44 * η) (G.Mᴴ * (G.Qh - 1) * G.Cf) :=
    (AB.mul hc (by norm_num) bMQ (up bCf (by norm_num)) h.nCf).mono hc le_rfl (by linarith only [])
      (by linarith only [])
  -- level 11
  have bIn : AB d w s l 11 (ε + 64 * ζ) (170 * δ + 44 * η) (G.EMᴴ * G.Cf + G.Mᴴ * (G.Qh - 1) * G.Cf) :=
    (AB.add hc (by norm_num) (up bEC (by norm_num)) bMQC).mono hc le_rfl le_rfl (by linarith only [])
  have bD₂ : AB d w s l 11 9 (388 * δ + 96 * η) G.D₂ :=
    (AB.sub hc (by norm_num) (up bCf (by norm_num)) bBp).mono hc le_rfl (by norm_num) (by linarith only [])
  -- level 12
  have bY₂ : AB d w s l 12 (2 * ε + 128 * ζ) (343 * δ + 89 * η) G.Y₂ := by
    rw [h.Y₂_eq]
    exact (AB.mul hc (by norm_num) (up bGLm (by norm_num)) bIn nInner).mono hc le_rfl (by linarith only [])
      (by linarith only [hη0])
  -- level 13, 14
  have bN₂ : AB d w s l 13 2 (1372 * δ + 358 * η) G.N₂ := by
    have := AB.ser hc (by norm_num) bY₂ h.nY₂ (by linarith only [hε, hζ]) (bdd_neg bdd_mone) hN (by norm_num)
      (sum_norm_mul_pow_le (bdd_neg bdd_mone) (by positivity) (by linarith only [hε, hζ]) N)
    rw [← ser_neg] at this
    exact this.mono hc le_rfl le_rfl (by linarith only [])
  have bKi₂ : AB d w s l 14 2 (1372 * δ + 358 * η) G.Ki₂ :=
    (AB.mul hc (by norm_num) (up bP (by norm_num)) bN₂ h.nN₂).mono hc le_rfl (by norm_num)
      (by linarith only [])
  -- level 15, 16, 17
  have bDK₂ : AB d w s l 15 18 (13124 * δ + 3414 * η) (G.D₂ * G.Ki₂) :=
    (AB.mul hc (by norm_num) (up bD₂ (by norm_num)) bKi₂ h.nKi₂).mono hc le_rfl (by norm_num)
      (by linarith only [])
  have bDKD₂ : AB d w s l 16 162 (125100 * δ + 32454 * η) (G.D₂ * G.Ki₂ * G.D₂ᴴ) :=
    (AB.mul hc (by norm_num) bDK₂ (up bD₂ (by norm_num)).conjTranspose nD₂h).mono hc le_rfl (by norm_num)
      (by linarith only [])
  have bU₂ : AB d w s l 17 163 (125100 * δ + 32454 * η) G.U₂ :=
    (AB.sub hc (by norm_num) (up b1 (by norm_num)) bDKD₂).mono hc le_rfl (by norm_num) (by linarith only [])
  -- level 18
  exact (AB.mul hc (by norm_num) bU₂ (up bU₁ (by norm_num)) nU₁).mono hc le_rfl (by norm_num)
    (by linarith only [hδ, hη0])

end Hyp
end Data

/-! ### The constants -/

/-- The constant of `GramBlocksStatement`. -/
def Cst (q : ℕ) : ℕ := 50000000 * 6 ^ (16 + 18 * cst q)

theorem le_Cst (q : ℕ) : 50000000 ≤ Cst q := Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _)

theorem pow_le_Cst {s t K : ℕ} (q : ℕ) (hs : s ≤ 6 * t) (ht : 1 ≤ t) (hK : K ≤ 16 + 18 * cst q) :
    50000000 * s ^ K ≤ Cst q * t ^ Cst q := by
  have h1 : s ^ K ≤ 6 ^ K * t ^ K := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hs K
  have h2 : 6 ^ K ≤ 6 ^ (16 + 18 * cst q) := Nat.pow_le_pow_right (by norm_num) hK
  have h3 : K ≤ Cst q := by
    have hK6 : K < 6 ^ K := Nat.lt_pow_self (by norm_num)
    unfold Cst
    calc K ≤ 6 ^ K := hK6.le
      _ ≤ 6 ^ (16 + 18 * cst q) := h2
      _ ≤ 50000000 * 6 ^ (16 + 18 * cst q) := Nat.le_mul_of_pos_left _ (by norm_num)
  have h4 : t ^ K ≤ t ^ Cst q := Nat.pow_le_pow_right ht h3
  calc 50000000 * s ^ K ≤ 50000000 * (6 ^ K * t ^ K) := Nat.mul_le_mul_left _ h1
    _ = 50000000 * 6 ^ K * t ^ K := by ring
    _ ≤ 50000000 * 6 ^ (16 + 18 * cst q) * t ^ Cst q := Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h4
    _ = Cst q * t ^ Cst q := rfl

/-- The depth of the circuit for the unitary. -/
theorem amplify_depth_le {α : ℝ} (hα : α ≤ 8313) {s K d W' : ℕ} (hs : 1 ≤ s) (hK : 2 ≤ K)
    (hW : W' + 1 ≤ 38 * s) :
    amplifyDepth α (s ^ K * (d + 1)) (2 * (W' + 1) ^ 2 + 1) ≤ 50000000 * s ^ K * (d + 1) := by
  have hc : ⌈α⌉₊ ≤ 8313 := Nat.ceil_le.mpr (by exact_mod_cast hα)
  have h1 : s ^ 2 ≤ s ^ K := Nat.pow_le_pow_right hs hK
  have h2 : 1 ≤ s ^ K := Nat.one_le_pow _ _ hs
  have h3 : (W' + 1) ^ 2 ≤ 1444 * s ^ 2 := by
    calc (W' + 1) ^ 2 ≤ (38 * s) ^ 2 := Nat.pow_le_pow_left hW 2
      _ = 1444 * s ^ 2 := by ring
  have hd : 1 ≤ d + 1 := by omega
  unfold amplifyDepth
  set T := s ^ K * (d + 1)
  have hT : s ^ K ≤ T := Nat.le_mul_of_pos_right _ hd
  calc (2 * ⌈α⌉₊ + 1) * (T + 1) + 2 * ⌈α⌉₊ * (2 * (W' + 1) ^ 2 + 1) + 1
      ≤ 16627 * (T + 1) + 16626 * (2 * (1444 * s ^ 2) + 1) + 1 := by
        gcongr <;> omega
    _ ≤ 50000000 * T := by nlinarith
    _ = 50000000 * s ^ K * (d + 1) := by ring

end GramBlocks

open GramBlocks in
/-- **Lemma 23 and Lemma 33 with blocks.** -/
theorem gramBlocks (q : ℕ) [NeZero q] (hq : 2 ≤ q) : GramBlocksStatement q := by
  refine ⟨Cst q, (le_Cst q).trans' (by norm_num), ?_⟩
  intro V _ _ Sin Sout L₀ M₀ EL EM Cf _ hL₀ hM₀ hEL hEM hCf hLL hMM hCC hCL hCM hEL1 hEM1 hΔ1
  let G : Data V q := ⟨Sin, Sout, L₀, M₀, EL, EM, Cf⟩
  have hC : (50000000 : ℝ) ≤ Cst q := by exact_mod_cast le_Cst q
  have hsmall {x : ℝ} (hx : (Cst q : ℝ) * x ≤ 1) (hx0 : 0 ≤ x) : x ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_right hC hx0
    linarith only [this, hx]
  have h : G.Hyp :=
    { hL₀ := hL₀, hM₀ := hM₀, hEL := hEL, hEM := hEM, hCf := hCf, LL := hLL, MM := hMM, CC := hCC,
      CL := hCL, CM := hCM, smallL := hsmall hEL1 (norm_nonneg _), smallM := hsmall hEM1 (norm_nonneg _),
      smallΔ := hsmall hΔ1 (norm_nonneg _) }
  refine ⟨G.B, G.Bi, G.W, supportedOn_cmp _ _, supportedOn_cmp _ _, supportedOn_cmp _ _, h.W_unitary, h.B_Bi,
    h.M_eq, h.norm_B.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)), ?_⟩
  intro d w ε ζ δ EL' EM' Δ' bL₀ bM₀ bCf bEL eL bEM eM hε0 hCε bΔ eΔ hCζ hδ hδζ N
  -- the sizes
  set l := Nat.log 2 (N + 2) + 3 with hl
  set s := Fintype.card V + w + N + 6 with hs
  have hlog : Nat.log 2 (N + 2) < N + 2 :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_log_le_self 2 (by omega))
  have hc : Ctx V q w s l :=
    { two_le_q := hq, two_le_s := by omega, card_le := by omega, one_le_l := by omega,
      pow_le := by
        have := Nat.pow_log_le_self 2 (show N + 2 ≠ 0 by omega)
        rw [hl, pow_add]
        omega }
  have hN : N + 2 ≤ 2 ^ l := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (N + 2)
    have h2 : 2 ^ (Nat.log 2 (N + 2)).succ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hε : ε ≤ 1 / 1000 := hsmall hCε hε0.le
  have hζ : ζ ≤ 1 / 1000 := hsmall hCζ bΔ.pos.le
  have hCz : 32 * ζ ≤ Cst q * ζ := mul_le_mul_of_nonneg_right (by linarith only [hC]) bΔ.pos.le
  obtain ⟨hB, hW⟩ := h.blocks hc hN bL₀ bM₀ bCf bEL eL bEM eM hε bΔ eΔ hζ hδ hδζ (β := Cst q * ζ) hCz
  set η := (1 / 2 : ℝ) ^ N with hη
  have hη0 : 0 ≤ η := by positivity
  have hCη : (50000000 : ℝ) * (δ + η) ≤ Cst q * (δ + η) := mul_le_mul_of_nonneg_right hC (by positivity)
  have ht : 1 ≤ w + N + Fintype.card V + 1 := by omega
  have hst : s ≤ 6 * (w + N + Fintype.card V + 1) := by omega
  have hwork (k : ℕ) (hk : k ≤ 113) : #Sout + (w + k * l) + 2 ≤
      Cst q * (w + #Sout + Nat.log 2 (N + 2) + 1) := by
    have h1 : 341 * (w + #Sout + Nat.log 2 (N + 2) + 1) ≤ Cst q * (w + #Sout + Nat.log 2 (N + 2) + 1) :=
      Nat.mul_le_mul_right _ ((le_Cst q).trans' (by norm_num))
    have h2 : k * l ≤ 113 * l := Nat.mul_le_mul_right _ hk
    omega
  have hSout : #Sout ≤ Fintype.card V := card_le_univ Sout
  constructor
  · -- the block of `B - 1`
    obtain ⟨Z, ⟨a, ha, hZ⟩, eZ⟩ := hB
    have h1 := (hasBlock_cmp hZ G.Sout).mono_scale hq ha
    refine ⟨GramBlocks.cmp G.Sout Z, h1.mono ?_ ?_, ?_⟩
    · have hp := pow_le_Cst q hst ht (K := 16 + 8 * cst q) (by omega)
      have h2 : 1 ≤ s ^ (16 + 8 * cst q) * (d + 1) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
      calc s ^ (16 + 8 * cst q) * (d + 1) + 1 ≤ 50000000 * s ^ (16 + 8 * cst q) * (d + 1) := by
            rw [mul_assoc]; omega
        _ ≤ Cst q * (w + N + Fintype.card V + 1) ^ Cst q * (d + 1) := Nat.mul_le_mul_right _ hp
    · change #Sout + (w + (1 + 2 * 8) * l) + 1 ≤ _
      have := hwork (1 + 2 * 8) (by norm_num)
      omega
    · have e1 : GramBlocks.cmp G.Sout Z - (G.B - 1) =
          GramBlocks.cmp G.Sout (Z - (G.Qmh - (1 : Op V q))) := by
        rw [cmp_sub, cmp_sub, cmp_one]; rfl
      rw [e1]
      refine (norm_cmp_le _ _).trans ?_
      rw [norm_sub_rev]
      refine eZ.trans ?_
      linarith only [hCη, hδ, hη0]
  · -- the circuit of `W`
    obtain ⟨Z, ⟨a, ha, hZ⟩, eZ⟩ := hW
    by_cases hsm : 300000 * (δ + η) ≤ 1 / 4
    · have hA : ‖GramBlocks.cmp G.Sout Z - G.W‖ ≤ 300000 * (δ + η) := by
        have e1 : GramBlocks.cmp G.Sout Z - G.W = GramBlocks.cmp G.Sout (Z - G.W₀) := by rw [cmp_sub]; rfl
        rw [e1]
        refine (norm_cmp_le _ _).trans ?_
        rw [norm_sub_rev]
        exact eZ
      have h1 := (hasBlock_cmp hZ G.Sout).amplify hq h.W_unitary hA hsm
      refine h1.mono ?_ ?_ ?_
      · have hp := pow_le_Cst q hst ht (K := 16 + 18 * cst q) le_rfl
        have h2 := amplify_depth_le (d := d) ha (show 1 ≤ s by omega) (show 2 ≤ 16 + 18 * cst q by omega)
          (W' := #G.Sout + (w + (1 + 2 * 18) * l)) (by
            change #Sout + (w + (1 + 2 * 18) * l) + 1 ≤ 38 * s
            omega)
        exact h2.trans (Nat.mul_le_mul_right _ hp)
      · change #Sout + (w + (1 + 2 * 18) * l) + 2 ≤ _
        exact hwork (1 + 2 * 18) (by norm_num)
      · linarith only [hCη, hδ, hη0]
    · have h0 : ApproxOn 0 0 2 G.W := by
        have hW1 : ‖(1 : Op V q) - G.W‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one]
          have := norm_isometry_le (Unitary.mem_iff.mp h.W_unitary).1
          linarith
        have := (ApproxOn.of_circuit
          (FreeDepthOn.one (univ : Finset V) 0 : FreeDepth 0 (1 : Op V q))).congr hW1
        rwa [zero_add] at this
      refine h0.mono (Nat.zero_le _) (Nat.zero_le _) ?_
      have hsm' := not_le.mp hsm
      linarith only [hCη, hsm']

end GibbsDepth
