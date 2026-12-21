import JointAreaLaws.Replica.Place
import JointAreaLaws.Wire.Order

/-! A uniform split-versus-shared comparison. The correction is logarithmic in the cell dimension and inverse quadratic in the number of interior slabs for the interaction cost. -/
noncomputable section
namespace JointAreaLaws.Replica
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open scoped ComplexOrder MatrixOrder
variable {X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y]
  {u k : ℕ} {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)] [∀ i,Nonempty (W i)]
  {a b : ℝ}

def tax (X : Type) [Fintype X] (b : ℝ) (u : ℕ) :=
  32 + 3*log (Fintype.card X) + 8*b/u/u

theorem tax_pos (X : Type) [Fintype X] [Nonempty X] (hb : 0 ≤ b) (u : ℕ) :
    0 < tax X b u := by
  have ht : 0 ≤ log (Fintype.card X) :=
    log_nonneg (by exact_mod_cast Fintype.card_pos (α := X))
  unfold tax;positivity

theorem enough (X : Type) [Fintype X] [Nonempty X] (hb : 0 ≤ b) (u : ℕ) :
    ∃ N : ℕ,0 < N ∧ 2*(Fintype.card X:ℝ)*exp (4*b/u/u) ≤ N ∧
      (N:ℝ)^2*((Fintype.card X:ℝ)*exp (-tax X b u)) ≤ 1/8 := by
  let d := (Fintype.card X:ℝ)
  let c := 4*b/u/u
  have hd : 1 ≤ d := by unfold d;exact_mod_cast Fintype.card_pos (α := X)
  have he : 1 ≤ exp c := one_le_exp_iff.mpr (by unfold c;positivity)
  let n := ⌈2*d*exp c⌉₊
  have hn : 2*d*exp c ≤ n := Nat.le_ceil _
  have hd' : 0 < d := by linarith
  have hu : (n:ℝ) ≤ 4*d*exp c := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*d*exp c)
    unfold n; nlinarith [one_le_mul_of_one_le_of_one_le hd he]
  refine ⟨n,Nat.ceil_pos.mpr (by positivity),hn,?_⟩
  change (n:ℝ)^2*(d*exp _) ≤ _
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 2)
    (by positivity : 0 ≤ d * exp (-tax X b u))).trans
  rw [← log_le_log_iff (by positivity) (by norm_num),log_mul (by positivity) (by positivity),
    log_pow,log_mul (by positivity) (by positivity),log_mul (by norm_num) hd'.ne',
    log_mul (by positivity) (by positivity),log_exp,log_exp,one_div,log_inv]
  push_cast
  unfold c tax d
  simp only [div_eq_mul_inv]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]

theorem bottom (A : Op X) (h : A.IsHermitian) :
    ∃ (E : Energy X) (m : ℝ), E.mat = A-(m:ℂ) • (1:Op X) ∧ 0 ≤ E.mat ∧ 1 ≤ E.Z := by
  let D := Energy.ofHermitian _ h
  obtain ⟨i,_,hi⟩ := exists_min_image univ D.E univ_nonempty
  let E := offset D (D.E i)
  refine ⟨E,D.E i,by rw [show E = offset D (D.E i) from rfl,offset_mat,Energy.ofHermitian_mat],?_,?_⟩
  · have he (j) : 0 ≤ E.E j := sub_nonneg.mpr (hi j (mem_univ _))
    exact ((Matrix.PosSemidef.diagonal (d := fun i => (E.E i:ℂ))
      (fun j => by change (0:ℂ) ≤ (E.E j:ℂ);exact_mod_cast he j)).mul_mul_conjTranspose_same E.U).nonneg
  have he : E.E i = 0 := sub_self _
  exact le_trans (by rw [he,neg_zero,exp_zero] : 1 ≤ exp (-(E.E i)))
    (single_le_sum (f := fun j => exp (-E.E j)) (fun _ _ => (exp_pos _).le) (mem_univ i))

variable {M : Op (Space X Y W)} {A B : Op (X × Y)}

theorem obstruction (hs : Net.LocalSum M b) (hc : ‖M‖ ≤ b)
    (hm : M.IsHermitian) (ha : A.IsHermitian) (hb : B.IsHermitian) (hu : 0 < u) (hk : 8*u+1 ≤ k)
    (E : Energy (Space X Y W)) (hE : E.mat = shared M A B) (h₀ : 0 ≤ E.mat) (hZ : 1 ≤ E.Z)
    (hg : (tax (Space X Y W) b u:ℂ) • (1:Op _) ≤ separate M A B) : False := by
  let H := Energy.ofHermitian _ (ha.add hb)
  have hH : H.mat = A+B := Energy.ofHermitian_mat _ _
  obtain ⟨N,hN,hi,hq⟩ := enough (Space X Y W) hs.nonneg u
  haveI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have he (σ : Perm (Fin N)) := gen_le M σ A B hH E hE hg
  have hm' (σ : Perm (Fin N)) : 0 ≤ generator H M σ :=
    (base_positive σ E h₀ (tax_pos _ hs.nonneg u).le).trans (he _)
  have hx : generator H M (1:Perm (Fin N)) = repeated (Fin N) E.mat := by
    rw [gen_one M A B hH,hE]
  exact replicas hs hc (by rw [hH];rwa [hE,shared] at h₀) hu hk E hZ (fun σ => gen_herm M σ H hm)
    hm' (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) hx he

theorem compare (hs : Net.LocalSum M b) (hc : ‖M‖ ≤ b)
    (hm : M.IsHermitian) (ha : A.IsHermitian) (hb : B.IsHermitian) (hu : 0 < u) (hk : 8*u+1 ≤ k)
    (hg : (a:ℂ) • (1:Op _) ≤ separate M A B) :
    ((a-tax (Space X Y W) b u:ℝ):ℂ) • (1:Op _) ≤ shared M A B := by
  obtain ⟨E,c,he,h0,hZ⟩ := bottom (shared M A B)
    ((embed_hermitian _ (ha.add hb)).add hm)
  let U := A - (c:ℂ) • 1
  have hU : U.IsHermitian := ha.sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  have h₁ : E.mat = shared M U B := by
    rw [he,shared,shared];unfold U
    rw [map_add,map_add,map_sub,map_smul,map_one];abel
  have h₂ : separate M U B = separate M A B - (c:ℂ) • 1 := by
    unfold separate U
    rw [map_sub,map_smul,map_one,map_sub,map_smul,map_one];abel
  have hf : a-tax (Space X Y W) b u ≤ c := by
    by_contra! h'
    apply obstruction hs hc hm hU hb hu hk E h₁ h0 hZ
    rw [h₂]
    exact le_trans (Wire.scalar_mono PosSemidef.one (by linarith :
      tax (Space X Y W) b u ≤ a-c)) (by
      rw [Complex.ofReal_sub,sub_smul];exact sub_le_sub hg le_rfl)
  rw [he,sub_nonneg] at h0
  exact le_trans (Wire.scalar_mono PosSemidef.one hf) h0


end JointAreaLaws.Replica
