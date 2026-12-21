import JointAreaLaws.Loop.Flags

/-! A local error is a sum of errors at individual virtual indices. Its cost is independent of the physical Hilbert space dimension. -/
noncomputable section
namespace JointAreaLaws.Emit
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Loop Process
variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X] {η : ℝ}

def choose (p : Perm I) (f : I → J) (i : I) : Tile J X →ₗ[ℂ] Op X where
  toFun T := T (f i) (f (p i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def network (p : Perm I) : MultilinearMap ℂ (fun _ : I => Tile J X) (Op (I → X)) :=
  ∑ f : I → J,bundle.compLinearMap (choose p f)

omit [DecidableEq J] [Fintype X] [DecidableEq X] in
theorem network_eq (p : Perm I) (T : I → Tile J X) : network p T = evaluate p T := by
  rw [network,MultilinearMap.sum_apply];rfl

def pin (a b : J) (P : Op X) : Tile J X := fun i j => if i = a ∧ j = b then P else 0

def atom (T : Tile J X) := ∃ a b P, ‖P‖ ≤ 1 ∧ T = pin a b P

omit [Fintype J] in
theorem pin_bound (a b : J) {M : Op X} (he : 0 ≤ η) (h : ‖M‖ ≤ η) :
    Bound Emit.atom (pin a b M) η := by
  rcases he.eq_or_lt with hz|hp
  · subst η
    have ht := norm_le_zero_iff.mp h
    have hh : pin a b M = 0 := by funext;simp [pin,ht]
    intro f Z _ _;rw [hh,map_zero,norm_zero,zero_mul]
  let P := (η:ℂ)⁻¹ • M
  have hn : ‖P‖ ≤ 1 := by
    rw [show P = (η:ℂ)⁻¹ • M from rfl,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg he,
      inv_mul_le_iff₀ hp,mul_one]
    exact h
  have hs : (η:ℂ) • pin a b P = pin a b M := by
    funext i j
    simp only [Pi.smul_apply,pin]
    split
    · exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne') _
    exact smul_zero _
  have hh := (Process.atom (S := Emit.atom) (x := pin a b P) ⟨a,b,P,hn,rfl⟩).smul (η:ℂ)
  rwa [hs,Complex.norm_real,Real.norm_of_nonneg he,mul_one] at hh

theorem tile_bound {T : Tile J X} (he : 0 ≤ η) (h : ∀ a b, ‖T a b‖ ≤ η) :
    Bound Emit.atom T ((Fintype.card J:ℝ)^2*η) := by
  have hu := Bound.sum univ _ _ fun a _ => Bound.sum univ _ _ fun b _ =>
    pin_bound a b he (h a b)
  have hh : ∑ a,∑ b,pin a b (T a b) = T := by
    funext i j
    simp [Finset.sum_apply,pin,ite_and]
  rw [hh] at hu
  simpa only [sum_const,card_univ,nsmul_eq_mul,sq,mul_assoc] using hu

theorem tensor_norm {A : I → Op X} [Nonempty X] (b : I → ℝ) (hb : ∀ i,0 < b i)
    (h : ∀ i,‖A i‖ ≤ b i) : ‖tensor A‖ ≤ ∏ i,b i := by
  let U i := (b i:ℂ)⁻¹ • A i
  have hu (i) : ‖U i‖ ≤ 1 := by
    rw [show U i = (b i:ℂ)⁻¹ • A i from rfl,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg (hb _).le,inv_mul_le_iff₀ (hb _),mul_one];exact h _
  have hn := mask_norm univ (A := U) (fun i _ => hu i)
  simp only [mask,mem_univ,if_true] at hn
  have he : A = fun i => (b i:ℂ) • U i := by
    funext i;exact (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (hb i).ne') _).symm
  change ‖bundle A‖ ≤ _
  rw [he,bundle.map_smul_univ,norm_smul,norm_prod]
  simp only [Complex.norm_real,Real.norm_of_nonneg (hb _).le]
  exact mul_le_of_le_one_right (prod_nonneg fun i _ => (hb _).le) hn


end JointAreaLaws.Emit
