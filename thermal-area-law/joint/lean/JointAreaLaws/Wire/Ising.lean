import JointAreaLaws.Wire.Spins

/-! Local form on the physical wire. The endpoint controls couple to
a single X on each end and the bulk is a transverse-field Ising chain. -/
noncomputable section
namespace JointAreaLaws.Wire.Spins
open Matrix Gibbs Finset Plane
variable {n : ℕ}

def X (i : Fin n) := mono (toggle i) (fun _ => 1)
def field (i : Fin n) := diagonal (fun x : Mid n => bitSign (x i))

theorem X_unit (i : Fin n) : X i ∈ unitary (Op (Mid n)) := by
  have hs : (X i)ᴴ = X i := mono_star (p := toggle i) (a := fun _ => 1)
    (fun _ => turn_turn _ _) (fun _ => (star_one _).symm)
  have he : X i * X i = 1 := mono_sq (p := toggle i) (a := fun _ => 1)
    (fun _ => turn_turn _ _) (fun _ => one_mul _)
  constructor <;> rw [star_eq_conjTranspose,hs,he]

theorem field_square (i : Fin n) : field i * field i = 1 := by
  rw [field,diagonal_mul_diagonal,← diagonal_one]
  exact congrArg diagonal (funext fun _ => bitSign_sq _)

theorem shade_step {i j : Fin n} (h : i.val = j.val + 1) (x : Mid n) :
    shade i x = bitSign (x j) * shade j x := by
  rw [shade,show i.castSucc = j.succ from Fin.ext h,parity_next];rfl

theorem mono_scale (p : Mid n → Mid n) (a : Mid n → ℂ) (t : ℂ) :
    t • mono p a = mono p (fun x => t*a x) := by
  ext i j;rw [Matrix.smul_apply,smul_eq_mul,mono_entry,mono_entry];split <;> simp

theorem inlet_eq (n : ℕ) : (chain n).inlet = X 0 := by
  change gamma false (0:Fin (n+1)) = X 0
  rw [gamma,X]
  congr 1
  funext x
  exact parity_zero x

theorem outlet_eq (n : ℕ) : (chain n).outlet = X (Fin.last n) := by
  let i := Fin.last n
  change -Complex.I • (gamma true i * Z (n+1)) = X i
  rw [gamma,Z,← mono_diag,mono_pair,mono_scale,X,Function.id_comp]
  congr 1
  funext x
  have he : total x = bitSign (x i)*shade i x := parity_next i x
  rw [toggle,total_turn (show i.castSucc.val < n+1 from i.isLt),he,phase,if_pos rfl]
  calc
    _ = -(Complex.I * Complex.I) * (bitSign (x i) * bitSign (x i)) *
      (shade i x * shade i x) := by ring
    _ = _ := by rw [Complex.I_mul_I,bitSign_sq,shade_sq];ring

theorem onsite (i : Fin n) : Complex.I • (gamma false i * gamma true i) = -field i := by
  rw [gamma,gamma,mono_pair,mono_scale,show toggle i ∘ toggle i = id from funext (turn_turn _),
    field,← mono_diag,← neg_one_smul ℂ (mono id _), mono_scale]
  congr 1
  funext x
  simp only [phase,if_true,Bool.false_eq_true,if_false,shade_turn,lt_self_iff_false,
    toggle_self,bitSign_not]
  calc
    _ = (Complex.I * Complex.I) * (shade i x * shade i x) * bitSign (x i) := by ring
    _ = _ := by rw [Complex.I_mul_I,shade_sq,mul_one]

theorem adjacent {i j : Fin n} (h : i.val = j.val+1) :
    Complex.I • (gamma false i * gamma true j) = X i * X j := by
  rw [gamma,gamma,mono_pair,mono_scale,X,X,mono_pair]
  congr 1
  funext x
  have hne : i ≠ j := fun e => by subst j;omega
  simp only [phase,if_true,Bool.false_eq_true,if_false,shade_turn,
    if_neg (show ¬i < j by omega),toggle_away hne,shade_step h,one_mul]
  calc
    _ = -(Complex.I * Complex.I) * (bitSign (x j) * bitSign (x j)) *
      (shade j x * shade j x) := by ring
    _ = _ := by rw [Complex.I_mul_I,bitSign_sq,shade_sq];ring

def localOp (i j : Fin (n+1)) : Op (PathBits n) :=
  if i = j then -field i else X i * X j

theorem chain_entry (i j : Fin (n+1)) :
    (Complex.I*(link n i j:ℂ)) • ((chain n).L.op i * (chain n).R.op j) =
      (link n i j:ℂ) • localOp i j := by
  change (Complex.I*(link n i j:ℂ)) • (gamma false i * gamma true j) = _
  rw [mul_comm,← smul_smul,localOp]
  by_cases h : i = j
  · subst j; rw [if_pos rfl,onsite]
  by_cases hi : i.val = j.val+1
  · rw [if_neg h,adjacent hi]
  rw [link_zero _ _ h hi,Complex.ofReal_zero,zero_smul,zero_smul]

def bias (n : ℕ) := ∑ i, (linkFrame n).σ i

theorem ising (n : ℕ) :
    (chain n).D.H.mat = (bias n : ℂ) • (1:Op (PathBits n)) +
      ∑ i : Fin (n+1), ∑ j, (link n i j : ℂ) • localOp i j := by
  rw [Line.D,energy_eq,Pair.bilinear,bias]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => chain_entry i j

end JointAreaLaws.Wire.Spins
