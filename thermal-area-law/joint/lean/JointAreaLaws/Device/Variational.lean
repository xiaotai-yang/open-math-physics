import JointAreaLaws.Device.Model
import JointAreaLaws.Decode.Device

/-! Free energy bounds for the complete register-and-lead device
before converting virtual interactions into physical wires. -/
noncomputable section
namespace JointAreaLaws.Device
open Matrix Gibbs Real Finset Equiv Tree Clock Lower
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {X Y R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype R] [DecidableEq R] {m n : ℕ} {b q h T s : ℝ}

theorem mean_budget (ρ : State X) {A B : Op X} {α : ℝ}
    (h : ∀ v,form A v ≤ form B v + α*Lower.mass v) :
    (ρ.mean A).re ≤ (ρ.mean B).re + α := by
  have he := mean_mono ρ (A := A) (B := B+(α:ℂ) • (1:Op X)) (fun v => by
    rw [form_add,form_scale,form_one];exact h v)
  rwa [State.mean_add,State.mean_smul,State.mean_one,mul_one,Complex.add_re,Complex.ofReal_re] at he

theorem compress_free [Nonempty X] [Nonempty Y] (J : Matrix Y X ℂ) (hJ : Jᴴ*J = 1)
    (D : Energy X) (H : Energy Y) {η : ℝ}
    (h : ∀ v,form H.mat (J *ᵥ v) ≤ form D.mat v + η * Lower.mass v) :
    -log H.Z ≤ -log D.Z + η := by
  have hh := Decode.free_trial H (Decode.push J hJ D.gibbs)
  rw [Decode.push_mean,Decode.push_entropy] at hh
  have he := mean_budget D.gibbs (A := Jᴴ * H.mat * J) (B := D.mat) (α := η)
    (fun v => by rw [Core.form_pull];exact h _)
  linarith [Decode.gibbs_free D]

theorem renamed_mean (ρ : State X) (e : Y ≃ X) (M : Op Y) :
    (ρ.relabel e).mean M = ρ.mean (M.submatrix e.symm e.symm) := by
  have ht := ρ.relabel_mean e (M.submatrix e.symm e.symm)
  simpa [submatrix_submatrix] using ht

def asNumber (g : Raw R m n → ℝ) : Op (Raw R m n) :=
  diagonal (fun z => (g z:ℂ))

theorem price_value (v : Raw R m n × Y → ℂ) (g : Raw R m n → ℝ) :
    form (asNumber g ⊗ₖ (1:Op Y)) v = average v g := by
  rw [Decode.first_form,average_by]
  exact sum_congr rfl fun y _ => Core.form_diagonal g (across v y)

theorem number_encoded (z : Raw R m n) :
    numberOut z = number (encode R m n z) := by
  simp only [numberOut,number,waste,cold_iff];rfl

def decoded (ρ : State (Raw R m n × Y)) := ρ.relabel (Fields.onBook Y R m n)
def requested (ρ : State (Raw R m n × Y)) := Decode.read observe (decoded ρ)

theorem phys_count (ρ : State (Raw R m n × Y)) :
    (left (decoded ρ)).mean (asNumber numberOut) = (left ρ).mean (asNumber number) := by
  rw [left_mean,left_mean,decoded,renamed_mean]
  congr 1
  ext ⟨z,i⟩ ⟨w,j⟩
  simp only [Fields.onBook,Equiv.prodCongr_symm,submatrix_apply,Equiv.prodCongr_apply,
    Prod.map_apply,Equiv.refl_symm,Equiv.refl_apply,kroneckerMap_apply,asNumber,diagonal_apply,number_encoded,
    Equiv.apply_symm_apply,(encode R m n).symm.injective.eq_iff]

theorem decoded_faithful {ρ : State (Raw R m n × Y)} (hρ : ρ.Faithful) : (decoded ρ).Faithful :=
  fun _ => hρ _

namespace Fields
variable (L : Fields R Y m)

def virtual (hq : |q| ≤ 1) (n : ℕ) (h T : ℝ) :=
  Energy.ofHermitian _ (L.selfadjoint hq n h T)

theorem virtual_mat (hq : |q| ≤ 1) (n : ℕ) (h T : ℝ) :
    (L.virtual hq n h T).mat = L.matrix hq n h T := Energy.ofHermitian_mat _ _

def readout (m n : ℕ) (R : Type) (Y : Type)
    [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y] (L : Fields R Y m) :=
  Decode.block (fun z : Raw R m n => L.aim (observe z))

theorem lower_mean (ρ : State (Raw R m n × Y)) (hq : |q| ≤ 1) (h₀ : 0 < q) (hℓ : leakage m q ≤ 1)
    (hn : 2^m ≤ n+1) (hb : 0 < b) (hh : 1 ≤ h)
    {K : Op (Row m n)} (hp : Price m n b h K) (hw : overheadRate m q b h ≤ T) :
    ((Device.requested ρ).mean (Decode.block L.aim)).re +
      ((left (decoded ρ)).mean (bill R K h)).re + h*((left ρ).mean (asNumber number)).re ≤
      (ρ.mean (L.virtual hq n h T).mat).re + residual R m n q b h := by
  let W := (bill R K h) ⊗ₖ (1 : Op Y)
  let A := readout m n R Y L + W + (h:ℂ) • (asNumber (R := R) (m := m) (n := n) numberOut ⊗ₖ (1:Op Y))
  let B := (L.matrix hq n h T).submatrix (onBook Y R m n) (onBook Y R m n)
  have ht (v) : form A v ≤ form B v + residual R m n q b h*Lower.mass v := by
    have he := Device.lower v L.test hq h₀ hℓ hn hb hh hp hw
    rw [show form B v = _ from L.value v hq h T]
    unfold A W readout
    rw [form_add,form_add,form_scale,price_value,Decode.first_form]
    have hx : form (Decode.block (fun z : Raw R m n => L.aim (observe z))) v =
        L.baseline v + message L.test v (Tree.read (alphabet m)) := L.requested _ _
    rw [hx,show (∑ y,form (bill R K h) (fun x => v (x,y))) = bookCost K h v from rfl]
    linarith
  have he := mean_budget (decoded ρ) ht
  unfold A W readout at he
  rw [State.mean_add,State.mean_add,State.mean_smul,← left_mean,← left_mean,phys_count,
    Complex.add_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at he
  have hu : (decoded ρ).mean B = ρ.mean (L.matrix hq n h T) := State.relabel_mean _ _ _
  rw [hu] at he
  rw [Device.requested,Decode.read_block,virtual_mat]
  exact he

theorem trial_bound [Nonempty Y] (H : Energy (Input R m × Y)) (he : H.mat = Decode.block L.aim)
    (hq : |q| ≤ 1) (h₀ : 0 < q) (hℓ : leakage m q ≤ 1) (T : ℝ) (hb : 0 < b) (hh : 1 ≤ h)
    (hs : 0 ≤ s) (hr : 2^m ≤ ((n+1-2^m:ℕ):ℝ)*s) (hn : 2^m < n+1) :
    -log (L.virtual hq n h T).Z ≤ -log H.Z + trialRate R m n q b h s := by
  let F := (L.virtual hq n h T).relabel (onBook Y R m n)
  rw [← Energy.relabel_Z _ (onBook Y R m n)]
  apply compress_free _ (spread_iso R Y q hn.le) H
  intro u
  rw [Energy.relabel_mat,virtual_mat,he,← L.request_trial u q hn.le]
  change form _ (trial q n u) ≤ _
  rw [L.value,trial_zero _ _ hq]
  have hU := Device.upper u L.test hq h₀ hℓ hb hh hs hr hn
  dsimp only at hU
  linarith

end Fields
end JointAreaLaws.Device
