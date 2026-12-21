import JointAreaLaws.Wiring.Run

/-! Counting the multiplicities of the physical dimensions. Logarithms of exponentially large Hilbert-space dimensions can be computed without materializing those integers. -/
noncomputable section
namespace JointAreaLaws.Normalize
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine Wiring CkgGap
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}

def count (Λ : Box 1 d) (a : Fin d) :=
  ((dimensions Λ).filter fun x => decide (x = a.val+1)).length

def sitesEquiv (Λ : Box 1 d) : Fin Λ.length ≃ Λ.Point where
  toFun := Λ.site
  invFun y := y 0
  left_inv _ := rfl
  right_inv _ := pos_injective _ rfl

variable (Λ : Box 1 d)
theorem count_eq (a : Fin d) :
    count Λ a = ∑ i : Fin Λ.length, if Λ.spin (Λ.site i)+1=a.val+1 then 1 else 0 := by
  have he (L : List ℕ) :
      (L.filter fun x => decide (x = a.val+1)).length =
        (L.map fun x => if x=a.val+1 then 1 else 0).sum := by
    induction L with
    | nil => rfl
    | cons x l ih =>
      by_cases h : x = a.val+1 <;> simp [h,ih,add_comm]
  rw [count,he,dimensions,List.map_ofFn,List.sum_ofFn];rfl

theorem weighted (F : ℕ → ℝ) :
    ∑ a : Fin d,(count Λ a:ℝ)*F (a.val+1) =
      ∑ i : Fin Λ.length,F (Λ.spin (Λ.site i)+1) := by
  simp only [count_eq,Nat.cast_sum,Finset.sum_mul];rw [sum_comm]
  apply sum_congr rfl
  intro i _
  let b : Fin d := ⟨Λ.spin (Λ.site i),Λ.bound _⟩
  rw [sum_eq_single b]
  · simp [b]
  · intro x _ hx
    have he : Λ.spin (Λ.site i) ≠ x.val := fun h => hx (Fin.ext h.symm)
    simp [he]
  simp

theorem total_count : ∑ a : Fin d,(count Λ a:ℝ) = Λ.length := by
  simpa using weighted Λ (fun _ => 1)

theorem log_config :
    log (Fintype.card Λ.Config) = ∑ a : Fin d,(count Λ a:ℝ)*log (a.val+1:ℕ) := by
  rw [weighted Λ (fun k => log k)]
  simp only [Box.Config,Fintype.card_pi,Fintype.card_fin,Nat.cast_prod]
  rw [Real.log_prod (fun i _ => by positivity)]
  exact ((sitesEquiv Λ).sum_comp (fun x => log (Λ.spin x+1:ℕ))).symm

theorem config_cost : log (Fintype.card Λ.Config) ≤ (Λ.length:ℝ)*d := by
  rw [log_config]
  apply (sum_le_sum (g := fun a : Fin d => (count Λ a:ℝ)*d) ?_).trans
  · rw [← sum_mul,total_count]
  intro a _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (log_le_self (by positivity : 0 ≤ ((a.val+1:ℕ):ℝ))).trans (Nat.cast_le.mpr a.isLt)

variable (j : Job M d R t)
def slots (j : Job M d R t) := rows j * span R (width j) * 2

theorem padded_card : Fintype.card (System j) = d.factorial ^ slots j := by
  rw [Fintype.card_congr (digitMap d R (width j) (rows j)),Fintype.card_fun,
    Fintype.card_congr (linear R (width j) (rows j)),Fintype.card_prod]
  simp only [Glyph,Fintype.card_fin,slots]

theorem log_spare (hr : 0 < R) :
    log (Fintype.card (Aux j.Λ R (width j) (rows j))) =
      slots j * log d.factorial - ∑ a : Fin d,(count j.Λ a:ℝ)*log (a.val+1:ℕ) := by
  have hc := Fintype.card_congr (Packing.layout j.Λ (geometry j hr))
  rw [Fintype.card_prod,padded_card j] at hc
  have ht := congrArg (fun n : ℕ => log n) hc
  simp only [Nat.cast_mul,Nat.cast_pow,log_pow] at ht
  rw [log_mul (by positivity) (by positivity),log_config] at ht
  linarith


end JointAreaLaws.Normalize
