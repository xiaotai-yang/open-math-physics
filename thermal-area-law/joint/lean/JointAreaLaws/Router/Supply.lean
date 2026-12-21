import JointAreaLaws.Router.Direct

/-! Nearest-neighbor checks and lead Hamiltonians, with all incident norms charged to the relevant cells. -/
noncomputable section
namespace JointAreaLaws.Router
open Tree Clock Device Equiv Finset Plane Gibbs Matrix Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {R : Type} [Fintype R] [DecidableEq R] {m n l : ℕ}
  {P : Floor R m n l} {t h : ℝ}

theorem Adjacent.rule (hp : Adjacent P) (v : Slot R m n) (i : Check m) :
    P.grid.distance (P.cell (v,firstPos i)) (P.cell (v,secondPos i)) ≤ 1 := by
  rcases i with j|j|u
  · simp [firstPos,secondPos,Box.distance,Nat.dist]
  · exact hp.row v j
  simp [firstPos,secondPos,Box.distance,Nat.dist]

theorem checks (hp : Adjacent P) (hh : 0 ≤ h) (hn : 2^m ≤ n+1) :
    Supply P.pack (∑ v : Slot R m n,∑ i,rule h l v i)
      (fun z => 96*(m+1:ℝ)*h*P.dataCost z) := by
  let I := Slot R m n × Check m
  let p (a : I) := P.cell (a.1,firstPos a.2)
  let q (a : I) := P.cell (a.1,secondPos a.2)
  let u z := 24*h*P.dataCost z
  let s (a : I) := 24*h*budget a.1.2
  have hu (z) : 0 ≤ u z := mul_nonneg (by positivity) (P.data_nn z)
  have hj (a : I) (j) : s a ≤ u (P.cell (a.1,j)) := by
    unfold u;rw [Floor.data_here]
    exact mul_le_mul_of_nonneg_left ((budget_le_level _).trans (rating_level _)) (by positivity)
  have ht := listed (e := P.pack) p q Prod.snd
    (fun _ _ hv => Prod.ext (Prod.mk.inj (P.cell_inj hv)).1)
    (fun _ _ hv => Prod.ext (Prod.mk.inj (P.cell_inj hv)).1)
    s u u hu hu (fun a => hj a _) (fun a => hj a _) (fun a => rule h l a.1 a.2)
    (fun a => Supply.pair (e := P.pack) _ _ (rule_acts _ _ _ _) (monitor_h _ _)
      (hp.rule _ _) (rule_bound hh hn _ _ _))
  rw [Fintype.sum_prod_type] at ht
  refine ht.mono fun z => ?_
  rw [check_card];unfold u;exact le_of_eq (by ring)

theorem ratio_le (m n : ℕ) : ratio m n ≤ amount n :=
  div_le_self (amount_pos _).le (one_le_pow₀ (by norm_num))

theorem inputs (hp : Adjacent P) (ht : amount n ≤ t) (hn : 2^m ≤ n+1) :
    Supply P.pack (∑ a : Address R m,entrance n l a)
      (fun z => 2*P.dataCost z + 2*t*P.leadCost z) := by
  have ht' := (amount_pos _).trans_le ht
  refine serial (e := P.pack) (fun a => P.cell (startAt n a)) (fun a => P.lead (a,0))
    (fun _ _ h => leaf_inject (Prod.mk.inj (P.cell_inj h)).1)
    (fun _ _ h => (Prod.mk.inj (P.lead_inj h)).1)
    (2*ratio m n) (fun z => 2*P.dataCost z) (fun z => 2*t*P.leadCost z)
    (fun z => mul_nonneg (by norm_num) (P.data_nn _)) (fun z => mul_nonneg (by positivity) (P.lead_nn _))
    (fun a => ?_) (fun a => ?_) (entrance n l) (fun a => ?_)
  · dsimp only;rw [Floor.data_here,leaf_rating]
  · dsimp only;rw [Floor.lead_here,mul_one];exact mul_le_mul_of_nonneg_left ((ratio_le _ _).trans ht) (by norm_num)
  exact Supply.pair (e := P.pack) _ _ (entrance_acts _ _) (entrance_h _ _ _)
    (hp.contact a) (entrance_norm hn _ _)

theorem rails_supply (hp : Adjacent P) (ht : 1 ≤ t) :
    Supply P.pack (∑ a : Address R m,∑ i : Fin l,rails n t a i)
      (fun z => t*P.leadCost z) := by
  let I := Address R m × Fin l
  let p (a : I) := P.lead (a.1,a.2.castSucc)
  let q (a : I) := P.lead (a.1,a.2.succ)
  let v z := t/2*P.leadCost z
  have ht' : 0 ≤ t := by linarith
  have hv (z) : 0 ≤ v z := mul_nonneg (by positivity) (P.lead_nn z)
  have he (i) : t/2 ≤ v (P.lead i) := by unfold v;rw [Floor.lead_here,mul_one]
  have hk : Function.Injective p := by
    intro a b h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (P.lead_inj h)
    exact Prod.ext h₁ (Fin.castSucc_injective _ h₂)
  have hm : Function.Injective q := by
    intro a b h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (P.lead_inj h)
    exact Prod.ext h₁ (Fin.succ_inj.mp h₂)
  have hu := serial (e := P.pack) p q hk hm (t/2) v v hv hv (fun a => he _) (fun a => he _)
    (fun a => rails n t a.1 a.2) (fun a => Supply.pair (e := P.pack) _ _ (P.rest_here _ _ _)
      (embed_hermitian (panel n a.1 l) (rest_h _ _)) (hp.path _ _)
      ((embed_norm _ _).trans (rest_bound ht _)))
  rw [Fintype.sum_prod_type] at hu
  refine hu.mono fun z => ?_
  unfold v;exact le_of_eq (by ring)

theorem supplied (hp : Adjacent P) {T q : ℝ} (hq : |q| ≤ 1)
    (hT : 1 ≤ T) (hh : 0 ≤ h) (hhT : h ≤ T)
    (hn : 2^m ≤ n+1) (ht : amount n ≤ t) :
    Supply P.pack (main R m n l T h t hq) (P.price T t) := by
  have he := ((solid hq hp hT).add (checks hp hh hn)).add
    ((inputs hp ht hn).add (rails_supply hp ((one_amount _).trans ht)))
  apply he.mono
  intro z
  have h₁ : 96*(m+1:ℝ)*h+2 ≤ 200*(m+1:ℝ)*T := by
    nlinarith [mul_le_mul_of_nonneg_left hhT (by positivity : 0 ≤ (m+1:ℝ))]
  unfold Floor.price
  linarith [mul_le_mul_of_nonneg_right h₁ (P.data_nn z)]

def board (hp : Adjacent P) {T q : ℝ} (hq : |q| ≤ 1)
    (hT : 1 ≤ T) (hh : 0 ≤ h) (hhT : h ≤ T)
    (hn : 2^m ≤ n+1) (ht : amount n ≤ t) :
    Board P.pack ((Device.bank R m l t).virtual hq n h T)
      (fun w : Weak R m => P.cell (entryPoint n w))
      (fun w : Weak R m => P.cell (exitPoint n w)) (P.price T t)
      (fun w => Floor.mulRate m T * traffic n w) where
  base := main R m n l T h t hq
  direct := supplied hp hq hT hh hhT hn ht
  term := wireEdge hq T n l
  total := full hq _ _ _ _ _ _ _
  distinct w h := bridge_ne (arc n w).1 (arc n w).2 (P.cell_inj h)
  adjoint w := chunk_star _ _ _ _ _
  support w := chunk_acts hq T P _ _
  bound w := by
    apply (chunk_norm hq T hT _ _ _).trans
    change 100*(m+1:ℝ)*T*traffic n w ≤ 2000*(m+1:ℝ)*T*traffic n w
    have h₁ : 0 ≤ T := by linarith
    have h₂ : 0 ≤ traffic n w := quota_ge (amount_pos n).le _
    gcongr;norm_num


end JointAreaLaws.Router
