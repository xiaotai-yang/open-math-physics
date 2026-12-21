import JointAreaLaws.Scan.Pass

/-! Dimension certificate for the incremental scan. Every subsequence of accepted columns from a single sheet produces a triangular test minor. -/
noncomputable section
namespace JointAreaLaws.Scan
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Kernel Wire

variable {A B J : Type} [Fintype A] [Fintype B] [DecidableEq B] [DecidableEq J]
    {r : ℕ} {δ : ℝ}

def columns (M : J → Matrix A B ℂ) (p : J × B) : A → ℂ := (M p.1).col p.2

theorem triangular (M : Matrix A B ℂ) (t : Fin r → A → ℂ) (b : Fin r → B)
    (ht : ∀ i,len (t i) = 1) (h : ∀ i j,i < j → pair (t i) (M.col (b j)) = 0)
    (hd : 0 < δ) (hg : ∀ i,δ ≤ ‖pair (t i) (M.col (b i))‖)
    (hm : Thin M r (δ/2)) (hr : 0 < r) : False := by
  let U : Matrix A (Fin r) ℂ := Matrix.of fun a i => t i a
  let V : Matrix B (Fin r) ℂ := Matrix.of fun a i => (Pi.single (b i) (1:ℂ) : B → ℂ) a
  have hu : Vectors U := fun i => (ht i).le
  have hv : Vectors V := by
    intro i
    change len (Pi.single (b i) (1:ℂ) : B → ℂ) ≤ 1
    apply le_of_sq_le_sq _ zero_le_one
    simp [len_sq,mass,Pi.single_apply,apply_ite norm]
  have he (i j) : (Uᴴ*M*V) i j = pair (t i) (M.col (b j)) := by
    rw [Matrix.mul_assoc]
    have hh : (M*V).col j = M.col (b j) := mulVec_single_one M _
    change pair (t i) ((M*V).col j) = _
    rw [hh]
  have hz : (Uᴴ*M*V).BlockTriangular OrderDual.toDual :=
    fun i j hij => (he i j).trans (h i j hij)
  have hh := hm (Fin r) (Fintype.card_fin _) U V hu hv
  rw [det_of_lowerTriangular _ hz,norm_prod] at hh
  have hs : δ^r ≤ (δ/2)^r := by
    apply le_trans _ hh
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod (s := univ) (f := fun _ => δ) (g := fun i => ‖(Uᴴ*M*V) i i‖)
        (fun _ _ => hd.le) (fun i _ => by dsimp only;rw [he];apply hg)
  exact (not_lt_of_ge hs) (pow_lt_pow_left₀ (by linarith) (by positivity) hr.ne')

def group (L : Log (J × B) A) (j : J) :=
  L.filter fun p => decide (p.1.1 = j)

variable [DecidableEq A] {M : J → Matrix A B ℂ} {L : Log (J × B) A}

theorem Record.fiber (h : Record (columns M) δ L) (hd : 0 < δ)
    (hr : 0 < r) (j : J) (hm : Thin (M j) r (δ/2)) :
    (group L j).length < r := by
  by_contra! he
  let f (i : Fin r) := (group L j).get (i.castLE he)
  have hf (i) : f i ∈ L ∧ (f i).1.1 = j := by
    have hh := (List.mem_filter.mp (show f i ∈ L.filter (fun p => decide (p.1.1 = j))
      from List.get_mem (group L j) _))
    exact ⟨hh.1,of_decide_eq_true hh.2⟩
  have hp (i j : Fin r) (hij : i < j) : pair (f i).2 (columns M (f j).1) = 0 :=
    List.pairwise_iff_get.mp (h.order.filter _) _ _ ((Fin.castLE_lt_castLE_iff he).mpr hij)
  apply triangular (M j) (fun i => (f i).2) (fun i => (f i).1.2)
    (fun i => h.unit _ (hf i).1) ?_ hd ?_ hm hr
  · intro i l hil
    have hu := hp i l hil
    rwa [columns,(hf l).2] at hu
  intro i
  have hu := h.strong _ (hf i).1
  rwa [columns,(hf i).2] at hu

variable [Fintype J]

omit [Fintype A] [Fintype B] [DecidableEq B] [DecidableEq A] in
theorem split_count (L : Log (J × B) A) : L.length = ∑ j,(group L j).length := by
  induction L with
  | nil => simp [group]
  | cons p L ih =>
    have he (j) : (group (p::L) j).length = (group L j).length + if p.1.1 = j then 1 else 0 := by
      by_cases h : p.1.1 = j <;> simp [group,h]
    simp only [he,sum_add_distrib,sum_ite_eq,mem_univ,if_true,List.length_cons,← ih]

theorem Record.bound (h : Record (columns M) δ L) (hd : 0 < δ)
    (hr : 0 < r) (hm : ∀ j,Thin (M j) r (δ/2)) :
    L.length ≤ Fintype.card J * (r-1) := by
  rw [split_count]
  exact (sum_le_sum (g := fun _ => r-1) fun j _ => Nat.le_sub_one_of_lt
    (h.fiber hd hr j (hm j))).trans_eq (by simp)


end JointAreaLaws.Scan
