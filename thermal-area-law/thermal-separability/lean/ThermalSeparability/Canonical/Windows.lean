import ThermalSeparability.Canonical.Local

/-! Two spatial scales. The early rotation cuts have fixed spacing.
A second list of k bands is used only to find one small drop. -/
noncomputable section
namespace ThermalSeparability.Canonical
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box JointAreaLaws.Box.Window CkgGap Real Finset
open Columns Locality Strip
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d l p R r : ℕ} {Λ : Box D d} {A C Z : Λ.Region} {b : ℝ}
  (P : Strip Λ A C l p)

def early (R l : ℕ) := points (l/8) R (l/(32*R))
theorem early_size (R l : ℕ) : (early R l).length = l/(32*R) := points_size _ _ _

theorem early_length (hR : 0 < R) (hl : 64*R ≤ l) :
    0 < (early R l).length ∧ l ≤ 64*R*(early R l).length := by
  rw [early_size]
  let n := l/(32*R)
  have hn : 1 ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < 32*R)).mpr (by omega)
  have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < 32*R)).mp (Nat.lt_succ_self n)
  have g := Nat.mul_le_mul_left (32*R) (show n+1 ≤ 2*n by omega)
  rw [Nat.mul_comm (n+1)] at h
  rw [←Nat.mul_assoc,show 32*R*2=64*R by ring] at g
  exact ⟨hn,by change l ≤ 64*R*n;omega⟩

theorem early_mem {i : ℕ} (hi : i ∈ early R l) : l/8 ≤ i ∧ i+R ≤ l/4 := by
  obtain ⟨a,b⟩ := points_mem hi
  have k := Nat.mul_div_le l (32*R)
  have h : 8*(4*R*(l/(32*R))) = 32*R*(l/(32*R)) := by ring
  omega

theorem early_order (R l : ℕ) : (early R l).Pairwise (· ≤ ·) :=
  (points_space (l/8) R (l/(32*R))).imp fun h => (Nat.le_add_right _ _).trans h

def manyCuts (P : Strip Λ A C l p) (R : ℕ) := (early R l).map P.buffers

theorem many_length (R : ℕ) : (manyCuts P R).length = (early R l).length := List.length_map _

theorem many_nested (R : ℕ) : Rotation.nested (manyCuts P R) :=
  List.pairwise_map.mpr ((early_order R l).imp fun h => P.front_before h)

theorem along_bare : P.Along (splitAt Λ A) (fun i => Rotation.bare (Λ.Basis A) (P.buffers i)) where
  inside i X h := (add_range (P.disjoint_end i) X).mpr (by rwa [compl_compl])
  outside i X h := add_outside (P.disjoint_end i) h

theorem early_budget (H : Λ.Local R b) (hb : 0 ≤ b) :
    Powers.Budget ((manyCuts P R).map (Rotation.bare (Λ.Basis A)))
      ((Λ.onCut A H.σ).eval log) (toll D d R p (manyCuts P R).length b) := by
  have k : Spaced R (early R l) := points_space _ _ _
  have e := (along_bare P).thermal k (fun _ hi => (early_mem hi).2.trans (Nat.div_le_self _ _)) H hb
  rw [many_length,manyCuts,List.map_map,Box.onCut,State.relabel_eval]
  exact e

theorem drop {k : ℕ} (hk : 0 < k) (f : ℕ → ℝ) {B : ℝ} (h0 : f 0 ≤ B) (hn : 0 ≤ f k) :
    ∃ i < k, f i - f (i+1) ≤ B/k := by
  by_contra! h
  have e := sum_lt_sum_of_nonempty (s:=range k) (f:=fun _ => B/k)
    (g:=fun i => f i-f (i+1)) (nonempty_range_iff.mpr hk.ne')
    (fun i hi => h i (mem_range.mp hi))
  rw [sum_const,Finset.card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (k:ℝ)≠0),
    sum_range_sub'] at e
  linarith

theorem bands {k : ℕ} (hk : 0 < k) (hl : 16*k ≤ l)
    (f : ℕ → ℝ) {B : ℝ} (h0 : f (l/3) ≤ B) (hn : ∀ j, 0 ≤ f j) :
    ∃ i j, l/3 ≤ i ∧ i < j ∧ j ≤ l/2 ∧ l ≤ 16*k*(j-i) ∧ f i - f j ≤ B/k := by
  let m := l/(8*k)
  have he : 1 ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < 8*k)).mpr (by omega)
  have hm : l ≤ 16*k*m := by
    have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < 8*k)).mp (Nat.lt_succ_self m)
    have g := Nat.mul_le_mul_left (8*k) (show m+1 ≤ 2*m by omega)
    rw [←Nat.mul_assoc,show 8*k*2=16*k by ring] at g
    rw [Nat.mul_comm (m+1)] at h
    omega
  obtain ⟨n,lt,small⟩ := drop hk (fun n => f (l/3+n*m)) (by simpa) (hn _)
  refine ⟨l/3+n*m,l/3+(n+1)*m,Nat.le_add_right _ _,?_,?_,?_,small⟩
  · rw [Nat.add_mul,Nat.one_mul];omega
  · have k₀ := Nat.mul_le_mul_right m (show n+1 ≤ k from lt)
    have b : 8*k*m ≤ l := Nat.mul_div_le l (8*k)
    rw [Nat.mul_assoc] at b
    omega
  · rw [Nat.add_sub_add_left,Nat.add_mul,Nat.one_mul,Nat.add_sub_cancel_left]
    exact hm

theorem gap_front {i j : ℕ} (ha : A.Nonempty) (hc : C.Nonempty) (hj : j ≤ l) :
    ∃ r, Λ.Gap (P.front i) (P.front j)ᶜ r ∧ j-i ≤ r := by
  obtain ⟨r,g⟩ := gap_exists (ha.mono (P.front_start i)) (hc.mono (P.end_outside hj))
  refine ⟨r,g,?_⟩
  obtain ⟨x,hx,y,hy,e⟩ := g.1
  simp only [mem_compl,mem_front] at hx hy
  have v := P.lip y x
  rw [Λ.distance_symm] at v
  omega

theorem gap_end {i : ℕ} (ha : A.Nonempty) (hc : C.Nonempty) :
    ∃ r, Λ.Gap (P.front i) C r ∧ l-i ≤ r := by
  obtain ⟨r,g⟩ := gap_exists (ha.mono (P.front_start i)) hc
  refine ⟨r,g,?_⟩
  obtain ⟨x,hx,y,hy,e⟩ := g.1
  rw [mem_front] at hx
  have v := P.lip y x
  rw [Λ.distance_symm] at v
  have w := P.stop y hy
  omega

end ThermalSeparability.Canonical
