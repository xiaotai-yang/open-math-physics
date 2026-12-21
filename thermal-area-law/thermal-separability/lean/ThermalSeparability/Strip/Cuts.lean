import ThermalSeparability.Strip.Copies
import ThermalSeparability.Lattice.Submodular

/-! Choosing the two consecutive lists of cuts and estimating the
starting boundary by the first intermediate level. -/
noncomputable section
namespace ThermalSeparability.Strip
open Matrix Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {D d l p R : ℕ} {Λ : Box D d} {A C Z : Λ.Region} {b : ℝ}
  (P : Strip Λ A C l p)


theorem antitone (ρ : State Λ.Config) : Antitone (P.decline ρ) :=
  fun j _ h => cmi_mono_right ρ (P.disjoint_end j)
    (fun _ hx => mem_compl.mpr fun hi => mem_compl.mp hx (P.front_mono h hi))

theorem front_edge {i : ℕ} (hi : 1 ≤ i) (hl : i ≤ l) :
    Λ.boundary (P.front i) ≤ p * 3^D := by
  apply (edges_le_inner _ _).trans
  refine Nat.mul_le_mul_right _ ((card_le_card ?_).trans (P.width i hi hl))
  intro x hx
  obtain ⟨hx,y,hy,e⟩ := mem_filter.mp hx
  rw [P.mem_front] at hx hy
  have g := P.lip y x
  rw [Λ.distance_symm y x,e] at g
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

theorem back_edge {i : ℕ} (hl : i < l) :
    Λ.boundary (P.front i)ᶜ ≤ p * 3^D := by
  apply (edges_le_inner _ _).trans
  refine Nat.mul_le_mul_right _ ((card_le_card ?_).trans (P.width (i+1) (by omega) hl))
  intro x hx
  obtain ⟨hx,y,hy,e⟩ := mem_filter.mp hx
  simp only [mem_compl,P.mem_front,not_not] at hx hy
  have g := P.lip x y
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

theorem decline_start {M : ℝ} (hm : 0 ≤ M) (h : 1 ≤ l) (ha : A = P.front 0)
    (H : Λ.Local R b) (hb : 1 ≤ b)
    (hM : ∀ S : Λ.Region, Λ.mi H.σ S ≤ M*Λ.boundary S*√b)
    (i : ℕ) : P.decline H.σ i ≤ (M*3^D)*b*p := by
  have eq : Λ.mi H.σ A = Λ.mi H.σ Aᶜ := by rw [Λ.mi_eq,Λ.mi_eq,compl_compl,add_comm]
  apply (Λ.cmi_le_mi _ (P.disjoint_end i)).trans
  rw [eq]
  apply (hM _).trans
  have hc : (Λ.boundary Aᶜ:ℝ) ≤ p*(3:ℝ)^D := by
    conv_lhs => rw [ha]
    exact_mod_cast P.back_edge (i:=0) h
  have he : √b ≤ b := sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hc hm) he (sqrt_nonneg _) (by positivity)).trans_eq
    (by ring)

def shorten {i : ℕ} (hi : i ≤ l) : Strip Λ A C i p where
  level := P.level
  lip := P.lip
  start := P.start
  stop y hy := hi.trans_lt (P.stop y hy)
  width j hj h := P.width j hj (h.trans hi)

def points (a R h : ℕ) := (List.range h).map fun i => a + 4*R*i

theorem points_size (a R h : ℕ) : (points a R h).length = h := by simp [points]

theorem points_space (a R h : ℕ) : Spaced R (points a R h) := by
  rw [Spaced,points,List.pairwise_map]
  apply List.pairwise_lt_range.imp
  intro i j hj
  have k := Nat.mul_le_mul_left (4*R) (show i+1 ≤ j from hj)
  rw [Nat.mul_add,Nat.mul_one] at k
  omega

theorem points_mem {a h i : ℕ} (e : i ∈ points a R h) :
    a ≤ i ∧ i+R ≤ a+4*R*h := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp e
  have k := Nat.mul_le_mul_left (4*R) (show j+1 ≤ h from List.mem_range.mp hj)
  rw [Nat.mul_add,Nat.mul_one] at k
  omega

theorem select {h : ℕ} (ha : 24*R*h ≤ l) :
    ∃ I J : List ℕ, I.length = h ∧ J.length = 2*h ∧
      Spaced R (I++J) ∧ (∀ i ∈ I++J, i+R ≤ l) ∧ (l/2::(I++J)).Pairwise (· ≤ ·) := by
  let V := points (l/2) R (3*h)
  have e : V.length = 3*h := points_size _ _ _
  refine ⟨V.take h,V.drop h,by rw [List.length_take,e];omega,
    by rw [List.length_drop,e];omega,?_⟩
  rw [List.take_append_drop]
  have hv : Spaced R V := points_space _ _ _
  refine ⟨hv,?_,List.pairwise_cons.mpr ⟨fun i hi => (points_mem hi).1,
    hv.imp fun g => (Nat.le_add_right _ _).trans g⟩⟩
  intro i hi
  have hh := (points_mem hi).2
  have hp : 2*(4*R*(3*h)) = 24*R*h := by ring
  omega

end ThermalSeparability.Strip
