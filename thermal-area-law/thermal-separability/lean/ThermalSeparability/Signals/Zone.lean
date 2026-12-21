import ThermalSeparability.Signals.Exchange

/-! A strip of length at least 4m. The exterior operations are
supported before cut m and after cut 3m. The physical memory is
split at cut 2m. -/
noncomputable section
namespace ThermalSeparability.Signals
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Columns Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d R l p r : ℕ} {Λ : Box D d} {A C Z : Λ.Region} {b ε : ℝ}
  {ρ : State Λ.Config}

open Strip
variable {q B K T : ℝ} {m : ℕ} (P : Strip Λ A C l p)

def between {i j n : ℕ} (hi : i+n ≤ j) (hj : j ≤ l) :
    Strip Λ (P.front i) (P.front j)ᶜ n p where
  level x := P.level x - i
  lip x y := by have := P.lip x y;omega
  start x hx := Nat.sub_eq_zero_of_le (P.mem_front.mp hx)
  stop y hy := by simp only [mem_compl,mem_front] at hy;omega
  width k hk hv := by
    apply le_trans _ (P.width (i+k) (by omega) (by omega))
    apply card_le_card
    intro x hx
    simp only [mem_filter,mem_univ,true_and] at hx ⊢
    omega

theorem gap_start (ha : A.Nonempty) (hc : C.Nonempty) (hm : m ≤ l) :
    ∃ r, Λ.Gap (P.front m)ᶜ A r ∧ m ≤ r := by
  obtain ⟨r,g⟩ := Canonical.gap_exists (hc.mono (P.end_outside hm)) ha
  refine ⟨r,g,?_⟩
  obtain ⟨x,hx,y,hy,e⟩ := g.1
  have h := P.lip x y
  rw [P.start _ hy] at h
  simp only [mem_compl,mem_front] at hx
  omega

theorem inside_left (m : ℕ) : P.front m ⊆ P.front (2*m) :=
  P.front_mono (by omega)

theorem inside_right (m : ℕ) : (P.front (3*m))ᶜ ⊆ (P.front (2*m))ᶜ :=
  fun _ h => mem_compl.mpr fun k => mem_compl.mp h (P.front_mono (by omega) k)

theorem across (m : ℕ) : Disjoint (P.front m) (P.front (3*m))ᶜ :=
  disjoint_compl_right.mono (inside_left P m) (inside_right P m)

theorem outside_info (hp : ρ.Faithful) (hb : 1 ≤ b) (hm : b ≤ m) (hl : 4*m ≤ l)
    (h : Canonical.EntropyBound Λ ρ (K*b)) (hK : 0 ≤ K) :
    let e := blocks (inside_left P m) (inside_right P m)
    mutualInfo (ρ.relabel e) - mutualInfo (Recovery.middle (ρ.relabel e)) ≤ 2*K*p := by
  have h₁ : 1 ≤ m := by exact_mod_cast hb.trans hm
  have v : K*b*p/(1+m) ≤ K*p := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (by linarith : b ≤ 1+(m:ℝ)) (by positivity : 0 ≤ K*p)]
  have x := (h _ _ _ _ (between P (i:=m) (j:=2*m) (by omega) (by omega)) h₁).trans v
  have y := (h _ _ _ _ (between P (i:=2*m) (j:=3*m) (by omega) (by omega)) h₁).trans v
  apply (center_loss _ _ hp).trans
  rw [cmi_swap ρ (A:=(P.front (3*m))ᶜ)]
  exact (add_le_add x y).trans_eq (by ring)

def Ready (ρ : State Λ.Config) (m p : ℕ) (ε : ℝ) :=
  ∀ (Z A : Λ.Region) (r : ℕ) (h : Disjoint Z A), Λ.Gap Z A r → m ≤ r →
    Λ.boundary Z ≤ p*3^D → √(kms (ends Λ ρ h)) ≤ ε

structure Zone (H : Λ.Local R b) (m p : ℕ) (q B T K : ℝ) : Prop where
  range : 0 < R
  cold : 1 ≤ b
  space : 64*R ≤ m
  scaled : 8*b ≤ m
  info : Canonical.EntropyBound Λ H.σ (K*b)
  nonneg : 0 ≤ K
  resets : Ready H.σ m p (allowance q B)
  large : 1 ≤ B
  loss : 2*K*p ≤ B
  profile : Analysis.loss*(K*p) ≤ B
  charge : 16*(128*R^2*siteCost D d R*p) ≤ B
  pos : 0 < q
  small : q ≤ 1
  time : 1 ≤ T
  tail : exp (-T) ≤ q
  light : speed D d R * b * (T+1) ≤ (m:ℝ)/R
  distant : reach D R * p * exp (-((m:ℝ)/R/2)) ≤ allowance q B

end ThermalSeparability.Signals
