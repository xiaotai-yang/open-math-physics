import ThermalSeparability.Separable.Transport
import ThermalSeparability.Signals.Lattice

/-! A single experiment for both gaps. Reset the left end twice and
the right end once. Retain the mirror of the first left reset, the
physical index of the second, and the old index on the right. -/
noncomputable section
namespace ThermalSeparability.Signals
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Columns Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {A B C X Y : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq X] [DecidableEq Y]

variable {ρ : State X} {j : Op A →⋆ₐ[ℂ] Op X} {k : Op C →⋆ₐ[ℂ] Op X} {ε δ : ℝ}

/-- Matrix elements of the canonical state on A, its mirror, and C. -/
def Reference (ρ : State X) (j : Op A →⋆ₐ[ℂ] Op X) (k : Op C →⋆ₐ[ℂ] Op X)
    (τ : State ((A × A) × C)) :=
  ∀ (a b u v : A) (c d : C), τ.mat ((a,u),c) ((b,v),d) =
    trace (ρ.eval sqrt * j (Matrix.single u v 1) * ρ.eval sqrt *
      (j (Matrix.single b a 1) * k (Matrix.single d c 1)))

def doubleLabel (A : Type) : ((A × A) × (A × A)) ≃ ((A × A) × (A × A)) where
  toFun x := ((x.2.1,x.1.1),(x.1.2,x.2.2))
  invFun y := ((y.1.2,y.2.1),(y.1.1,y.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def retainPair (σ : State (((A × A) × (A × A)) × (C × C))) :=
  crop σ (doubleLabel A) (Equiv.prodComm C C)

namespace Device
variable (L : Device ρ j ε) (R : Device ρ k δ)

def commuting (k : Op C →⋆ₐ[ℂ] Op X) := ∀ i M, Commute (L.near i) (k M)
def separate := ∀ i u, Commute (L.near i) (R.near u)

def ideal := rl (lr L.near L.actual) R.near
def devices := lr (lr L.near L.near) R.near

theorem ideal_iso : Iso (L.ideal R) :=
  (L.localIso.lr L.iso).rl R.localIso

theorem devices_iso : Iso (L.devices R) :=
  (L.localIso.lr L.localIso).lr R.localIso

theorem ideal_entry (a b u v i r : A) (c d : C) :
    ∑ s, record ρ (L.ideal R) (((i,a),(u,r)),(s,c)) (((i,b),(v,r)),(s,d)) =
      trace (L.actual (u,r) * ρ.mat * (L.actual (v,r))ᴴ *
        ((L.near (i,b))ᴴ * k (Matrix.single d c 1) * L.near (i,a))) := by
  let G := L.near (i,a)*L.actual (u,r)
  let H := L.near (i,b)*L.actual (v,r)
  have step (s : C) : record ρ (L.ideal R) (((i,a),(u,r)),(s,c)) (((i,b),(v,r)),(s,d)) =
      trace (ρ.mat * (Hᴴ * ((R.near (s,d))ᴴ * R.near (s,c)) * G)) := by
    rw [record_entry,State.mean]
    simp only [ideal,rl,lr,G,H,conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [step]
  rw [← trace_sum,← Matrix.mul_sum,← Matrix.sum_mul,← Matrix.mul_sum,R.emits]
  unfold G H
  simp only [conjTranspose_mul,Matrix.mul_assoc]
  conv_lhs =>
    rw [trace_mul_comm ρ.mat]
    simp only [Matrix.mul_assoc]
  conv_rhs =>
    rw [trace_mul_comm (L.actual _)]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm ρ.mat]
    simp only [Matrix.mul_assoc]

theorem ideal_projects (comm : L.commuting (k:=k)) {τ : State ((A × A) × C)}
    (hτ : Reference ρ j k τ) :
    (retainPair (labelState ρ (L.ideal_iso R))).mat = τ.mat := by
  ext ⟨⟨a,u⟩,c⟩ ⟨⟨b,v⟩,d⟩ : 1
  rw [retainPair,crop_entry,label_mat,hτ]
  change (∑ p : A × A, ∑ s, record ρ (L.ideal R)
    (((p.1,a),(u,p.2)),(s,c)) (((p.1,b),(v,p.2)),(s,d))) = _
  simp_rw [ideal_entry,Fintype.sum_prod_type]
  rw [sum_comm]
  have e (i : A) : (L.near (i,b))ᴴ * k (Matrix.single d c 1) * L.near (i,a) =
      (L.near (i,b))ᴴ * L.near (i,a) * k (Matrix.single d c 1) := by
    rw [Matrix.mul_assoc,←(comm _ _).eq,←Matrix.mul_assoc]
  simp_rw [e,←trace_sum,←Matrix.mul_sum,←Matrix.sum_mul,L.emits b a]
  rw [L.creates]

theorem device_error (h : L.separate R) :
    Columns.size ρ (L.devices R - L.ideal R) ≤ ε := by
  have g : ∀ i j, Commute (lr L.near L.near i) (R.near j) :=
    fun i j => (h i.1 j).mul_left (h i.2 j)
  rw [devices,ideal,order_free g,replace_first ρ R.localIso,
    show lr L.near L.near - lr L.near L.actual = lr L.near (L.near-L.actual) by
      funext i;rw [Pi.sub_apply,lr,lr,lr,Pi.sub_apply,Matrix.mul_sub],
    iso_change L.localIso,flip_size]
  exact L.error

theorem projects (h : L.separate R) (comm : L.commuting (k:=k))
    {τ : State ((A × A) × C)} (hτ : Reference ρ j k τ) :
    dist₁ τ (retainPair (labelState ρ (L.devices_iso R))) ≤ 2*ε := by
  have e := dist₁.crop_le (labelState ρ (L.devices_iso R))
    (labelState ρ (L.ideal_iso R)) (doubleLabel A) (Equiv.prodComm C C)
  have g := L.ideal_projects R comm hτ
  rw [dist₁.symm,dist₁,←g]
  exact e.trans (((L.devices_iso R).near (L.ideal_iso R) _).trans
    (mul_le_mul_of_nonneg_left (L.device_error R h) (by norm_num)))

end Device
end ThermalSeparability.Signals
