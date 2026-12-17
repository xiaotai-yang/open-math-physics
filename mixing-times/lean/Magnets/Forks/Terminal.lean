import Magnets.Forks.Cut

/-! # A canonical boundary witness above two separated arms -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Percolation
variable {I Q W U V T : Region d} {F G K L : Finset (Edge d)}
  {p q a b z : ℝ} {n r : ℕ}

namespace Forks
variable {z w : Site d} {P : Region d}

def End (F : Finset (Edge d)) (Q T : Region d) (x : Site d) :=
  x ∈ T ∧ Attaches F Q x

structure Fork (F : Finset (Edge d)) (Q T : Region d) : Prop where
  joins : Joined F Q
  apart : Disjoint T Q
  arms : ∃ x y z, End F Q T x ∧ End F Q T y ∧ End F Q T z ∧
    ¬linked (away F Q) x y ∧ ¬linked (away F Q) x z ∧ ¬linked (away F Q) y z

abbrev rank (x : Site d) := Encodable.encode x

def Least (F : Finset (Edge d)) (Q T : Region d) (z : Site d) :=
  ∀ y ∈ T, linked (away F Q) z y → rank z ≤ rank y

structure Charge (F : Finset (Edge d)) (Q T : Region d) (z : Site d) : Prop where
  fork : Fork F Q T
  tip : End F Q T z
  least : Least F Q T z
  lower : ∃ x y, End F Q T x ∧ End F Q T y ∧ rank x < rank z ∧ rank y < rank z ∧
    ¬linked (away F Q) x y

lemma rep (m : End F Q T x) :
    ∃ z, linked (away F Q) x z ∧ End F Q T z ∧ Least F Q T z := by
  classical
  let s := T.filter (linked (away F Q) x)
  obtain ⟨z,h,l⟩ := exists_min_image s rank ⟨x,mem_filter.mpr ⟨m.1,.refl⟩⟩
  obtain ⟨t,k⟩ := mem_filter.mp h
  obtain ⟨y,q,r⟩ := m.2
  exact ⟨z,k,⟨t,y,q,(linked_mono away_sub (linked_symm k)).trans r⟩,
    fun y j w => l y (mem_filter.mpr ⟨j,k.trans w⟩)⟩

lemma distinct (u : linked (away F Q) x z) (v : linked (away F Q) y w)
    (k : ¬linked (away F Q) x y) :
    ¬linked (away F Q) z w ∧ rank z ≠ rank w := by
  have h : ¬linked (away F Q) z w := fun g => k ((u.trans g).trans (linked_symm v))
  exact ⟨h,fun e => h ((show z = w from Encodable.encode_injective e) ▸ .refl)⟩

lemma Fork.charge (f : Fork F Q T) : ∃ z, Charge F Q T z := by
  obtain ⟨x,y,z,h,k,l,r,s,u⟩ := f.arms
  obtain ⟨a,i,m,q⟩ := rep h
  obtain ⟨b,j,n,w⟩ := rep k
  obtain ⟨c,v,o,e⟩ := rep l
  obtain ⟨ab,p⟩ := distinct i j r
  obtain ⟨ac,t⟩ := distinct i v s
  obtain ⟨bc,g⟩ := distinct j v u
  by_cases d : rank a < rank c ∧ rank b < rank c
  · exact ⟨c,f,o,e,a,b,m,n,d.1,d.2,ab⟩
  by_cases x : rank a < rank b
  · exact ⟨b,f,n,w,a,c,m,o,x,by omega,ac⟩
  exact ⟨a,f,m,q,b,c,n,o,by omega,by omega,bc⟩

end Forks
end Percolation
end Magnets
