import Magnets.Tiny.Tetra
import Magnets.Tiny.Action
import Magnets.Dress.Result

/-! # Spectrum of the four-spin cell -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}

open Purity Double


def coreP : Op Four := (1/6:ℂ) • mat p6
def coreQ : Op Four := (1/12:ℂ) • mat q12
def coreD : Op Four := (1/4:ℂ) • mat d4
def coreC : Op Four := (1/2:ℂ) • mat c2
def coreZ : Op Four := (1/6:ℂ) • mat r6

lemma projP : Projection coreP := by
  constructor
  · rw [IsHermitian,coreP,conjTranspose_smul,←mat_adj,p6_adj];simp
  rw [coreP,Matrix.smul_mul,Matrix.mul_smul,←mat_mul,p6_sq,mat_times]
  norm_num
  module

lemma projQ : Projection coreQ := by
  constructor
  · rw [IsHermitian,coreQ,conjTranspose_smul,←mat_adj,q12_adj];simp
  rw [coreQ,Matrix.smul_mul,Matrix.mul_smul,←mat_mul,q12_sq,mat_times]
  norm_num
  module

lemma spectral : coreD = 1 - coreP + (2:ℂ) • coreQ := by
  have h := congrArg mat d4_parts
  simp only [mat_times,mat_plus,mat_sub,mat_id] at h
  norm_num at h
  rw [coreD,coreP,coreQ]
  linear_combination (norm := module) (1/12:ℂ) • h

lemma kill : coreD * coreP = 0 := by
  have p : coreQ * coreP = 0 := by
    rw [coreQ,coreP,Matrix.smul_mul,Matrix.mul_smul,←mat_mul,perp,mat_zero,smul_zero,smul_zero]
  rw [spectral,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,projP.sq,sub_self,
    Matrix.smul_mul,p,smul_zero,add_zero]

lemma core_gap : Gap coreD coreP 1 := by
  have v : ((2:ℂ) • coreQ).PosSemidef := projQ.pos.smul (by norm_num)
  rw [spectral]
  exact ⟨projP.other.pos.add v, projP, zero_lt_one, by simpa using v⟩

lemma core_ne : coreP ≠ 0 := by
  have e : p6 ((false,true),(false,true)) ((false,true),(false,true)) = 2 := by decide +kernel
  intro p
  have h := congrArg (fun A : Op Four => A ((false,true),(false,true)) ((false,true),(false,true))) p
  norm_num [coreP,entry,e] at h

end Chiral.Tiny
end Magnets
