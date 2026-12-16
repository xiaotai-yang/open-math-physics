import Gibbs.Idle.Support

/-! # Vectors passing the single-site tests come from the active algebra -/
noncomputable section
open Finset Real MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Idle
open Alignment Purity CompactChange Double CkgGap Layer
variable {d n : ℕ} {H : Sample d} {K : Sample n} {φ : Site d ↪ Site n}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {D : Energy μ} {C P A : Op μ} {W : Op (μ × μ)} {S : State μ}
  {z y : K.sites} {j : Axis} {t : ℝ} {ρ : State (H.Space × κ)} {σ : State κ}
  {R : State (Block K × κ)} {Ξ : ℝ → State (Block K × κ)}
  {Λ : Region n} {x : Λ}
open Rotation
open Register Remote Recovery
variable {I : Region n} {e : I ⊆ K.sites} {V : Op (Block K)} {v : V ∈ unitary _}

lemma injective (D : Energy μ) [Nonempty μ] : Function.Injective (Lift.ket D) := by
  intro X Y e
  have b : X * D.gibbs.eval sqrt = Y * D.gibbs.eval sqrt := by
    ext i j : 1
    exact congrArg (fun x => x (i,j) ()) e
  have a := mul_eq_one_comm.mp (Lift.inverse D)
  rw [←Matrix.mul_one X,←Matrix.mul_one Y,←a,←Matrix.mul_assoc,b,Matrix.mul_assoc]

def All (K : Sample n) (I : Region n) (R : State (Block K × κ)) :=
  ∀ z : K.sites, z.val ∉ I → Pass z R

lemma column (i : I ⊆ K.sites) (l : ∀ z : K.sites, z.val ∉ I → Free K z)
    {v : Ket (Block K)} (b : ∀ z : K.sites, z.val ∉ I → test z * v = v) :
    ∃ A : Op (Bits I), v = Lift.row (localOp i A) * Lift.ket K.energy 1 := by
  obtain ⟨X,rfl⟩ := Lift.onto K.energy v
  have c : Supported I X := by
    intro z g
    have j := (mem_sdiff.mp g).2
    have k := b z j
    rw [project (l z j)] at k
    have p := injective K.energy k
    exact p ▸ twirl_central z X
  obtain ⟨A,rfl⟩ := Central.support c i
  exact ⟨A,by rw [Lift.left,Matrix.mul_one]⟩

lemma vector {P : Op (Block K)} (h : P * (reference K).mat = (reference K).mat) :
    P * Lift.ket K.energy 1 = Lift.ket K.energy 1 := by
  rw [←show _ = (reference K).mat from vec_density K.target] at h
  have b := congrArg (· * vec (K.target.eval sqrt)) h
  dsimp only at b
  rw [Matrix.mul_assoc,Matrix.mul_assoc,unit_star (vec_unit _),Matrix.mul_one] at b
  rw [Lift.ket,Matrix.one_mul]
  exact b


end Gibbs.Idle
