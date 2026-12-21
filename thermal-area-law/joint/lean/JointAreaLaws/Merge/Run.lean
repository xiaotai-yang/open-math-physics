import JointAreaLaws.Merge.Solve

/-! Calibration for a power-of-two number of physical groups. A single machine for the entire family produces the optimized fields from the raw records. -/
noncomputable section
namespace JointAreaLaws.Merge
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Rates Engine Walk Code Segment
variable {I J A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Format B]
    {X Y : I → Type} {C : Context I} {L : ℕ} {S : Board C L A X B}
    {i : I} {m n : ℕ} {W : S.Requests}
open Kernel
namespace Route
variable (D : Route S Y) {N : I → ℕ} {T : Tape I}

theorem run (ht : Supply C T) (h : S.Reader W)
    (hN : Small C.r N) (hc : Calc C N) (hn : ∀ i,fits S i (N i))
    (hl : Linear T.r T.n fun i => ticks (N i))
    (x : ∀ i,Fin (ticks (N i)) → Y i)
    (hx : Reads T fun i => List.ofFn (fun j => D.raw i (x i j))) :
    ∃ v : ∀ i,S.State i (ticks (N i)),
      (∀ i,(D.interval i (x i) (ticks_pos _) (hn i)).calibrated (v i)) ∧
      Reads T fun i => (D.interval i (x i) (ticks_pos _) (hn i)).string (v i) := by
  let y i := (flat (Y i) (N i)).symm (x i)
  have hh := (D.rules h hn hN).run ht hc hl y
    (hx.congr (fun i => by simp only [y,Equiv.apply_symm_apply]))
  exact ⟨fun i => D.solve h i _ (y i) (hn i),fun _ => D.root h _ _ _ _,
    hh.congr fun i => by rw [D.encoded];simp only [result,y,Equiv.apply_symm_apply]⟩

theorem calibrate (ht : Supply C T) (hg : S.Readable) (hs : S.Strong)
    (hN : Small C.r N) (hc : Calc C N) (hn : ∀ i,fits S i (N i))
    (hl : Linear T.r T.n fun i => ticks (N i))
    (x : ∀ i,Fin (ticks (N i)) → Y i)
    (hx : Reads T fun i => List.ofFn (fun j => D.raw i (x i j))) :
    ∃ v : ∀ i,S.State i (ticks (N i)),
      (∀ i,(S.a i).Calibrated (D.system i (x i)) (S.b i) (S.fields (v i))) ∧
      Reads T fun i => D.array i (x i) (v i) true := by
  obtain ⟨W,h⟩ := hs.evaluator hg
  obtain ⟨v,hv,hr⟩ := D.run ht h hN hc hn hl x hx
  refine ⟨v,?_,?_⟩
  · intro i
    have ht := (D.interval i (x i) (ticks_pos _) (hn i)).conclusion (hv i)
    exact ht
  apply hr.congr
  exact fun i => D.encoded (hm := ticks_pos _) (hn := hn i) (x i) (v i)

end Route


end JointAreaLaws.Merge
