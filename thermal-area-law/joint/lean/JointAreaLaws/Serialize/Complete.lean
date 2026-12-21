import JointAreaLaws.Serialize.Programs

/-! Assembling the exact two external formats. The bound for two output trains is on the sum of their bond dimensions, so the same exponent controls each of them. -/
noncomputable section
namespace JointAreaLaws.Serialize
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine Wiring CkgGap Ribbon Unroll
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}

def heatGoal (M : Mode) (d R : ℕ) : Code.Request (Job M d R 0) where
  result j := Train j.Λ × ℚ
  encode _ z := z.1.bits ++ rat z.2
  price _ z := z.1.bond
  valid j z := matHsNorm (z.1.amplitude-j.H.root) ≤ j.ε/64 ∧
    |(z.2:ℝ)-log j.H.E.Z| ≤ j.ε

def probeGoal (M : Mode) (d R t : ℕ) : Code.Request (Job M d R t) where
  result j := Train j.Λ × Train j.Λ × Gaussian × Gaussian
  encode _ z := z.1.bits ++ z.2.1.bits ++ gaussian z.2.2.1 ++ gaussian z.2.2.2
  price _ z := z.1.bond+z.2.1.bond
  valid j z := matHsNorm (z.1.amplitude-j.H.staticWord j.left.V) ≤ j.ε ∧
    matHsNorm (z.2.1.amplitude-j.H.probeWord j.s j.right.V) ≤ j.ε ∧
    ‖value z.2.2.1-j.H.otoc j.s j.left.V j.right.V‖ ≤ j.ε ∧
    ‖value z.2.2.2-j.H.twoPoint j.s j.left.V j.right.V‖ ≤ j.ε

theorem heat_pass (hf : M.fast = true) (hm : Packing.Suitable M d R 0) :
    (heatGoal M d R).run (heatTape id) := by
  have h := setup_basic (id : Job M d R 0 → _) hf
  apply h.run hm (heatGoal M d R)
  intro J g X B _ K _ _ U s V a H
  obtain ⟨z,q,hz,hq,he⟩ := Normalize.parameters H
  obtain ⟨L,hL,hb,hl⟩ := heat H hq (fun i => (he i).2)
  have hh := hL.append (Emits.single U.setup.context hz)
  exact ⟨fun i => (L i,z i),hh.write,hb,fun i => ⟨hl i,(he i).1⟩⟩

theorem probe_pass (hm : Packing.Suitable M d R t) :
    (probeGoal M d R t).run (Input.raw id) := by
  obtain ⟨h,hp⟩ := setup_complete (id : Job M d R t → _)
  apply h.run hm (probeGoal M d R t)
  intro J g X B _ K _ _ U s V a H
  have hv := hp.lift (Extension.pull _ g)
  obtain ⟨_,q,_,hq,he⟩ := Normalize.parameters H
  obtain ⟨L,hL,hl,hx⟩ := first H hv hq (fun i => (he i).2)
  obtain ⟨N,hN,hn,hy⟩ := second H hv hq (fun i => (he i).2)
  obtain ⟨u,hu,ho⟩ := H.otoc hv
  obtain ⟨v,hw,ht⟩ := H.twoPoint hv
  have hh := ((hL.append hN).append (Emits.single U.setup.context hu)).append
    (Emits.single U.setup.context hw)
  exact ⟨fun i => (L i,N i,u i,v i),hh.write,hl.add hn,fun i => ⟨hx i,hy i,ho i,ht i⟩⟩

theorem heat_all (hf : M.fast = true) (hm : Packing.Suitable M d R 0) :
    Input.Heat M d R := by
  obtain ⟨z,hz,hs,he⟩ := heat_pass hf hm
  exact ⟨fun i => (z i).1,fun i => (z i).2,hz,hs,he⟩

theorem probes_all (hm : Packing.Suitable M d R t) : Input.Probes M d R t := by
  obtain ⟨z,hz,hs,he⟩ := probe_pass hm
  exact ⟨fun i => (z i).1,fun i => (z i).2.1,fun i => (z i).2.2.1,
    fun i => (z i).2.2.2,hz,hs.mono (fun _ => Nat.le_add_right _ _),
    hs.mono (fun _ => Nat.le_add_left _ _),he⟩


end JointAreaLaws.Serialize
