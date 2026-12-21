import JointAreaLaws.Propagation

/-! A comparison argument on the set of all finite path bounds. This
avoids differentiating a supremum over paths. -/
noncomputable section
namespace JointAreaLaws.Box.Window
open Matrix Gibbs Real CkgGap Finset
open scoped Matrix.Norms.L2Operator

theorem bootstrap {P : ℝ → Prop} {a ε : ℝ} (hp : ∃ t, a ≤ t ∧ P t)
    (hc : IsClosed {t | P t}) (he : 0 < ε) (he' : ε ≤ 1)
    (improve : ∀ t, a ≤ t → P t → P (t - ε*(t-a))) : P a := by
  let S := {t | a ≤ t ∧ P t}
  have hs : S.Nonempty := hp
  have hb : BddBelow S := ⟨a,fun _ h => h.1⟩
  have hcl : IsClosed S := isClosed_Ici.inter hc
  obtain ⟨h₁,h₂⟩ := hcl.csInf_mem hs hb
  have h₃ : sInf S ≤ sInf S - ε*(sInf S-a) := csInf_le hb
    (show _ ∈ S from ⟨by nlinarith,improve _ h₁ h₂⟩)
  have e : sInf S = a := by nlinarith
  rwa [e] at h₂

variable {D d R : ℕ} {b : ℝ} {Λ : Box D d} {W : Λ.Window R b}
  {f : TestFn Λ} {T H F y v : ℝ} {w : Λ.Point → ℝ}

theorem spread_improve (hw : W.Weight w y) (hb : 0 < b)
    (hv : v = 2*localCost D d R*y*b) (uf : W.Uniform f T F) (hF : 0 ≤ F)
    (hh : 0 ≤ H) (sp : W.Spread f T w (fun t => H*exp (v*t))) :
    W.Spread f T w (fun t => (H+F)/2 * (exp (v*t)-1)) := by
  have hc := localCost_pos D R Λ.size_pos
  have hy := zero_le_one.trans hw.ge
  have hv' : 0 ≤ v := by rw [hv]; positivity
  intro p s L V M i U l path ht m hi hu
  induction path generalizing p L M U with
  | start => simp [bracket]
  | @kickA s V j Q path hq hj ih =>
    have hne : i ≠ j := by rintro rfl; exact Finset.mem_compl.mp hi hj
    have he : bracket U (Q * V) = Q * bracket U V := by
      rw [bracket,bracket,← Matrix.mul_assoc,hu.localOp.comm_singleton hq.localOp
        (by simpa using hne),Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_assoc]
    rw [he,← Matrix.mul_assoc L Q]
    exact ih (l.kick hq) ht m hu
  | @kickBC s V j Q path hq hj ih =>
    have he : L * bracket U (Q*V*Qᴴ) * M =
        L*Q * bracket (Qᴴ*U*Q) V * (Qᴴ*M) := by
      simp only [bracket,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,
        ← Matrix.mul_assoc Q Qᴴ,hq.right_inv,one_mul]
    rw [he]
    exact ih (l.kick hq) ht ((Post.kick hq.adjoint hj).mul m) (hu.rotate hq)
  | @run s V path h hh' ih =>
    let B := fun t : ℝ => (H+F)/2 * (exp (v*(s+t))-1) * w i
    let D' := fun t : ℝ => (H+F)/2 * (exp (v*(s+t))*v) * w i
    have db (t : ℝ) : HasDerivAt B (D' t) t := by
      have h₁ := (((hasDerivAt_id' t).const_add s).const_mul v).exp
      simpa only [mul_one] using ((h₁.sub_const 1).const_mul ((H+F)/2)).mul_const (w i)
    have he := compare hh' (W.comm_deriv f L M U V h) db
    have h0 : ‖f (L*flow W.K (h-0)*bracket U (W.advance V 0)*(flow W.T (0-h)*M))‖ ≤ B 0 := by
      unfold B
      rw [sub_zero,zero_sub,advance_zero,add_zero]
      exact ih (l.run h hh') (by linarith) ((Post.flow W _).mul m) hu
    have hder (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ h) :
        ‖f (L*flow W.K (h-t)*(bracket U W.K * W.advance V t -
          W.advance V t * bracket U W.T)*(flow W.T (t-h)*M))‖ ≤ D' t := by
      have e := propagate hw uf sp (l.run (h-t) (sub_nonneg.mpr ht1))
        (path.run t ht0) (by linarith) ((Post.flow W (t-h)).mul m) hi hu hF (by positivity)
      apply e.trans
      have hx : 1 ≤ exp (v*(s+t)) := one_le_exp_iff.mpr
        (mul_nonneg hv' (add_nonneg path.nonneg ht0))
      have hle : F + H*exp (v*(s+t)) ≤ (H+F)*exp (v*(s+t)) := by nlinarith
      unfold D'
      calc
        _ ≤ (H+F)*exp (v*(s+t))*localCost D d R*y*w i*b := by
          have := hw.pos i
          gcongr
        _ = _ := by rw [hv]; ring
    have endpt := he h0 hder
    simpa only [sub_self,flow_zero,mul_one,one_mul,B,advance] using endpt

theorem spread_closed (W : Λ.Window R b) (f : TestFn Λ) (T : ℝ) (w : Λ.Point → ℝ)
    (v : ℝ) : IsClosed {H : ℝ | W.Spread f T w (fun s => H*exp (v*s))} := by
  apply isClosed_of_closure_subset
  intro H h p s L V M i U l path ht m hi hu
  exact closure_minimal (s := {H : ℝ | W.Spread f T w (fun s => H*exp (v*s))})
    (t := {c : ℝ | ‖f (L * bracket U V * M)‖ ≤ c * exp (v*s) * w i})
    (fun c hc => hc l path ht m hi hu) (isClosed_le continuous_const (by fun_prop)) h

theorem spread_sharp (hw : W.Weight w y) (hb : 0 < b)
    (hv : v = 2*localCost D d R*y*b) (uf : W.Uniform f T F) (hF : 0 ≤ F) :
    W.Spread f T w (fun t => F * (exp (v*t)-1)) := by
  have hc := localCost_pos D R Λ.size_pos
  have hy := zero_le_one.trans hw.ge
  have hv' : 0 ≤ v := by rw [hv]; positivity
  have hstart : ∃ H, F ≤ H ∧ W.Spread f T w (fun t => H*exp (v*t)) := by
    let C := ∑ i, 2*‖f‖ / w i
    have hnn (i : Λ.Point) : 0 ≤ 2*‖f‖ / w i := div_nonneg (by positivity) (hw.pos i).le
    have cp : 0 ≤ C := sum_nonneg fun i _ => hnn i
    refine ⟨F+C,le_add_of_nonneg_right cp,?_⟩
    intro p s L V M i U l path ht m hi hu
    have e : 2*‖f‖ / w i ≤ C := single_le_sum (f := fun j => 2*‖f‖ / w j)
      (fun j _ => hnn j) (mem_univ i)
    have h₁ : ‖bracket U V‖ ≤ 2 := (bracket_norm hu V).trans (by linarith [path.norm])
    have h₂ : ‖L * bracket U V * M‖ ≤ 2 := by
      apply (norm_mul_le _ _).trans
      apply (mul_le_of_le_one_right (norm_nonneg _) m.2).trans
      exact (norm_mul_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) l.norm).trans h₁)
    refine (f.le_opNorm _).trans ?_
    calc
      _ ≤ 2*‖f‖ := by rw [mul_comm]; gcongr
      _ ≤ C*w i := (div_le_iff₀ (hw.pos i)).mp e
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hF).trans
        (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr
          (mul_nonneg hv' path.nonneg)))) (hw.pos i).le
  have sharp := bootstrap hstart (spread_closed W f T w v) (by norm_num : (0:ℝ)<1/2)
    (by norm_num) (by
      intro H hH h
      have hh := hF.trans hH
      have he := spread_improve hw hb hv uf hF hh h
      intro p s L V M i U l path ht m hi hu
      apply (he l path ht m hi hu).trans
      apply mul_le_mul_of_nonneg_right _ (hw.pos i).le
      linarith)
  have he := spread_improve hw hb hv uf hF hF sharp
  simpa only [add_div,add_halves] using he

end JointAreaLaws.Box.Window
