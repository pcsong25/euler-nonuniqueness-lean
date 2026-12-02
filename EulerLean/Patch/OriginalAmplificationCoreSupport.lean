import EulerLean.Patch.OriginalRetainedSectionGeometry

/-! Quantitative physical support of every triggered tag up to the
final signed section. The current, compact and outgoing estimates
use their original clocks throughout the descent. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalAmplificationCoreSupport
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic ClusterCorrectedTransport
open OriginalDonorHistoryWindow OriginalDescendingPositiveSection OriginalSectionTimeContinuity
open OriginalAmplificationState OriginalAmplificationTrace OriginalAmplificationMeasuredArc
open OriginalTimewiseCoreSupport OriginalStageSeparation OriginalRetainedSectionGeometry
open OriginalPhysicalPhaseRestriction OriginalFirstCompactArc OriginalMaterialDonorQuery
open SourceNormalizationJetsC1 OriginalFixedOrdinaryArcFamily
open scoped Topology ENNReal

variable {s : Settings} {N : ℕ} {hq₀ : 1<s.q}

private theorem increase {C D:ℝ} {n:ℕ} {μ:Plane→ℝ}
    (h:CoreAt s.q s.L (C*(2:ℝ)^(2/5:ℝ)) n μ) (hCD:C≤D) :
    CoreAt s.q s.L (D*(2:ℝ)^(2/5:ℝ)) n μ :=
  OriginalTimewiseCoreSupport.mono h (mul_le_mul_of_nonneg_right hCD (by positivity))

/-- The measured root splits the literal compact arc from the later
full-age query. Their common boundary belongs to the compact arc. -/
theorem after_positive (f : FiniteFamily s N hq₀) (ψ sout : ℝ→ℝ)
    {k:ℕ} {target H:ℝ} (x:ℝ) (hq:3≤s.q) (hL:0≤s.L) (hk:k+1≤N)
    (hCp:0≤s.P.Cpair) (hEnd:s.P.Ta+s.P.b≤s.P.Tplus)
    (hTag:TriggeredHierarchyEulerParameterFamily.TagData f.p (s.u 0) f.triggered)
    (hArc:ArcFamily f ψ k target sout) (hTest:Tested f (ψ x) H) (hUnit:H≤1) :
    ∀ t∈Icc (positiveTime f ψ (k+1) x) H,∀ i:Fin 4,
      CoreAt s.q s.L (max s.P.CArc s.P.Cpair*(2:ℝ)^(2/5:ℝ)) (k+1) (f.tags (ψ x) 1 (k+1) i t) := by
  obtain ⟨hta,_,_,_,_,hData,hSo,_,_,_,_,_,_,Φ,_,ζ,_,_,hHistory⟩ := hArc.2.2.2.2 x
  obtain ⟨_,_,_,_,_,_,_,_,_,hFull⟩ := hData
  let ta:=positiveTime f ψ (k+1) x
  let τ:=tau s.q s.L (k+1)
  let tout:=time ta τ (sout x)
  have hτ:0<τ:=tau_pos _ _ _
  intro t ht i
  by_cases h:t≤tout
  · let z:=(t-ta)/τ
    have hP:time ta τ z=t:=by dsimp only [time,z];rw [mul_div_cancel₀ _ hτ.ne'];ring
    have hZ:z∈Icc (0:ℝ) s.P.Tplus:=by
      refine ⟨div_nonneg (sub_nonneg.mpr ht.1) hτ.le,?_⟩
      apply (div_le_iff₀ hτ).mpr
      change t≤ta+τ*sout x at h
      linarith only [h,mul_le_mul_of_nonneg_left (hSo.2.le.trans hEnd) hτ.le]
    obtain ⟨hTop,R,_,hCar⟩:=original_carrier f.p (s.u 0) hTag (ψ x) (k+1) hk t
      ⟨hta.le.trans ht.1,ht.2.trans hUnit⟩ i
    have hTop' : MemLp (f.tags (ψ x) 1 (k+1) i (time ta τ z)) ⊤ volume := hP.symm ▸ hTop
    have hCar' : ∀ᵐ y∂(volume:Measure Plane),y∉Metric.closedBall
        (center (f.tags (ψ x) 1 (k+1) i t)) R → f.tags (ψ x) 1 (k+1) i (time ta τ z) y=0 := by
      rw [hP];exact hCar
    have hCore := from_full_arc hFull z hZ i hTop' hCar'
    change CoreAt s.q s.L (s.P.CArc*(2:ℝ)^(2/5:ℝ)) (k+1) (f.tags (ψ x) 1 (k+1) i (time ta τ z)) at hCore
    rw [hP] at hCore
    exact increase hCore (le_max_left _ _)
  · have hOut:tout<t:=lt_of_not_ge h
    exact increase (outgoing f hq hL hCp hk hTag hHistory hTest (hOut.trans_le ht.2) hUnit
      t ⟨hOut.le,ht.2⟩ i) (le_max_right _ _)

/-- A single constant works for the finest initially outgoing tag, the
final receiver, and every intermediate stage on the same final shot. -/
theorem on_retained {r:ℕ} (f : FiniteFamily s (r+1) hq₀) (shoot : ℝ→ℝ) {x:ℝ}
    (hTrace:Retained f shoot r x) (hq:3≤s.q) (hL:0≤s.L) (hr:0≤s.rn)
    (hEnt:∀i,0≤s.ent i) (hCp:0≤s.P.Cpair) (hEnd:s.P.Ta+s.P.b≤s.P.Tplus)
    (hTag:TriggeredHierarchyEulerParameterFamily.TagData f.p (s.u 0) f.triggered)
    {Rt Ct Gt:ℝ} (hCt:0≤Ct) (hRp:Rt≤s.ap/64) (hap:s.ap≤1/2) (hCover:0≤s.P.Ccover)
    (hTop:OriginalMixedTopPastCoverage.OnFamily s.q s.L s.B s.δ s.rn s.ap Rt Ct Gt s.K (r+1) f.p s.u f.triggered)
    {target:ℝ} (hArcs:∀ k,k+1<r+1→∀ J (hState:State f shoot (k+1) J),
      ∃ sout:ℝ→ℝ,ArcFamily f (shoot ∘ parameter J.left J.right hState.2.2.1.1.le) k target sout) :
    let H:=positiveTime f shoot 0 x
    let Csup:=max Ct (max s.C (max s.P.CArc s.P.Cpair))*(2:ℝ)^(2/5:ℝ)
    ∀ t∈Icc (0:ℝ) H,∀ j≤r+1,∀ i:Fin 4,CoreAt s.q s.L Csup j (f.tags (shoot x) 1 j i t) := by
  let H:=positiveTime f shoot 0 x
  let C:=max Ct (max s.C (max s.P.CArc s.P.Cpair))
  obtain ⟨J₀,hx₀,hState₀⟩:=hTrace 0 (Nat.zero_le _)
  obtain ⟨_,_,_,_,_,_,_,_,_,hPast⟩:=hState₀.2.2.2.2.2 x hx₀
  have hH:H∈Ioo (0:ℝ) 1:=hPast.2.2.1
  have hTest:=tested_at_zero f shoot hTrace hr
  have hC:s.C≤C:=(le_max_left _ _).trans (le_max_right _ _)
  have hCP:max s.P.CArc s.P.Cpair≤C:=(le_max_right _ _).trans (le_max_right _ _)
  dsimp only
  intro t ht j hj i
  rcases Nat.eq_or_lt_of_le hj with rfl|hj
  · let v:Donor:=⟨0,0,0,0,Rt,Ct,Gt,0,Circle.exp (shoot x)⟩
    have hh:=OriginalDonorHistoryConstruction.top (Ccover:=s.P.Ccover) hRp hap hCover f.p s.u hTop (shoot x)
    have ht₀:exitTime s.q s.L r v=0:=by simp only [v,exitTime,time,mul_zero,add_zero]
    exact increase (outgoing f (v:=v) hq hL hCt le_rfl hTag hh hTest (ht₀.trans_lt hH.1) hH.2.le
      t ⟨ht₀.trans_le ht.1,ht.2⟩ i) (le_max_left _ _)
  · obtain ⟨J,hx,hState⟩:=hTrace j (Nat.le_of_lt_succ hj)
    by_cases htj:t≤positiveTime f shoot j x
    · exact increase (current f shoot hj.le hx hState (hEnt _) hTag t ⟨ht.1,htj⟩ i) hC
    · cases j with
      | zero => exact (htj ht.2).elim
      | succ k =>
        let clip:=parameter J.left J.right hState.2.2.1.1.le
        let ψ:=shoot ∘ clip
        have hxψ:ψ x=shoot x:=congrArg shoot (parameter_eq _ hx)
        obtain ⟨sout,hArc⟩:=hArcs k hj J hState
        have hA:positiveTime f ψ (k+1) x=positiveTime f shoot (k+1) x:=by
          dsimp only [positiveTime];rw [hxψ]
        have hTest':Tested f (ψ x) H:=by rw [hxψ];exact hTest
        have hCore:=after_positive f ψ sout x hq hL hj.le hCp hEnd hTag hArc hTest' hH.2.le
          t ⟨hA.trans_le (lt_of_not_ge htj).le,ht.2⟩ i
        rw [hxψ] at hCore
        exact increase hCore hCP

end EulerLean.Patch.OriginalAmplificationCoreSupport
