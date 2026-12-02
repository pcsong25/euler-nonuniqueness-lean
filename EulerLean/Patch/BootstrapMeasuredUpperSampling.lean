import EulerLean.Patch.BootstrapMeasuredGradientBall
import EulerLean.Patch.BootstrapUpperSamplingContinuity
import EulerLean.Patch.WeightedUpperGradientSmall

/-! The two actual upper fields sampled at their own four receiver centroids.
The moving signed quadrupole and all terms in the measured (5.3) remainder stay on the same paths. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapMeasuredUpperSampling
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapAdjacentLine BootstrapScatteringDirection BootstrapOutgoingPairReference BootstrapRegimeComparison
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedNeutralUpperC1
open ActualReceiverCenteredPaths DifferingReceiverCenteredFields NonlinearCenteredUpperComparison
open CurrentWeightedDifferenceIntegral WeightedPhysicalGradientTails
open private actual_sampling from EulerLean.Patch.ActualReceiverCenteredPaths
open private centered_derivative from EulerLean.Patch.NonlinearCenteredUpperComparison

private theorem projection_bound : ∃J>0,∀(p:FullChartSmooth.Parameters)(F:Plane→Plane)(e:ℝ),
    p.1∈smallSaddleBox → ‖p.2.2‖≤1/16 → (∀y∈Metric.closedBall (0:Plane) 2,
      DifferentiableAt ℝ F y ∧ ‖fderiv ℝ F y‖≤e) → |(SourceShapeProjection.projected p F).2.1|≤J*e := by
  obtain ⟨J,hJ,hBound⟩:=SourceShapeProjection.exists_bound
  refine ⟨J,hJ,?_⟩
  intro p F e hp hξ hf
  have hsub:F-(fun _:Plane=>(0:Plane))=F:=by funext z;exact sub_zero _
  have hh:=hBound p p F (fun _=>0) e e hp hp hξ hξ (fun y hy=>(hf y hy).1) (fun y hy=>(hf y hy).2)
    (fun y hy=>by simpa only [hsub] using (hf y hy).1) (fun y hy=>by simpa only [hsub] using (hf y hy).2)
  simp only [SourceShapeProjection.projected_constant,sub_zero,sub_self,norm_zero,mul_zero,zero_add] at hh
  exact ((norm_fst_le (SourceShapeProjection.projected p F).2).trans (norm_snd_le _)).trans hh

private def quietCoefficient : ℝ := 32*impulseConstant+192*costConstant

private theorem quiet_majorant {q L te s E:ℝ} (n:ℕ) (h3:3≤q) (hL:0<L) (hte:0≤te) (hs:0≤s) (hE:0≤E) :
    quietBudget q L (time te (tau q L n) s) n≤quietCoefficient*(1+te/tau q L n+s)^6*UpperGradientMaterialMeans.errorSize q L E s n := by
  let τ:=tau q L n
  let a:=te/τ+s
  let r:=timeRatio q L n
  let b:=(positionRatio q L n)^2
  let Z:=UpperGradientMaterialMeans.errorSize q L E s n
  have hτ:0<τ:=tau_pos q L n
  have ha:0≤a:=add_nonneg (div_nonneg hte hτ.le) hs
  have h1:1≤1+a:=by linarith only [ha]
  have hpow:(1+a)^2≤(1+a)^6:=pow_le_pow_right₀ h1 (by decide)
  have hr:r≤1:=(div_le_one hτ).mpr (HierarchyNeutralTailClock.tau_le h3 hL.le (Nat.le_succ n))
  have hb:0≤b:=sq_nonneg _
  have hz:r+b≤Z:=by
    dsimp only [r,b,Z,UpperGradientMaterialMeans.errorSize]
    linarith only [hE,mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le (beta q)),
      Real.rpow_nonneg (radialRatio_pos L (n+1)).le (2*nu q),
      mul_nonneg (sq_nonneg (positionRatio q L n)) (mul_nonneg (Real.rpow_nonneg (radialRatio_pos L n).le (nu q-3))
        (Real.rpow_nonneg (radialRatio_pos L (n+1)).le (2*nu q))),
      show 0≤(1+(sigma q L n+(Gamma q L (n+1)/Gamma q L n/sigma q L n)*s))/D q L n by
        positivity [D_pos hL q n,sigma_pos q L n,Gamma_pos q L n,Gamma_pos q L (n+1)]]
  have hQ:0 ≤ impulseConstant:=by unfold impulseConstant;positivity
  have hC:0≤costConstant:=by norm_num [costConstant]
  have hA:r*a+a^2≤(1+a)^6:=(show r*a+a^2≤(1+a)^2 by nlinarith only [mul_le_mul_of_nonneg_right hr ha,ha]).trans hpow
  have hP:1≤(1+a)^6:=one_le_pow₀ h1
  have hZb:b≤Z:=(le_add_of_nonneg_left (timeRatio_pos q L n).le).trans hz
  have hZr:r≤Z:=(le_add_of_nonneg_right hb).trans hz
  have hAge:time te τ s/τ=a:=by dsimp only [time,a];field_simp [hτ.ne']
  change 32*impulseConstant*b*(r*(time te τ s/τ)+(time te τ s/τ)^2)+192*costConstant*r≤_
  rw [hAge]
  calc
    _≤(32*impulseConstant)*(Z*(1+a)^6)+(192*costConstant)*(Z*(1+a)^6):=by
      rw [mul_assoc (32*impulseConstant) b]
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul hZb hA (add_nonneg (mul_nonneg (timeRatio_pos q L n).le ha) (sq_nonneg _)) (hb.trans hZb)) (by positivity))
        (mul_le_mul_of_nonneg_left (hZr.trans (le_mul_of_one_le_right (hb.trans hZb) hP)) (by positivity))
    _=_:=by dsimp only [quietCoefficient,a,τ,Z];ring

/-- The absolute normalized price of the nonaffine material upper sample on both paths. -/
theorem eventually_pointwise {q:ℝ} (h3:3≤q) {C:BootstrapRegimeGeometry.Constants} {r:Reference} (hr:r.valid C)
    (hK:1024≤C.Kout) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) :
    ∃J>0,∀B:BootstrapRegimeComparison.Constants,∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq}
      {H te S:ℝ},Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → n<N →
      outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S → let T:=time te (tau q L n) S
      T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T → ∀Φ:Phases n,PhaseData h n Φ T →
      ∀θ:ℝ,Circle.exp θ=turn h (n+1) te → ∀s∈Icc (0:ℝ) S,let μ:=canonicalTags h
        let E:=error h r (n+1) te (turn h (n+1) te)+(eta q L (n+1))^2
        |nonlinearRemainder q L te N n μ (Φ (Fin.last n)) (normalizedShift r) θ s|/epsilon q L n≤
          J*(1+te/tau q L n+s)^6*UpperGradientMaterialMeans.errorSize q L E s n := by
  obtain ⟨J,hJ,hproj⟩:=projection_bound
  obtain ⟨A,hA,upper⟩:=BootstrapMeasuredGradientBall.eventually_on_prefix h3 hr hK hu hδ ha hk (by norm_num : (0:ℝ)≤2)
  have hQc:0≤quietCoefficient:=by unfold quietCoefficient impulseConstant costConstant;positivity
  refine ⟨J*(A+2*quietCoefficient),mul_pos hJ (by linarith),?_⟩
  intro B
  filter_upwards [upper B,eventually_scale_admissible h3,ConcentricMarginParameters.eventually_margin (half_pos hr.1.1) (8*2)] with L grad hl hm
  intro N n hq h H te S hg hzero hn hd hS
  dsimp only
  intro hend hc Φ hΦ θ hθ s hs
  let τ:=tau q L n
  let dR:=d q L n
  let t:=time te τ s
  let T:=time te τ S
  let ε:=epsilon q L n
  let μ:=canonicalTags h
  let φ:=Φ (Fin.last n)
  let p:=fun b=>actualParameters q L (μ b) n (φ b) t
  let c:=fun b=>mean h b n t
  let V:=fun b=>HierarchyNormalizedRemoteSplit.upper q L N n strength (μ b) t
  let E:=error h r (n+1) te (turn h (n+1) te)+(eta q L (n+1))^2
  let Q:=MaterialLineQuadrupole.moving q L te n (μ 1) (normalizedShift r) θ s
  let Z:=(1+te/τ+s)^6*UpperGradientMaterialMeans.errorSize q L E s n
  let quiet:=quietBudget q L t n
  let U:=fun b=>centeredField q L t N n (μ b)
  let F:Plane→Plane:=(U 1-U 0)-(fun y=>Q y)
  have hte:=(BootstrapOutgoingPairGeometry.entry_mem hg hn hd).1
  have hτ:=tau_pos q L n
  have hR:0<dR:=d_pos q L n
  have hLL:=L_pos_of_log_eight_le hl.1
  have hε:0<ε:=epsilon_pos hLL q n
  have ht:t∈Icc (0:ℝ) T:=⟨add_nonneg hte (mul_nonneg hτ.le hs.1),add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)⟩
  have hT:0≤T:=add_nonneg hte (mul_nonneg hτ.le hS)
  obtain ⟨rows,_,_⟩:=BootstrapNativeParameterJets.on_chart hg hl.1 hl.2 hu hδ ⟨hT,hend⟩ hc hΦ
  have hh:=grad hg hzero hn hd hS hend θ hθ s hs
  have hmar:2*dR≤C.δloc*R L n:=by
    have hp:=NormalizedSourceReceiverGeometry.physical_radius_margin h3 hLL.le (by norm_num:(0:ℝ)≤2) hr.1.1 hm n
    change 4*(dR*2)<C.δloc*R L n at hp
    linarith only [hp,hR]
  have hB (y:Plane) (hy:y∈Metric.closedBall (0:Plane) 2) (b:Fin 2):c b+dR • y∈Metric.closedBall (c b) (2*dR):=by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le]
    have hy':‖y‖≤2:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hy
    exact (mul_le_mul_of_nonneg_left hy' hR.le).trans_eq (mul_comm _ _)
  have hQuiet (y:Plane) (hy:y∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (U 0) y ∧ ‖fderiv ℝ (U 0) y‖≤ε*quiet:=by
    have hp:=BootstrapQuietUpperMacro.bound_of_zero hg hzero hu hδ ha hk hl.1 hl.2 ⟨ht.1,ht.2.trans hend⟩
      _ (observer hg 0 hn.le ⟨ht.1,ht.2.trans hend⟩ hmar (hB y hy 0))
    have hAffine:HasFDerivAt (fun z:Plane=>c 0+dR • z) (dR • ContinuousLinearMap.id ℝ Plane) y:=
      ((ContinuousLinearMap.id ℝ Plane).hasFDerivAt.const_smul dR).const_add _
    have hj:HasFDerivAt (U 0) (τ • fderiv ℝ (V 0) (c 0+dR • y)) y:=by
      have hh:=(((hp.1.comp y hAffine).sub_const (V 0 (c 0))).const_smul (τ/dR))
      convert! hh using 1
      ext z
      simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul,smul_smul,div_mul_cancel₀ _ hR.ne',V,μ]
    refine ⟨hj.differentiableAt,?_⟩
    rw [hj.fderiv,norm_smul,Real.norm_of_nonneg hτ.le]
    exact ((div_le_iff₀ hε).mp (show τ*‖fderiv ℝ (V 0) (c 0+dR • y)‖/ε≤quiet by simpa only [quiet,quietBudget,t,timeRatio,mul_assoc] using hp.2.2.1)).trans_eq (mul_comm _ _)
  have hF (y:Plane) (hy:y∈Metric.closedBall (0:Plane) 2):DifferentiableAt ℝ F y ∧ ‖fderiv ℝ F y‖≤ε*(A*Z):=by
    obtain ⟨_,_,h1,h0,Rem,hdif,hrem⟩:=hh _ (hB y hy 1) _ (hB y hy 0)
    have hjet:=centered_derivative (τ:=τ) hR (V 1) (V 0) (c 1) (c 0) y h1 h0
    have he:U 1-U 0=centeredDifference dR τ (V 1) (V 0) (c 1) (c 0):=by funext z;exact (smul_sub _ _ _).symm
    have hj:HasFDerivAt F Rem y:=by
      have jac:τ • (fderiv ℝ (V 1) (c 1+dR • y)-fderiv ℝ (V 0) (c 0+dR • y))-Q=Rem:=sub_eq_iff_eq_add.mpr (hdif.trans (add_comm _ _))
      simpa only [F,he,jac] using hjet.sub Q.hasFDerivAt
    refine ⟨hj.differentiableAt,?_⟩
    rw [hj.fderiv]
    exact hrem.trans_eq (by dsimp only [Z,τ,ε];ring)
  have sample (b:Fin 2):SourceShapeProjection.projected (p b) (U b)=sampledUpper q L t N n (μ b) (φ b):=
    (actual_sampling (N:=N) (rows (Fin.last n)) t ht b).2
  have bound (b:Fin 2):=(rows (Fin.last n) t ht b).2
  have h0:=hproj (p 0) (U 0) _ (bound 0).1 (bound 0).2.1 hQuiet
  have h1:=hproj (p 1) (U 0) _ (bound 1).1 (bound 1).2.1 hQuiet
  have hx:=hproj (p 1) F _ (bound 1).1 (bound 1).2.1 hF
  rw [show F=(U 1-U 0)-(fun y=>Q y) from rfl,SourceShapeProjection.projected_sub,SourceShapeProjection.projected_sub] at hx
  have hE:0≤E:=add_nonneg ((norm_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))) (sq_nonneg _)
  have hqB:quiet≤quietCoefficient*Z:=by simpa only [quiet,Z,t,τ,mul_assoc] using quiet_majorant n h3 hLL hte hs.1 hE
  change |(sampledUpper q L t N n (μ 1) (φ 1)).2.1-(sampledUpper q L t N n (μ 0) (φ 0)).2.1-(SourceShapeProjection.projected (p 1) (fun y=>Q y)).2.1|/ε≤_
  rw [←sample 1,←sample 0]
  apply (div_le_iff₀ hε).mpr
  change |(SourceShapeProjection.projected (p 1) (U 1)).2.1-(SourceShapeProjection.projected (p 0) (U 0)).2.1-
    (SourceShapeProjection.projected (p 1) (fun y=>Q y)).2.1|≤(J*(A+2*quietCoefficient)*(1+te/τ+s)^6*UpperGradientMaterialMeans.errorSize q L E s n)*ε
  rw [abs_le] at hx h0 h1 ⊢
  simp only [Prod.snd_sub,Prod.fst_sub] at hx
  have hqr:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqB hε.le) hJ.le
  dsimp only [Z] at hx hqr
  constructor <;> nlinarith only [hx.1,hx.2,h0.1,h0.2,h1.1,h1.2,hqr]

end EulerLean.Patch.BootstrapMeasuredUpperSampling
