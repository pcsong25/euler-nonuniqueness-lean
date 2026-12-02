import EulerLean.Patch.OriginalAmplificationReference
import EulerLean.Patch.SourceFixedObservable
import EulerLean.Patch.OriginalTerminalCentroidBounds
import EulerLean.Patch.SourceProbabilityCentroidBall

/-! Physical centroid coordinates, canonical translating carriers and
uniform small-core payments for the source fixed-observable construction. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalFiniteObservableGeometry
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic ClusterCorrectedTransport
open CanonicalSpatialRescaling HierarchySourceCurrentWeightedDefectC1
open scoped ENNReal Topology

/-- Both physical axes and the signed statistic are those of the actual
normalized centroid chart. First-moment integrability is derived first. -/
theorem physical_coordinates {q L:ℝ} {n:ℕ} (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (t:ℝ)
    (hTop:∀i,MemLp (μ n i t) ⊤ volume)
    (hCar:∀i,∃b:Plane,∃r:ℝ,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall b r→μ n i t x=0)
    (hBox:axes q L n μ t∈SourceQuietChartClosure.sourceBox) :
    let c:=fun i=>center (μ n i t)
    let z:=ShapeStatistic.positiveAxis (d q L n) c
    let w:=ShapeStatistic.negativeAxis (d q L n) c
    z=(axes q L n μ t).1.1 ∧ w=(axes q L n μ t).1.2 ∧
      Intrinsic.A z w=action q L n μ t ∧ ActualSaddle.U z w=unstable q L n μ t ∧
      ActualSaddle.V z w=stable q L n μ t ∧
      ShapeStatistic.statistic (d q L n) c=max |unstable q L n μ t| |stable q L n μ t| := by
  dsimp only
  have hM (i:Fin 4):center (density (d q L n) 1 (μ n i t))=(d q L n)⁻¹ • center (μ n i t):=by
    obtain ⟨b,r,hC⟩:=hCar i
    exact (SourceProbabilityMoments.centroid (d_pos q L n) (hTop i) hC).2.2
  have hHalf (a b:Plane):(a-b)/((2*d q L n:ℝ):Plane)=
      ((d q L n)⁻¹ • a-(d q L n)⁻¹ • b)/(2:Plane):=by
    simp only [Complex.real_smul,div_eq_mul_inv]
    push_cast
    simp only [mul_inv_rev]
    ring
  have hZ:ShapeStatistic.positiveAxis (d q L n) (fun i=>center (μ n i t))=(axes q L n μ t).1.1:=by
    change _=(center (density (d q L n) 1 (μ n 0 t))-center (density (d q L n) 1 (μ n 1 t)))/(2:Plane)
    rw [hM,hM]
    exact hHalf _ _
  have hW:ShapeStatistic.negativeAxis (d q L n) (fun i=>center (μ n i t))=(axes q L n μ t).1.2:=by
    change _=(center (density (d q L n) 1 (μ n 2 t))-center (density (d q L n) 1 (μ n 3 t)))/(2:Plane)
    rw [hM,hM]
    exact hHalf _ _
  have hU:ActualSaddle.U (axes q L n μ t).1.1 (axes q L n μ t).1.2=unstable q L n μ t:=
    (SourceQuietChartPaths.coordinates hBox).1.symm
  have hV:ActualSaddle.V (axes q L n μ t).1.1 (axes q L n μ t).1.2=stable q L n μ t:=
    (SourceQuietChartPaths.coordinates hBox).2.1.symm
  refine ⟨hZ,hW,?_,?_,?_,?_⟩
  · rw [hZ,hW];rfl
  · rw [hZ,hW];exact hU
  · rw [hZ,hW];exact hV
  · rw [ShapeStatistic.statistic_eq_max,hZ,hW,hU,hV]

/-- Canonical centers retain the ORIGINAL physical-zero anchor. -/
theorem reference_displacement {q L δ H:ℝ} {N:ℕ} {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ}
    (hB:OriginalAmplificationReference.Bounds q L δ H N Ω μ) :
    ∀t∈Icc (0:ℝ) H,‖TransportedCanonicalReference.reference 1 Ω t‖≤32*h L^beta q*t := by
  let Z:=TransportedCanonicalReference.reference 1 Ω
  intro t ht
  have hD (z:ℝ)(hz:z∈Icc (0:ℝ) t):HasDerivAt Z (deriv Z z) z:=
    (hB.2 z ⟨hz.1,hz.2.trans ht.2⟩).1.differentiableAt.hasDerivAt
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun z hz=>(hD z hz).hasDerivWithinAt)
    (fun z hz=>(hB.2 z ⟨hz.1,hz.2.le.trans ht.2⟩).2.1) t (right_mem_Icc.mpr ht.1)
  have hZ0:Z 0=0:=hB.1
  simpa only [hZ0,sub_zero] using h

/-- True current probability and the original translating carriers give
centroid localization and high-tag exclusion, without a desired tail premise. -/
theorem localization {q L δ H:ℝ} {N:ℕ} {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ}
    (hL:0≤L) (hδ:0≤δ) (hH:H≤1)
    (hZero:32*h L^beta q+δ≤1/4)
    (hHigh:32*h L^beta q+(1+δ)*h L≤1/4)
    (hB:OriginalAmplificationReference.Bounds q L δ H N Ω μ)
    (hP:∀t∈Icc (0:ℝ) H,∀j≤N,∀i:Fin 4,
      MemLp (μ j i t) 1 volume ∧ MemLp (μ j i t) ⊤ volume ∧
      (∀ᵐx∂(volume:Measure Plane),0≤μ j i t x) ∧ (∫x:Plane,μ j i t x)=1) :
    ∀t∈Icc (0:ℝ) H,
      (∀i:Fin 4,center (μ 0 i t)∈Metric.closedBall (1:Plane) (1/4)) ∧
      ∀j≤N,0<j→∀i:Fin 4,
        SourceEssentialSupport.essentialSupport (μ j i t)⊆Metric.closedBall (0:Plane) (1/4) ∧
        ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (0:Plane) (1/4)→μ j i t x=0 := by
  intro t ht
  let Z:=TransportedCanonicalReference.reference 1 Ω
  have hZ:‖Z t‖≤32*h L^beta q:=
    (reference_displacement hB t ht).trans (mul_le_of_le_one_right
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (h_pos L).le _)) (ht.2.trans hH))
  have hCar (j:ℕ)(hj:j≤N)(i:Fin 4):∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z t+(R L j:Plane)) (δ*R L j)→μ j i t x=0:=by
    have hp:=hP t ht j hj i
    exact (SourceEssentialSupport.ae_zero_outside hp.1.aestronglyMeasurable hp.2.2.1).mono
      (fun y hy hout=>hy (fun hin=>hout ((hB.2 t ht).2.2 j hj i hin)))
  constructor
  · intro i
    have hp:=hP t ht 0 (Nat.zero_le N) i
    have hc:=(SourceProbabilityCentroidBall.centroid_mem_closedBall hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
      (mul_nonneg hδ (R_pos L 0).le) (hCar 0 (Nat.zero_le N) i)).2.2
    have hR:R L 0=1:=by simp only [R,Nat.cast_zero,zero_pow (by norm_num : 2≠0),mul_zero,Real.exp_zero]
    rw [hR,mul_one,Complex.ofReal_one] at hc
    apply Metric.closedBall_subset_closedBall' (x:=Z t+1) (y:=(1:Plane)) (ε₁:=δ) ?_ hc
    have hc0:δ+‖Z t‖≤1/4:=by linarith only [hZ,hZero]
    simpa only [dist_eq_norm,add_sub_cancel_right] using hc0
  · intro j hj hj0 i
    have hR:R L j≤h L:=by
      unfold R h
      apply Real.exp_le_exp.mpr
      have hj1:(1:ℝ)≤(j:ℝ)^2:=by exact_mod_cast (show 1≤j^2 by nlinarith)
      nlinarith only [hL,hj1]
    have hBall:Metric.closedBall (Z t+(R L j:Plane)) (δ*R L j)⊆Metric.closedBall (0:Plane) (1/4):=by
      apply Metric.closedBall_subset_closedBall'
      rw [dist_zero_right]
      have hNorm:‖Z t+(R L j:Plane)‖≤‖Z t‖+R L j:=by
        simpa only [Complex.norm_real,Real.norm_of_nonneg (R_pos L j).le] using norm_add_le (Z t) (R L j:Plane)
      have hScale:δ*R L j+R L j≤(1+δ)*h L:=by
        nlinarith only [hR,mul_le_mul_of_nonneg_left hR hδ]
      linarith only [hZ,hNorm,hScale,hHigh]
    have hSupp:=((hB.2 t ht).2.2 j hj i).trans hBall
    refine ⟨hSupp,?_⟩
    exact (hCar j hj i).mono (fun y hy hout=>hy (fun hin=>hout (hBall hin)))

/-- One hierarchy threshold pays actual physical core radii against the
literal fixed-observable isolation radius, before any cutoff or history. -/
theorem eventually_paid {q δ C c₀ hStar Cgap:ℝ} (hq:3≤q) (hδ₁:δ≤1/64)
    (hC:0≤C) (hc:0<c₀) (hh:0<hStar) (hGap:0<Cgap) :
    ∀ᶠL:ℝ in atTop,0<L ∧ 32*h L^beta q+δ≤1/4 ∧
      32*h L^beta q+(1+δ)*h L≤1/4 ∧
      ∀n:ℕ,C*(2:ℝ)^(2/5:ℝ)*d q L n*(eta q L n)^(1/45:ℝ)≤
        ShapeStatisticSeparation.isolationRadius c₀ (d q L n) hStar Cgap/8 := by
  let r:=min (c₀/128) (min (hStar/(256*Cgap)) (1/64:ℝ))
  have hr:0<r:=lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hH:Tendsto h atTop (𝓝 (0:ℝ)):=Real.tendsto_exp_neg_atTop_nhds_zero
  have hPow:Tendsto (fun L:ℝ=>h L^beta q) atTop (𝓝 (0:ℝ)):=by
    simpa only [Real.zero_rpow (beta_pos hq).ne',Function.comp_def] using
      (Real.continuousAt_rpow_const 0 (beta q) (Or.inr (beta_pos hq).le)).tendsto.comp hH
  have hZ:Tendsto (fun L:ℝ=>32*h L^beta q) atTop (𝓝 (0:ℝ)):=by
    simpa only [mul_zero] using hPow.const_mul 32
  have hHi:Tendsto (fun L:ℝ=>32*h L^beta q+(1+δ)*h L) atTop (𝓝 (0:ℝ)):=by
    simpa only [mul_zero,zero_add] using hZ.add (hH.const_mul (1+δ))
  have hEta:Tendsto (fun L:ℝ=>C*(2:ℝ)^(2/5:ℝ)*(etaStar q L)^(1/45:ℝ)) atTop (𝓝 (0:ℝ)):=by
    have hp:=(Real.continuousAt_rpow_const 0 (1/45:ℝ) (Or.inr (by norm_num))).tendsto.comp (SourceEtaSmall.etaStar_tendsto hq)
    simpa only [Real.zero_rpow (by norm_num : (1/45:ℝ)≠0),mul_zero,Function.comp_def] using hp.const_mul (C*(2:ℝ)^(2/5:ℝ))
  filter_upwards [eventually_gt_atTop (0:ℝ),hZ.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8)),
    hHi.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),hEta.eventually (gt_mem_nhds hr)] with L hL hZ hHi hEta
  refine ⟨hL,by linarith only [hZ,hδ₁],hHi.le,?_⟩
  intro n
  have hd:0<d q L n:=d_pos q L n
  have hD:d q L n≤1:=d_le_one hq hL.le n
  have hP:(eta q L n)^(1/45:ℝ)≤(etaStar q L)^(1/45:ℝ):=
    Real.rpow_le_rpow (eta_pos q L n).le (SourceEtaSmall.eta_le_etaStar hq hL.le n) (by norm_num)
  have hCoeff:0≤C*(2:ℝ)^(2/5:ℝ):=mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  have hRatio:C*(2:ℝ)^(2/5:ℝ)*(eta q L n)^(1/45:ℝ)≤r:=
    (mul_le_mul_of_nonneg_left hP hCoeff).trans hEta.le
  have h1:=mul_le_mul_of_nonneg_left (hRatio.trans (min_le_left _ _)) hd.le
  have h2:=mul_le_mul_of_nonneg_left (hRatio.trans ((min_le_right _ _).trans (min_le_left _ _))) hd.le
  have h3:=mul_le_mul_of_nonneg_left (hRatio.trans ((min_le_right _ _).trans (min_le_right _ _))) hd.le
  have h3':d q L n*(1/64:ℝ)≤1/64:=mul_le_of_le_one_left (by norm_num) hD
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<8)).mpr
  unfold ShapeStatisticSeparation.isolationRadius
  refine le_min ?_ (le_min ?_ ?_)
  · nlinarith only [h1]
  · have he:(d q L n*(hStar/(256*Cgap)))*8=hStar*d q L n/(32*Cgap):=by ring
    have hm:=mul_le_mul_of_nonneg_right h2 (by norm_num : (0:ℝ)≤8)
    nlinarith only [hm,he]
  · nlinarith only [h3,h3']

end EulerLean.Patch.OriginalFiniteObservableGeometry
