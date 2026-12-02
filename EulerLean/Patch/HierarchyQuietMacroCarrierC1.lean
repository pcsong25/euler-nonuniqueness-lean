import EulerLean.Patch.HierarchySourceMeanConfinementC1
import EulerLean.Patch.SourceEssentialSupport

/-!
# Actual quiet macro carrier improvement on the same safe prefix

Source PDF p.34. The actual mean/reference displacement is DERIVED from
original transport and source disks. Explicit static numerical margins
then put the actual mean in its quarter macroball. BOTH first integrals
and genuine centroid scaling precede inverse-dilation transfer of the
actual normalized core support. Actual centers stay within2d of their
arithmetic mean, so original tags have closed three-quarter macro carriers
and genuine essential support in the OPEN macroball at every closed time.
No mean jet/bound, desired carrier improvement or nonexit is supplied.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietMacroCarrierC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1
open scoped ENNReal Topology

private theorem mean_four (v:Fin 4→Plane):
    (Fintype.card (Fin 4):ℝ)⁻¹ • ∑j,v j=Vortex.centroid (v 0) (v 1) (v 2) (v 3):=by
  simp only [Fintype.card_fin,Fin.sum_univ_four,Vortex.centroid,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv]
  norm_num only [Nat.cast_ofNat]
  exact mul_comm _ _

/-- Original tag carriers tighten from actual C1 source estimates and static margins. -/
theorem bound {T q L δ Cvar r : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hCvar : 0 ≤ Cvar) (hr : 0 < r) (hrmax : r ≤ 1/16)
    {n N : ℕ} (hnN : n ≤ N) (hMargin : 4*(Scales.d q L n*r) < δ*Scales.R L n)
    (hCost:(136+8*HierarchySourceMidpointScaleC1.offsetConstant Cvar)*
      Scales.h L^Scales.beta q*Scales.R L n+
      33792*Cvar*(Scales.d q L n/Scales.tau q L n)*(Scales.eta q L n)^2≤δ*Scales.R L n/4)
    (hSize:(2+r)*Scales.d q L n≤δ*Scales.R L n/2)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hpos : ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ k j x)
    (hmass : ∀ k ≤ N, ∀ j, (∫ x : Plane, μ₀ k j x)=1)
    (hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    :
    let Z:=TransportedCanonicalReference.reference T Ω
    ∀ (_hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (_hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, centers (μ n) j t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (_hRadius : ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ‖centers (μ n) j t-Vortex.centroid (centers (μ n) 0 t) (centers (μ n) 1 t)
        (centers (μ n) 2 t) (centers (μ n) 3 t)‖ ≤ 2*Scales.d q L n)
    (_hVariance : ∀ t ∈ Icc (0 : ℝ) T, (∑ j, variance (μ n j t)) ≤ 4*Cvar*(Scales.a q L n)^2)
    (A0 U0 V0 θ0 : ℝ)
    (_hDisk : ∀ i, μ₀ n i =ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      ((Scales.R L n:Plane)+Scales.d q L n • CenteredGeometry.configuration A0 U0 V0 θ0 0 i)),
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let S := T/τ
    let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
    (∀ s ∈ Icc (0 : ℝ) S, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
    (∀ s ∈ Icc (0 : ℝ) S, ∃ A U V θ : ℝ, ∃ ξ : Plane,
      |A-1| ≤ 1/16 ∧ |U| ≤ 1/16 ∧ |V| ≤ 1/16 ∧ ‖ξ‖ ≤ 1/16 ∧
      CenteredChart.axesCLM (fun j => centers ν j s)=FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ))) →
    ∀t∈Icc (0:ℝ) T,
      ‖SourceMeanCenter.center (μ n) t-Z t-(Scales.R L n:Plane)‖≤δ*Scales.R L n/4 ∧
      ∀j:Fin 4,
        (Integrable (fun x:Plane=>μ n j t x • x) volume ∧
          Integrable (fun y:Plane=>ν j (t/τ) y • y) volume ∧
          centers ν j (t/τ)=d⁻¹ • centers (μ n) j t) ∧
        (∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers (μ n) j t) (d*r)→μ n j t x=0) ∧
        (∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z t+(Scales.R L n:Plane))
          (3*δ*Scales.R L n/4)→μ n j t x=0) ∧
        SourceEssentialSupport.essentialSupport (μ n j t)⊆
          Metric.ball (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n) := by
  dsimp only
  let Z:=TransportedCanonicalReference.reference T Ω
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let S:=T/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hK:0≤(136+8*HierarchySourceMidpointScaleC1.offsetConstant Cvar)*
      Scales.h L^Scales.beta q*Scales.R L n+
      33792*Cvar*(d/τ)*(Scales.eta q L n)^2:=by
    have hCχ:0≤HierarchySourceMidpointScaleC1.offsetConstant Cvar:=
      (sq_nonneg _).trans (le_max_right _ _)
    have hh:=Real.rpow_pos_of_pos (Scales.h_pos L) (Scales.beta q)
    have hR:=Scales.R_pos L n
    positivity
  intro hcarrier hCenters hRadius hVariance A0 U0 V0 θ0 hDisk hSupp hChart
  have hMean:=HierarchySourceMeanConfinementC1.bound hT hT1 hq hL hScale hδ hδmax hCvar hr hrmax hnN hMargin
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    hcarrier hCenters hRadius hVariance A0 U0 V0 θ0 hDisk hSupp hChart
  intro t ht
  have hQuarter:‖SourceMeanCenter.center (μ n) t-Z t-(Scales.R L n:Plane)‖≤δ*Scales.R L n/4:=by
    have hh:=hMean.2.2.2 t ht
    exact hh.trans ((mul_le_mul_of_nonneg_left (ht.2.trans hT1) hK).trans
      (by simpa only [mul_one] using hCost))
  refine ⟨hQuarter,?_⟩
  intro j
  let s:=t/τ
  have hs:s∈Icc (0:ℝ) S:=⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
  have hTime:time 0 τ s=t:=by dsimp only [time,s];field_simp;ring
  have hTopCurrent:MemLp (μ n j t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j) (hTop n hnN j) t ht).1
  have hMom:=SourceProbabilityMoments.centroid hd hTopCurrent (hcarrier t ht n hnN j)
  have hNormMom:Integrable (fun y:Plane=>ν j s y • y) volume ∧
      centers ν j s=d⁻¹ • centers (μ n) j t:=by
    simpa only [ν,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,
      TransportMoment.centroid,hTime] using hMom.2
  have hCore:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers (μ n) j t) (d*r)→μ n j t x=0:=by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume:Measure Plane) (inv_ne_zero hd.ne')).ae
      (hSupp s hs j)] with x hx
    intro hout
    have hNot:d⁻¹ • x∉Metric.ball (centers ν j s) r:=by
      intro hin
      rw [Metric.mem_ball,dist_eq_norm,hNormMom.2,←smul_sub,norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hd).le] at hin
      have hh:=mul_lt_mul_of_pos_left hin hd
      rw [←mul_assoc,mul_inv_cancel₀ hd.ne',one_mul] at hh
      apply hout
      exact Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hh.le)
    have hz:=hx hNot
    change (d^2/1)*μ n j (time 0 τ s) (d • (d⁻¹ • x))=0 at hz
    rw [hTime,smul_smul,mul_inv_cancel₀ hd.ne',one_smul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by positivity)
  have hMeanFour:SourceMeanCenter.center (μ n) t=Vortex.centroid
      (centers (μ n) 0 t) (centers (μ n) 1 t) (centers (μ n) 2 t) (centers (μ n) 3 t):=
    mean_four (fun i=>centers (μ n) i t)
  have hCenter:‖centers (μ n) j t-SourceMeanCenter.center (μ n) t‖≤2*d:=by
    rw [hMeanFour]
    exact hRadius t ht j
  have hMacro:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z t+(Scales.R L n:Plane))
      (3*δ*Scales.R L n/4)→μ n j t x=0:=by
    filter_upwards [hCore] with x hx
    intro hout
    apply hx
    intro hin
    have hxc:‖x-centers (μ n) j t‖≤d*r:=by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hin
    have hTri:=norm_sub_le_norm_sub_add_norm_sub x (centers (μ n) j t) (Z t+(Scales.R L n:Plane))
    have hTriC:=norm_sub_le_norm_sub_add_norm_sub (centers (μ n) j t)
      (SourceMeanCenter.center (μ n) t) (Z t+(Scales.R L n:Plane))
    have hMeanNorm:‖SourceMeanCenter.center (μ n) t-(Z t+(Scales.R L n:Plane))‖≤δ*Scales.R L n/4:=by
      simpa only [sub_add_eq_sub_sub] using hQuarter
    apply hout
    rw [Metric.mem_closedBall,dist_eq_norm]
    nlinarith only [hTri,hTriC,hxc,hCenter,hMeanNorm,hSize]
  have hCurrent1:MemLp (μ n j t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j) (h1 n hnN j) t ht).1
  refine ⟨⟨hMom.1,hNormMom⟩,hCore,hMacro,?_⟩
  exact (SourceEssentialSupport.support_subset_closed hCurrent1.aestronglyMeasurable
    Metric.isClosed_closedBall hMacro).trans (Metric.closedBall_subset_ball (by
      nlinarith only [mul_pos hδ (Scales.R_pos L n)]))

end EulerLean.Patch.HierarchyQuietMacroCarrierC1
