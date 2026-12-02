import EulerLean.Patch.BootstrapRegimeComparison
import EulerLean.Patch.BootstrapTriangularPrice
import EulerLean.Patch.MaterialReceiverComparisonBound

/-! The signed residuals in the three companion receiver equations (5.21).
The stable residual includes the stable reference coordinate times the two
saddle columns. The angular columns are the segment derivatives of the lift. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapReceiverTriangularResidual
open Set MeasureTheory Euler Vortex ConfigurationField Scales
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open ReceiverFineResidualPrice SelectedFineTriangularWeightedRemainderHelper SelectedFinePhaseComparisonHelper
open BootstrapTriangularPrice
open private shape_price phase_price from EulerLean.Patch.ReceiverFineResidualPrice

def stableCorrection (p q:FullChartSmooth.Parameters) : ℝ :=
  -q.1.2.2*(SourceSaddleRateDifference.coefficientU p.1 q.1*(p.1.2.1-q.1.2.1)+
    SourceSaddleRateDifference.coefficientA p.1 q.1*(p.1.1-q.1.1))

private theorem correction {w B b:ℝ} (p q:FullChartSmooth.Parameters)
    (hquiet:|q.1.2.2|≤B*w)
    (hcol:|SourceSaddleRateDifference.coefficientA p.1 q.1|+|SourceSaddleRateDifference.coefficientU p.1 q.1|+
      |SourceSaddleRateDifference.coefficientV p.1 q.1|≤b) :
    |stableCorrection p q|≤b*B*(w*‖p-q‖) := by
  let cu:=SourceSaddleRateDifference.coefficientU p.1 q.1
  let ca:=SourceSaddleRateDifference.coefficientA p.1 q.1
  have hu:|p.1.2.1-q.1.2.1|≤‖p-q‖:=(norm_fst_le (p-q).1.2).trans ((norm_snd_le (p-q).1).trans (norm_fst_le (p-q)))
  have ha:|p.1.1-q.1.1|≤‖p-q‖:=(norm_fst_le (p-q).1).trans (norm_fst_le (p-q))
  have hs:|cu|+|ca|≤b:=by dsimp only [cu,ca];linarith only [hcol,abs_nonneg (SourceSaddleRateDifference.coefficientV p.1 q.1)]
  have hb:0≤b:=(add_nonneg (abs_nonneg cu) (abs_nonneg ca)).trans hs
  have hv:=abs_add_le (cu*(p.1.2.1-q.1.2.1)) (ca*(p.1.1-q.1.1))
  rw [abs_mul,abs_mul] at hv
  have hcoeff:|cu*(p.1.2.1-q.1.2.1)+ca*(p.1.1-q.1.1)|≤b*‖p-q‖:=(hv.trans (add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg cu))
    (mul_le_mul_of_nonneg_left ha (abs_nonneg ca)))).trans (by
      rw [←add_mul];exact mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  rw [stableCorrection,abs_mul,abs_neg]
  exact (mul_le_mul hquiet hcoeff (abs_nonneg _) ((abs_nonneg _).trans hquiet)).trans_eq (by ring)

theorem exists_bound {Cf Qs Cs Qp Cp Ce Cy Cv B U:ℝ} (hf:0≤Cf) (hQs:0≤Qs) (hCs:0≤Cs)
    (hQp:0≤Qp) (hCp:0≤Cp) (he:0≤Ce) (hy:0≤Cy) (hv:0≤Cv) (hB:0≤B) (hU:0≤U) :
    ∃M≥(1:ℝ),∀{q L κ Λ t:ℝ} {n N:ℕ} (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
      (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:BootstrapRegimeComparison.Graphs n),
      let p:=fun b=>actualParameters q L (μ b) n (Φ (Fin.last n) b) t
      let w:=ReferenceBox.width q L n
      let x:=positionRatio q L n
      let age:=t/tau q L n
      let xi:=‖x⁻¹ • ((p 1).2.2-(p 0).2.2)‖
      let E:=coordinateMaximum q L κ Λ μ n Φ G t
      let P:=feedback w x Ce age xi ‖p 1-p 0‖ E (eta q L n)
      let RS:=shapeTerms q L t n N Ω μ Φ
      let RP:=phaseTerms q L t n N Ω μ Φ
      let f:=epsilon q L n*(1+age)^4
      0≤t → 0≤epsilon q L n → (∀b:Fin 2,(p b).1∈smallSaddleBox) → |(p 0).1.2.2|≤B*w →
      (∀b:Fin 2,(∑ i:Fin 4,CorrectedEnergyStatic.variance (μ b n i t))≤8*Cv*(a q L n)^2) →
      FineWeightedRemainderData Cf Qs Cs Ce Cy q L κ Λ t n N Ω μ Φ G →
      FinePhaseRemainderData Qp Cp Ce Cy q L κ Λ t n N Ω μ Φ G →
      ‖RS.2‖+|RP.2|≤U*f →
      |stableCorrection (p 1) (p 0)+RS.1.2.2|+|RS.1.1|+|RP.1|≤M*(P+f) := by
  obtain ⟨Ms,hMs,hs⟩:=price_le hQs hCs (show 0≤8448*(Cf*‖CenteredChart.axesCLM‖) by positivity) hv he hy
  obtain ⟨Mp,hMp,hp⟩:=price_le hQp hCp (show 0≤33792*‖CenteredChart.axesCLM‖ by positivity) hv he hy
  obtain ⟨b,hb,hcol⟩:=SourceSaddleRateDifference.exists_bound
  let M:=1+2*Ms+Mp+b*B+2*U
  have hM:1≤M:=by dsimp only [M];linarith only [hMs,hMp,mul_nonneg (zero_le_one.trans hb) hB,hU]
  refine ⟨M,hM,?_⟩
  intro q L κ Λ t n N Ω μ Φ G p w x age xi E P RS RP f ht hε hbox hquiet hVar hS hP hupper
  let a0:=tau q L n*Scales.h L^beta q
  have ha0:0≤a0:=mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)
  have haw:a0≤w:=le_add_of_nonneg_right (sq_nonneg _)
  have hage:0≤age:=div_nonneg ht (tau_pos q L n).le
  have hF:0≤f:=mul_nonneg hε (by dsimp only [age];positivity)
  have hE:0≤E:=NNReal.coe_nonneg _
  have hP0:0≤P:=BootstrapTriangularPrice.nonneg (ha0.trans haw) he hage (norm_nonneg _) (norm_nonneg _) hE
  have hs₀:=shape_price hf hQs he hv Ω μ Φ G hS (w:=1) ⟨zero_le_one,le_rfl⟩ (H:=age) le_rfl hVar (X:=xi) le_rfl
  have hp₀:=phase_price hQp he hv Ω μ Φ G hP (w:=1) ⟨zero_le_one,le_rfl⟩ (H:=age) le_rfl hVar (X:=xi) le_rfl
  simp only [one_mul] at hs₀ hp₀
  have hs':‖RS.1‖≤Ms*P+‖RS.2‖:=hs₀.trans (hs ha0 haw hage (norm_nonneg _) (norm_nonneg _) hE)
  have hp':|RP.1|≤Mp*P+|RP.2|:=hp₀.trans (hp ha0 haw hage (norm_nonneg _) (norm_nonneg _) hE)
  have hQ:=correction (p 1) (p 0) hquiet (hcol _ (hbox 1) _ (hbox 0)).2.1
  have hw0:=ha0.trans haw
  have hx0:0≤xi:=norm_nonneg _
  have hfirst:w*‖p 1-p 0‖≤P:=by
    apply (mul_le_mul (le_mul_of_one_le_right (ha0.trans haw) (le_add_of_nonneg_right hage))
      (le_add_of_nonneg_right hE) (norm_nonneg _) (mul_nonneg hw0 (add_nonneg zero_le_one hage))).trans
    dsimp only [P,feedback]
    exact (le_add_of_nonneg_right (show 0≤x^2*(Ce*x^2*age*xi+xi^2) by positivity)).trans (le_add_of_nonneg_right (sq_nonneg _))
  have hcorr:=hQ.trans (mul_le_mul_of_nonneg_left hfirst (mul_nonneg (zero_le_one.trans hb) hB))
  have hV:|RS.1.2.2|≤‖RS.1‖:=(norm_snd_le RS.1.2).trans (norm_snd_le RS.1)
  have hA:|RS.1.1|≤‖RS.1‖:=norm_fst_le RS.1
  have htotal:=(abs_add_le (stableCorrection (p 1) (p 0)) RS.1.2.2).trans (add_le_add hcorr hV)
  have hpc:b*B+2*Ms+Mp≤M:=by dsimp only [M];linarith only [hU]
  have hfc:2*U≤M:=by dsimp only [M];linarith only [hMs,hMp,mul_nonneg (zero_le_one.trans hb) hB]
  nlinarith only [htotal,hA,hs',hp',hupper,abs_nonneg RP.2,
    mul_le_mul_of_nonneg_right hpc hP0,mul_le_mul_of_nonneg_right hfc hF]

end EulerLean.Patch.BootstrapReceiverTriangularResidual
