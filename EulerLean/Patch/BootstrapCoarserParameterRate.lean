import EulerLean.Patch.BootstrapCoarserParameterProjection
import EulerLean.Patch.BootstrapCoarserProjectionRows
import EulerLean.Patch.BootstrapCoarserVectorJet
import EulerLean.Patch.BootstrapCoarserSourceWeights
import EulerLean.Patch.ActualCoarseCombinedPayment

/-! The coarser parameter row of (5.10) on the two original Euler histories,
with the true phase of each history and the full elapsed physical age. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoarserParameterRate
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapCoarserGraphHistory HierarchyQuietSelectedLowerCoordinateC1
open SourceNormalizationJetsC1 HierarchyQuietSelectedCoarseComparisonC1 HierarchyQuietSelectedCoarseSlopeC1
open SelectedFullyPaidCoarseSlopeHelper ActualCoarseCombinedPayment ActivatedLargerObserverTailBounds
open scoped ENNReal Topology
open private analyticBound from EulerLean.Patch.BootstrapCoarserGraphHistory
open private exists_coarse_internal_quadratic_payment coarse_rhs_export from EulerLean.Patch.HierarchyQuietSelectedCoarseComparisonC1
open private HierarchyQuietSelectedCoarseSlopeC1.exists_projection_static
  SelectedNthMeanBallGradientHelper.fine_configuration_given_static SelectedFullyPaidCoarseSlopeHelper.gradient_budget_le
  from EulerLean.Patch.HierarchyQuietSelectedCoarseSlopeC1

private def total (a b c d:ℝ) : ℝ := 1+|a|+|b|+|c|+|d|

private theorem collect (a b c d x y z w:ℝ) (hx:0≤x) (hy:0≤y) (hz:0≤z) (hw:0≤w) :
    a*x+b*y+c*z+d*w≤total a b c d*(x+y+z+w) := by
  have leT (v:ℝ) (hv:v∈([a,b,c,d]:List ℝ)):v≤total a b c d:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with hv|hv|hv|hv <;> rw [hv] <;> unfold total <;> linarith only
      [le_abs_self a,le_abs_self b,le_abs_self c,le_abs_self d,abs_nonneg a,abs_nonneg b,abs_nonneg c,abs_nonneg d]
  rw [mul_add,mul_add,mul_add]
  gcongr <;> apply leT <;> simp

def Bound {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (κ:ℝ) (K:Parameters) (M:ℝ) (n:ℕ) (Φ:Phases n) (G:Graphs n) (j:Fin n) (te s Tail:ℝ) : Prop :=
  let τ:=tau q L n
  let μ:=canonicalTags h
  let t:=time te τ s
  let P:=fun mode z=>actualParameters q L (μ mode) j (Φ j.castSucc mode) (time te τ z)
  let D:=fun z=>P 1 z-P 0 z
  let E:=coordinateMaximum q L κ K.Λ μ n Φ G t
  let F:=‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖
  let B:=M*((τ/tau q L j+τ*Scales.h L^beta q)*E+(positionRatio q L n)^3*F+(eta q L n)^2+Tail)
  HasDerivAt D (deriv D s) s ∧ ‖deriv D s‖≤B ∧
    ∀ε>0,∀ᶠ v:ℝ in 𝓝[>] 0,(‖D (s+v)‖-‖D s‖)/v<B+ε

theorem eventually_on_prefix :
    ∃M:Parameters→ℝ→ℝ,(∀K V,1≤M K V) ∧ ∀{q:ℝ},3≤q → ∀C:BootstrapRegimeGeometry.Constants,C.positive →
      ∀ᶠ L:ℝ in atTop,∀{H T κ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {hκ:0<κ}
        {K:Parameters} {B:BootstrapRegimeComparison.Constants} {r:Reference} {Φ:Phases n} {G:Graphs n},
        Regime C B r h H → K.valid κ →
        2*C.hStar≤1/16 → C.δstar≤1/16 → T∈Icc (0:ℝ) H →
        inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T → PhaseData h n Φ T → Data h hκ K n T G →
        ∀j:Fin n,∀te s:ℝ,let t:=time te (tau q L n) s
        t∈Ioo (0:ℝ) T → (∀k:Fin n,t/tau q L k≤K.τStar) → ∀Tail≥(0:ℝ),
        ActualCoarseAlignedCenterPreliminaryPayment.tail q L t (fun _=>N) n (canonicalTags h) 16 96≤Tail →
        Bound h κ K (M K C.Crot) n Φ G j te s Tail := by
  obtain ⟨Cs,hCs,Cp,hCp,Cc,hCc,hNth⟩:=HierarchyQuietSelectedCoarseSlopeC1.exists_projection_static
  obtain ⟨Ci,Cqs,Cqp,hi,hqs,hqp,hInternal⟩:=exists_coarse_internal_quadratic_payment
  obtain ⟨Cl,hl₁,hCols⟩:=SourcePhaseRateDifference.exists_bound
  obtain ⟨Csh,hsh,Cph,hph,Ca,ha₁,hProj⟩:=BootstrapCoarserProjectionRows.eventually_on_prefix
  obtain ⟨Cf,hf₁,hGrad⟩:=BootstrapCoarserGradientComparison.eventually_on_prefix
  obtain ⟨_,_,hLower⟩:=BootstrapLowerGraphComparison.projections
  let M (K:Parameters) (Cv:ℝ):=total (rowFeedback analyticBound K.Cg K.Cy Csh Cph Ca K.Cpatch Cs Cp Cc Ci Cqs Cqp Cl)
    (4*Cc*(16*(Cs+Cp)+64)+256*(Ca+K.Cpatch+2)*K.Cg*Cf)
    (16*Cv*(1408*(Cs+Cp)+5632)+90112*(Ca+K.Cpatch+2)*K.Cg*Cv)
    (Cs+Cp+4+4*(Ca+K.Cpatch+2)*K.Cg)
  refine ⟨M,fun K Cv=>?_,?_⟩
  · dsimp only [M,total]
    linarith only [abs_nonneg (rowFeedback analyticBound K.Cg K.Cy Csh Cph Ca K.Cpatch Cs Cp Cc Ci Cqs Cqp Cl),
      abs_nonneg (4*Cc*(16*(Cs+Cp)+64)+256*(Ca+K.Cpatch+2)*K.Cg*Cf),
      abs_nonneg (16*Cv*(1408*(Cs+Cp)+5632)+90112*(Ca+K.Cpatch+2)*K.Cg*Cv),
      abs_nonneg (Cs+Cp+4+4*(Ca+K.Cpatch+2)*K.Cg)]
  intro q h3 C hC
  filter_upwards [eventually_scale_admissible h3,BootstrapChartMaterial.eventually_chart_margins (r:=1/2) h3 (le_rfl:(0:ℝ)≤0) hC.1 (by norm_num),
    SourceEtaSmall.eventually_all_small h3 zero_lt_one,hGrad h3,hProj h3 C hC,
    BootstrapCoarserVectorJet.eventually_on_prefix h3 C hC] with L hl hrad hη hgrad hproj hjet
  intro H T κ N n hq h hκ K B r Φ G hg hK hu hδ hT hc hΦ hG j te s t ht hclock Tail ht0 htail
  let μ:=canonicalTags h
  let Ω:=fun mode=>(h.evolution mode).vorticity
  let τ:=tau q L n
  let E:=coordinateMaximum q L κ K.Λ μ n Φ G t
  let F:=‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖
  have hn:=(hc.resolve_left (by decide)).1.le
  have ht':=Ioo_subset_Icc_self ht
  have htH:t∈Icc (0:ℝ) H:=⟨ht.1.le,ht.2.le.trans hT.2⟩
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1.le,htH.2.trans hg.2.2.choose_spec.2.1.1.2⟩
  have one (b:Fin 2):=on_unit h h3 b
  have disk (b:Fin 2) (k:ℕ) (i:Fin 4):=disk_properties h b k i
  have rows:=(BootstrapNativeParameterJets.on_chart hg hl.1 hl.2 hu hδ hT hc hΦ).1
  have fine:FineConfigurationData Cc q L T n μ Φ:=fun u hmem=>
    SelectedNthMeanBallGradientHelper.fine_configuration_given_static hNth q L n μ Φ u (rows (Fin.last n) u hmem)
  have hFull:=hjet hg hu hδ hT hc hΦ hG j t ht (hclock j) te s rfl
  have hActual:=(hLower hg hK.1 hl.1 hl.2 hu hδ hT hc hΦ hG).1
  obtain ⟨_,common,shape,phase⟩:=hproj hg hK hu hδ hT hc hΦ hG
  obtain ⟨_,_,_,_,_,point,_⟩:=hG.1.1
  have hvalid:=hK
  obtain ⟨hy,_,_,_,_,_,hpatch,_,_,_,hcg,_⟩:=hvalid
  have hM:0≤analyticBound:=by norm_num [analyticBound]
  have hv:=hC.2.2.2.2.2.2.2.2.1.le
  have htau:=tau_pos q L n
  have hTail:tailWeight q L t N n (μ 0)+tailWeight q L t N n (μ 1)≤Tail:=by
    simpa only [ActualCoarseAlignedCenterPreliminaryPayment.tail,Fin.sum_univ_two,tailWeight] using htail
  have hvar (b:Fin 2):(∑i:Fin 4,variance (μ b n i t))≤8*C.Crot*(a q L n)^2:=by
    simpa only [show 4*(2*C.Crot)=8*C.Crot by ring] using BootstrapChartMaterial.chart_variance hg b hn htH
      (BootstrapCoarserCharts.charts_on_prefix hc le_rfl ht.2.le b)
  have hPaid:=BootstrapCoarserParameterProjection.at_time hCs hCp hCc hNth (coarse_rhs_export hInternal)
    (zero_le_one.trans hi) (zero_le_one.trans hl₁) hqs.le hqp.le (zero_le_one.trans hy) hM (zero_le_one.trans hcg)
    h3 hl.1 hl.2 hC.1 hC.2.1.le j hn Ω (fun b=>(one b).1) μ (initial h) (fun b k _ i=>((one b).2.2 k i).1)
    (fun b k _ i=>(disk b k i).1 1) (fun b k _ i=>(disk b k i).1 ⊤) (fun b k _ i=>Eventually.of_forall (disk b k i).2.1)
    (fun b k _ i=>(disk b k i).2.2.1) ht (fun _=>ht1) (show time te τ s=t from rfl)
    (fun b=>reference h b t) (fun b k hkn i=>BootstrapChartMaterial.macro_carrier hg b htH hkn i)
    (by linarith only [hrad.2.2.2 j]) Φ G (fun p hp z hz=>(hCols p hp z hz).2) hFull (fun b=>(rows j.castSucc t ht' b).2)
    hActual common shape phase (point j) hclock
  have hGp:=SelectedFullyPaidCoarseSlopeHelper.gradient_budget_le (M:=analyticBound) (Csh:=Csh) (Cph:=Cph)
    (Cs:=Cs) (Cp:=Cp) (Cc:=Cc) (Ccentral:=Ci) (CqShape:=Cqs) (CqPhase:=Cqp) (Clinear:=Cl) (zero_le_one.trans hcg) (zero_le_one.trans ha₁)
    (zero_le_one.trans hpatch) μ Φ G (hgrad hg hK hu hδ hT hc hΦ hG) j ht' hclock
  have hRp:=gradient_budget (κ:=κ) (Λ:=K.Λ) hM (zero_le_one.trans hcg) (zero_le_one.trans hy)
    hsh.le hph.le (zero_le_one.trans ha₁) (zero_le_one.trans hpatch) hCs.le hCp.le (zero_le_one.trans hCc)
    (zero_le_one.trans hi) hqs.le hqp.le (zero_le_one.trans hl₁) (zero_le_one.trans hf₁) hv ht0
    μ Φ G fine j ht' (hη.2 j).2.2.le hvar hTail
  have hE:0≤E:=by unfold E coordinateMaximum;positivity
  have hX:0≤(τ/tau q L j+τ*Scales.h L^beta q)*E:=mul_nonneg (add_nonneg
    (div_nonneg htau.le (tau_pos q L j).le) (mul_nonneg htau.le (Real.rpow_nonneg (h_pos L).le _))) hE
  have hF:0≤(positionRatio q L n)^3*F:=mul_nonneg (pow_nonneg (positionRatio_pos q L n).le _) (norm_nonneg _)
  have hprice:rowPrice q L analyticBound K.Cg K.Cy Csh Cph Ca K.Cpatch Cs Cp Cc Ci Cqs Cqp Cl Cf C.Crot n j E F Tail≤
      M K C.Crot*((τ/tau q L j+τ*Scales.h L^beta q)*E+(positionRatio q L n)^3*F+(eta q L n)^2+Tail):=by
    have hsum:=collect (rowFeedback analyticBound K.Cg K.Cy Csh Cph Ca K.Cpatch Cs Cp Cc Ci Cqs Cqp Cl)
      (4*Cc*(16*(Cs+Cp)+64)+256*(Ca+K.Cpatch+2)*K.Cg*Cf)
      (16*C.Crot*(1408*(Cs+Cp)+5632)+90112*(Ca+K.Cpatch+2)*K.Cg*C.Crot)
      (Cs+Cp+4+4*(Ca+K.Cpatch+2)*K.Cg) _ _ _ _ hX hF (sq_nonneg (eta q L n)) ht0
    simpa only [M,rowPrice,mul_assoc,τ] using hsum
  have hp:=hGp.trans (hRp.trans hprice)
  refine ⟨hFull.2.2.2.2.1.differentiableAt.hasDerivAt,hPaid.1.trans hp,?_⟩
  intro e he
  filter_upwards [hPaid.2 e he] with v hh
  exact hh.trans_le (add_le_add hp le_rfl)

end EulerLean.Patch.BootstrapCoarserParameterRate
