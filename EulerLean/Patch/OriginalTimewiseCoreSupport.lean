import EulerLean.Patch.OriginalOrdinaryArcStages
import EulerLean.Patch.HierarchyQuietSelectedCurrentConcentrationC1
import EulerLean.Patch.SourceCenteredCarrierScalingC1
import EulerLean.Patch.SourceEssentialSupport
import EulerLean.Scales.SourceEtaSmall

/-! Physical quantitative core support from the actual original-age concentration
packets. Essential support is used for arbitrary a.e. density representatives. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalTimewiseCoreSupport
open Set Filter MeasureTheory Euler Vortex CorrectedEnergyStatic ClusterCorrectedTransport
open CanonicalSpatialRescaling SourceNormalizationJetsC1
open scoped ENNReal Topology

def CoreAt (q L C : ℝ) (n : ℕ) (μ : Plane→ℝ) : Prop :=
  (∀ᵐ x∂(volume:Measure Plane),x∉Metric.closedBall (center μ)
    (C*Scales.d q L n*(Scales.eta q L n)^(1/45:ℝ)) → μ x=0) ∧
  SourceEssentialSupport.essentialSupport μ⊆Metric.closedBall (center μ)
    (C*Scales.d q L n*(Scales.eta q L n)^(1/45:ℝ))

private theorem physical {q L C r : ℝ} {n:ℕ} {μ:Plane→ℝ}
    (hTop:MemLp μ ⊤ volume) {b:Plane} {R:ℝ}
    (hCarrier:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall b R→μ x=0)
    (hNorm:∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center (density (Scales.d q L n) 1 μ)) r→
      density (Scales.d q L n) 1 μ y=0)
    (hr:r≤C*(Scales.eta q L n)^(1/45:ℝ)) : CoreAt q L C n μ := by
  have h:=((SourceCenteredCarrierScalingC1.properties (Scales.d_pos q L n) hTop hCarrier).2.2.2).mpr hNorm
  have hs:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center μ)
      (C*Scales.d q L n*(Scales.eta q L n)^(1/45:ℝ))→μ x=0 := by
    filter_upwards [h] with x hx hout
    apply hx
    intro hin
    exact hout (Metric.closedBall_subset_closedBall (by nlinarith only [mul_le_mul_of_nonneg_left hr (Scales.d_pos q L n).le]) hin)
  exact ⟨hs,SourceEssentialSupport.support_subset_closed hTop.aestronglyMeasurable Metric.isClosed_closedBall hs⟩

theorem mono {q L C D:ℝ} {n:ℕ} {μ:Plane→ℝ} (h:CoreAt q L C n μ) (hCD:C≤D) : CoreAt q L D n μ := by
  have hR:C*Scales.d q L n*(Scales.eta q L n)^(1/45:ℝ)≤D*Scales.d q L n*(Scales.eta q L n)^(1/45:ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD (Scales.d_pos q L n).le) (Real.rpow_nonneg (Scales.eta_pos q L n).le _)
  refine ⟨?_,h.2.trans (Metric.closedBall_subset_closedBall hR)⟩
  filter_upwards [h.1] with x hx hout
  exact hx (fun hin=>hout (Metric.closedBall_subset_closedBall hR hin))

theorem from_concentration {q L tin S C r:ℝ} {n:ℕ} {μ:Fin 4→ℝ→Plane→ℝ} {un:ℝ→Plane→Plane}
    (hCon:HierarchySourceConcentrationC1.Concentration (Scales.eta q L n) r C S
      (SourceNormalizationExteriorC1.components tin (Scales.tau q L n) (Scales.d q L n) μ) un)
    (s:ℝ) (hs:s∈Icc (0:ℝ) S) (i:Fin 4)
    (hTop:MemLp (μ i (time tin (Scales.tau q L n) s)) ⊤ volume) {b:Plane} {R:ℝ}
    (hCarrier:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall b R→μ i (time tin (Scales.tau q L n) s) x=0) :
    CoreAt q L (C*(2:ℝ)^(2/5:ℝ)) n (μ i (time tin (Scales.tau q L n) s)) := by
  have h:=hCon.1 s hs i
  exact physical hTop hCarrier h.2.2.2.2.2.2.1 (by simpa only [mul_assoc] using h.2.2.2.2.2.2.2.1)

theorem from_arc_concentration {q L tin S C r:ℝ} {n:ℕ} {μ:Fin 4→ℝ→Plane→ℝ} {un:ℝ→Plane→Plane}
    (hCon:HierarchySourceArcConcentrationC1.Concentration (Scales.eta q L n) r C
      (tin/Scales.tau q L n) S (SourceNormalizationExteriorC1.components tin (Scales.tau q L n) (Scales.d q L n) μ) un)
    (s:ℝ) (hs:s∈Icc (0:ℝ) S) (i:Fin 4)
    (hTop:MemLp (μ i (time tin (Scales.tau q L n) s)) ⊤ volume) {b:Plane} {R:ℝ}
    (hCarrier:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall b R→μ i (time tin (Scales.tau q L n) s) x=0) :
    CoreAt q L (C*(2:ℝ)^(2/5:ℝ)) n (μ i (time tin (Scales.tau q L n) s)) := by
  have h:=hCon.1 s hs i
  exact physical hTop hCarrier h.2.2.2.2.2.2.1 (by simpa only [mul_assoc] using h.2.2.2.2.2.2.2.1)

theorem from_outgoing {q L T tin S rn ap Rpair Cpair Cstar K E:ℝ} {N n:ℕ}
    {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ} {u:ℝ→VortexState} {qrot:Circle}
    (hq:3≤q) (hL:0≤L) (hC:0≤Cpair) (htin:0≤tin)
    (hOut:MatchedTriggeredOutgoingImpulse.OutgoingStageData q L T tin S rn ap Rpair Cpair Cstar K E N n Ω μ u qrot)
    (s:ℝ) (hs:s∈Icc (0:ℝ) S) (hTime:time tin (Scales.tau q L n) s≤1) (i:Fin 4)
    (hTop:MemLp (μ n i (time tin (Scales.tau q L n) s)) ⊤ volume) {b:Plane} {R:ℝ}
    (hCarrier:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall b R→μ n i (time tin (Scales.tau q L n) s) x=0) :
    CoreAt q L (Cpair*(2:ℝ)^(2/5:ℝ)) n (μ n i (time tin (Scales.tau q L n) s)) := by
  obtain ⟨P02,B02,P13,B13,h⟩:=hOut
  have hp:=(h.2.2.1 s hs).2 i
  have hAge:tin/Scales.tau q L n+s≤(Scales.eta q L n)^(-1/2:ℝ) := by
    calc _=(time tin (Scales.tau q L n) s)/Scales.tau q L n := by unfold time;field_simp [(Scales.tau_pos q L n).ne']
         _≤1/Scales.tau q L n := div_le_div_of_nonneg_right hTime (Scales.tau_pos q L n).le
         _≤_ := Scales.inv_tau_le_eta_neg_half hq hL n
  have hη:Scales.eta q L n≤1 := (Scales.SourceEtaSmall.eta_le_etaStar hq hL n).trans (Scales.etaStar_le_one hq hL)
  have hBound:=mul_le_mul_of_nonneg_left (SupportScale.polynomialRadius_le (Scales.eta_pos q L n) hη
    (add_nonneg (div_nonneg htin (Scales.tau_pos q L n).le) hs.1) hAge) hC
  exact physical hTop hCarrier hp.2.2.2.1 (by simpa only [mul_assoc] using hBound)

/-- Current and dormant concentration keep physical zero as the clock origin. -/
theorem from_current {q L δ rn c C Cfr hStar sEnt tin S:ℝ} {n:ℕ}
    {Ω:Fin 2→ℝ→Plane→ℝ} {μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ}
    (hCur:HierarchyQuietSelectedCurrentConcentrationC1.CurrentConcentrationData
      q L δ rn c C Cfr hStar sEnt tin S n Ω μ)
    (hT:0<tin+Scales.tau q L n*S) (t:ℝ) (ht:t∈Icc (0:ℝ) (tin+Scales.tau q L n*S)) (i:Fin 4)
    (hTop:MemLp (μ 1 n i t) ⊤ volume) {b:Plane} {R:ℝ}
    (hCarrier:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall b R→μ 1 n i t x=0) :
    CoreAt q L (C*(2:ℝ)^(2/5:ℝ)) n (μ 1 n i t) := by
  have hCon:=(hCur.2.2.2.2 hT).1
  have hs:t/Scales.tau q L n∈Icc (0:ℝ) ((tin+Scales.tau q L n*S)/Scales.tau q L n) :=
    ⟨div_nonneg ht.1 (Scales.tau_pos q L n).le,div_le_div_of_nonneg_right ht.2 (Scales.tau_pos q L n).le⟩
  have he:time 0 (Scales.tau q L n) (t/Scales.tau q L n)=t := by
    unfold time;rw [zero_add,mul_div_cancel₀ _ (Scales.tau_pos q L n).ne']
  simpa only [he] using from_concentration hCon (t/Scales.tau q L n) hs i
    (by simpa only [he] using hTop) (by simpa only [he] using hCarrier)

/-- The entire fixed measured arc supplies its genuine inherited-age carrier. -/
theorem from_full_arc {q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K δ rn ap
    Rpair Cpair Cgrowth target T ta θ:ℝ} {uRef uOut:ℝ→VortexState} {qSection:Circle}
    {N k:ℕ} {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ}
    (hArc:OriginalOrdinaryArcStages.FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K δ rn ap
      Rpair Cpair Cgrowth target T ta θ uRef uOut qSection N k Ω μ)
    (s:ℝ) (hs:s∈Icc (0:ℝ) Tplus) (i:Fin 4)
    (hTop:MemLp (μ (k+1) i (time ta (Scales.tau q L (k+1)) s)) ⊤ volume) {z:Plane} {R:ℝ}
    (hCarrier:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall z R→μ (k+1) i (time ta (Scales.tau q L (k+1)) s) x=0) :
    CoreAt q L (CArc*(2:ℝ)^(2/5:ℝ)) (k+1) (μ (k+1) i (time ta (Scales.tau q L (k+1)) s)) :=
  from_arc_concentration hArc.1 s hs i hTop hCarrier

/-- The genuine disk at physical zero includes the finest initially outgoing tag. -/
theorem initial_disk {q L:ℝ} (hq:3≤q) (hL:0≤L) (n:ℕ) (b:Plane) :
    CoreAt q L 1 n (InitialClusterEnergy.translatedDensity (Scales.a q L n) b) := by
  have hη:Scales.eta q L n≤1 := (Scales.SourceEtaSmall.eta_le_etaStar hq hL n).trans (Scales.etaStar_le_one hq hL)
  have hp:Scales.eta q L n≤(Scales.eta q L n)^(1/45:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (Scales.eta_pos q L n) hη (by norm_num : (1/45:ℝ)≤1)
  have hr:Scales.a q L n≤1*Scales.d q L n*(Scales.eta q L n)^(1/45:ℝ) := by
    simpa only [Scales.a,one_mul] using mul_le_mul_of_nonneg_left hp (Scales.d_pos q L n).le
  have hs:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
      (center (InitialClusterEnergy.translatedDensity (Scales.a q L n) b))
      (1*Scales.d q L n*(Scales.eta q L n)^(1/45:ℝ))→InitialClusterEnergy.translatedDensity (Scales.a q L n) b x=0 := by
    apply Eventually.of_forall
    intro x hx
    apply InitialClusterEnergy.translatedDensity_zero_of_notMem
    intro hin
    apply hx
    rw [InitialClusterEnergy.center_translatedDensity (Scales.a_pos q L n)]
    exact Metric.closedBall_subset_closedBall hr (Metric.ball_subset_closedBall hin)
  exact ⟨hs,SourceEssentialSupport.support_subset_closed
    (InitialClusterEnergy.memLp_translatedDensity (Scales.a q L n) b ⊤).aestronglyMeasurable Metric.isClosed_closedBall hs⟩

/-- For the actual continuous flow these are bounds on EVERY essential initial
label, not pointwise support claims for arbitrary null-set representatives. -/
theorem all_labels {q L C T:ℝ} {n:ℕ} {u X Y:ℝ→Plane→Plane}
    (hFlow:Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (hTr:Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀:AEStronglyMeasurable μ₀ volume) (hX:∀t∈Icc (0:ℝ) T,Continuous (X t))
    (h:∀t∈Icc (0:ℝ) T,CoreAt q L C n (μ t)) :
    ∀t∈Icc (0:ℝ) T,X t '' SourceEssentialSupport.essentialSupport μ₀⊆Metric.closedBall (center (μ t))
      (C*Scales.d q L n*(Scales.eta q L n)^(1/45:ℝ)) :=
  SourceEssentialSupport.image_subset_closed_at_every_time hFlow hTr hμ₀ hX
    (fun _ _=>Metric.isClosed_closedBall) (fun t ht=>(h t ht).1)

/-- Genuine original tag transport supplies the adapter's finite carrier and Top;
no quantitative small core is assumed to obtain these qualitative inputs. -/
theorem original_carrier {q L B:ℝ} {N:ℕ} {hq:1<q}
    (p:QuietHierarchyEulerParameterFamily.Parameters q L B N) (v:VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (hTag:TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ:ℝ) (n:ℕ) (hn:n≤N)
    (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (i:Fin 4) :
    let μ:=TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    MemLp (μ n i t) ⊤ volume ∧ ∃ R:ℝ,0≤R ∧
      (∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (μ n i t)) R→μ n i t x=0) := by
  obtain ⟨hF,hΩ,h1,hTop,_,hTr,hProps,_⟩:=TriggeredHierarchyFiniteTagDataC1.properties p v hTag ψ
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let F:=IntervalContinuousFlow.forward 1 (fun s=>canonicalVelocity ((e ψ).vorticity s))
  let R:=SourceSupportRadiusContinuity.rawRadius (μ₀ n) F (centers (μ n)) t
  have hp:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L n) hF hΩ h1 hTop (μ n) (μ₀ n) (hTr n)
    (fun j=>(hProps n hn j).1) (fun j=>(hProps n hn j).2.1) (fun j=>(hProps n hn j).2.2.1)
    (fun j=>(hProps n hn j).2.2.2.1) (fun j=>(hProps n hn j).2.2.2.2.1)
    (fun j=>(hProps n hn j).2.2.2.2.2) (Scales.R L n:Plane)
  have hR:0≤R:=SourceSupportRadiusContinuity.rawRadius_nonneg _ _ _ _
  exact ⟨(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hF (hTr n i) (hProps n hn i).2.1 t ht).1,
    R,hR,(((hp.2.2.2.2.1 t ht R hR).mp le_rfl) i)⟩

/-- Closed outgoing queries, including the top's physical zero, on the actual
original tagged family. All regularity/finite-carrier inputs are derived. -/
theorem original_outgoing {q L B T tin S rn ap Rpair Cpair Cstar K E:ℝ} {N n:ℕ} {hq₀:1<q}
    (hq:3≤q) (hL:0≤L) (hC:0≤Cpair) (htin:0≤tin)
    (p:QuietHierarchyEulerParameterFamily.Parameters q L B N) (v:VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (hTag:TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ:ℝ) (hn:n≤N)
    {u:ℝ→VortexState} {qrot:Circle}
    (hOut:MatchedTriggeredOutgoingImpulse.OutgoingStageData q L T tin S rn ap Rpair Cpair Cstar K E N n
      (e ψ).vorticity (TriggeredHierarchyFiniteTagDataC1.tag p v e ψ) u qrot)
    (s:ℝ) (hs:s∈Icc (0:ℝ) S) (hTime:time tin (Scales.tau q L n) s≤1) :
    ∀i:Fin 4,CoreAt q L (Cpair*(2:ℝ)^(2/5:ℝ)) n
      (TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i (time tin (Scales.tau q L n) s)) := by
  intro i
  have ht:time tin (Scales.tau q L n) s∈Icc (0:ℝ) 1:=
    ⟨add_nonneg htin (mul_nonneg (Scales.tau_pos q L n).le hs.1),hTime⟩
  obtain ⟨hTop,R,_,hCarrier⟩:=original_carrier p v hTag ψ n hn _ ht i
  exact from_outgoing hq hL hC htin hOut s hs hTime i hTop hCarrier

end EulerLean.Patch.OriginalTimewiseCoreSupport
