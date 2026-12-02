import EulerLean.Patch.HierarchyQuietSelectedTriggeredInitializationC1
import EulerLean.Patch.HierarchySourceCurrentWeightedDefectC1
import EulerLean.Patch.SpatialDensityMoments
import EulerLean.Vortex.SourceSaddleRateDifference
import EulerLean.Scales.ReferenceBoxSmall

/-! Actual quiet expanding-rate lower bound.
One universal derivative coefficient precedes q/B, and one all-later scale
threshold precedes every cutoff and given quiet family. Actual first moments
identify normalized centers before the quiet U bound is transferred.
The ENTIRE given QuietData is retained, with no new selector or phase.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedQuietExpandingRateHelper
open Set Filter MeasureTheory Euler Vortex ConfigurationField CanonicalSpatialRescaling
open CorrectedEnergyStatic QuietHierarchyEulerParameterFamily
open HierarchyQuietSelectedTriggeredInitializationC1
open scoped ENNReal Topology

/-- OUTPUT only: the original quiet packet precedes the new expanding row. -/
def QuietExpandingRateData (Cb q L B δ r C:ℝ) (N:ℕ) {hq0:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq0 (initial q L B p))
    (pquiet:Parameters q L B N):Prop:=
  QuietData q L B δ r C N eQ pquiet ∧
  ∀n:Fin (N+1),∀t∈Icc (0:ℝ) 1,
    let μ:=QuietHierarchyInitialCarrier.tag eQ pquiet
    let γ:=HierarchySourceCurrentWeightedDefectC1.axes q L n μ t
    let pQ:SourceSaddleRateDifference.Shape:=
      (Intrinsic.A γ.1.1 γ.1.2,ActualSaddle.U γ.1.1 γ.1.2,ActualSaddle.V γ.1.1 γ.1.2)
    (∀i,Integrable (fun x:Plane=>μ n i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L n) 1 (μ n i t) x • x) volume ∧
      center (density (Scales.d q L n) 1 (μ n i t))=normalizedCenters eQ pquiet t n i) ∧
    pQ∈smallSaddleBox ∧
    |pQ.2.1|≤|B| * Scales.ReferenceBox.width q L n ∧
    Cb*|pQ.2.1|≤1/16 ∧
    ∀pTrig∈smallSaddleBox,lambda/2≤SourceSaddleRateDifference.effectiveRate pTrig pQ

theorem exists_quiet_expanding_rate : ∃Cb:ℝ,1≤Cb ∧
    ∀{q:ℝ},3≤q→∀B:ℝ,∃L0:ℝ,∀L:ℝ,L0≤L→
      (0<L ∧ ∀n:ℕ,(Cb*|B|)*Scales.ReferenceBox.width q L n<1/16) ∧
      ∀{δ r C:ℝ}{N:ℕ}{hq0:1<q},
      ∀(eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq0 (initial q L B p))
        (pquiet:Parameters q L B N),QuietData q L B δ r C N eQ pquiet→
      QuietExpandingRateData Cb q L B δ r C N eQ pquiet:=by
  obtain ⟨Cb,hCb,hCoefficient⟩:=SourceSaddleRateDifference.exists_bound
  refine ⟨Cb,hCb,?_⟩
  intro q hq B
  have hCb0:0≤Cb:=zero_le_one.trans hCb
  obtain ⟨L0,hL0⟩:=eventually_atTop.mp (Scales.ReferenceBox.eventually_all_small
    (B:=Cb*|B|) hq (mul_nonneg hCb0 (abs_nonneg B)) (show (0:ℝ)<1/16 by norm_num))
  refine ⟨L0,?_⟩
  intro L hL
  have hSmall:=hL0 L hL
  refine ⟨hSmall,?_⟩
  intro δ r C N hq0 eQ pquiet hQuiet
  refine ⟨hQuiet,?_⟩
  intro n t ht
  dsimp only
  let μ:=QuietHierarchyInitialCarrier.tag eQ pquiet
  let γ:=HierarchySourceCurrentWeightedDefectC1.axes q L n μ t
  let pQ:SourceSaddleRateDifference.Shape:=
    (Intrinsic.A γ.1.1 γ.1.2,ActualSaddle.U γ.1.1 γ.1.2,ActualSaddle.V γ.1.1 γ.1.2)
  have hn:(n:ℕ)≤N:=Nat.le_of_lt_succ n.isLt
  have hFirst (i:Fin 4):Integrable (fun x:Plane=>μ n i t x • x) volume:=by
    have hm:=(hQuiet.2.2.2.2.1 pquiet n i t ht).2.2.1
    simpa only [μ,QuietHierarchyInitialCarrier.tag,dif_pos hn,radii] using hm
  have hMom (i:Fin 4):
      Integrable (fun x:Plane=>μ n i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L n) 1 (μ n i t) x • x) volume ∧
      center (density (Scales.d q L n) 1 (μ n i t))=normalizedCenters eQ pquiet t n i:=by
    have hf:=SpatialDensityMoments.first_moment (Scales.d_pos q L n) (hFirst i)
    refine ⟨hFirst i,hf.1,?_⟩
    rw [hf.2]
    simp only [μ,QuietHierarchyInitialCarrier.tag,dif_pos hn,normalizedCenters,radii,CorrectedEnergyStatic.center]
  have hm:normalizedCenters eQ pquiet t n=
      (fun i=>center (density (Scales.d q L n) 1 (μ n i t))):=by
    funext i
    exact (hMom i).2.2.symm
  have hBox:γ∈SourceQuietChartClosure.sourceBox:=
    interior_subset (hQuiet.2.2.2.2.2.2.2.2.2.2 t ht n).1
  have hCoordinates:=SourceQuietChartPaths.coordinates hBox
  have hpQ:pQ∈smallSaddleBox:=by
    dsimp only [pQ]
    rw [←hCoordinates.1,←hCoordinates.2.1]
    refine ⟨?_,?_,?_⟩ <;> constructor <;>
      linarith only [(abs_le.mp hCoordinates.2.2.1).1,(abs_le.mp hCoordinates.2.2.1).2,
        (abs_le.mp hCoordinates.2.2.2.1).1,(abs_le.mp hCoordinates.2.2.2.1).2,
        (abs_le.mp hCoordinates.2.2.2.2.1).1,(abs_le.mp hCoordinates.2.2.2.2.1).2]
  have hw:0≤Scales.ReferenceBox.width q L n:=
    add_nonneg (mul_nonneg (Scales.tau_pos q L n).le
      (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) (sq_nonneg _)
  have hUb:|pQ.2.1|≤|B| * Scales.ReferenceBox.width q L n:=by
    have hh:=hQuiet.2.2.2.2.2.2.2.2.2.1 t ht n
    change |ContinuousUnstableObservable.value
      ((CenteredChart.axesCLM (normalizedCenters eQ pquiet t n)).1)|≤_ at hh
    rw [hm] at hh
    change |ContinuousUnstableObservable.value γ.1|≤_ at hh
    change |ActualSaddle.U γ.1.1 γ.1.2|≤_
    rw [←hCoordinates.1]
    exact hh.trans (mul_le_mul_of_nonneg_right (le_abs_self B) hw)
  have hGuard:Cb*|pQ.2.1|≤1/16:=
    (mul_le_mul_of_nonneg_left hUb hCb0).trans
      (by simpa only [mul_assoc] using (hSmall.2 (n:ℕ)).le)
  exact ⟨hMom,hpQ,hUb,hGuard,fun pTrig hpTrig=>
    (hCoefficient pTrig hpTrig pQ hpQ).2.2.2 hGuard⟩

end EulerLean.Patch.SelectedQuietExpandingRateHelper
