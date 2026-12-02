import EulerLean.Patch.WienerClosedProfile
import EulerLean.Patch.WienerPhysicalProfileIdentification

/-!
# Whole-sequence continuity at an actual material-profile endpoint

Source PDF86--87. Actual L1 density convergence and the compact analytic
radius restriction identify EVERY subsequential cluster with the SAME
given endpoint profile. The primary subsubsequence criterion then gives
convergence of the whole smaller-radius sequence, rather than selecting
another endpoint or retaining only one subsequence.

Available radii may vary above a common positive endpoint strip. Their
genuine contractions preserve physical densities before compactness is
used. This proves lower-radius endpoint continuity only; no larger-strip
continuity, corrected-energy estimate or continuation is inferred.
-/

noncomputable section
namespace EulerLean.Patch.WienerProfileEndpointContinuity
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerSlowPhysicalEvolution WienerRadiusRestriction
open scoped Topology
local notation "E"=>Space ℤ

theorem tendsto_restriction {ρ κ η M:ℝ} (hρ:0<ρ) (hrk:ρ<κ) (hη:0<η)
    (hM:M≤1/1024) (g:ℕ→E) (hNorm:∀n,‖g n‖≤M)
    (hReal:∀n,WienerReality.reality (g n)=g n) (hHigh:∀n,WienerProjections.low (g n)=0)
    {G:E} (hG:‖G‖≤1/64) (hGR:WienerReality.reality G=G) (hGH:WienerProjections.low G=0)
    {b:ℕ→Plane} {c:Plane} (hb:Tendsto b atTop (𝓝 c))
    {μ:ℕ→Plane→ℝ} {ν:Plane→ℝ} (hμ1:∀n,MemLp (μ n) 1 volume) (hν1:MemLp ν 1 volume)
    (hμ:∀n,μ n=ᵐ[volume] initialDensity (hρ.trans hrk).le η (b n) (g n))
    (hν:ν=ᵐ[volume] initialDensity (hρ.trans hrk).le η c G)
    (hL:Tendsto (fun n=>(hμ1 n).toLp (μ n)) atTop (𝓝 (hν1.toLp ν))):
    Tendsto (fun n=>radiusOperator hrk.le 1 (g n)) atTop
      (𝓝 (radiusOperator hrk.le 1 G)):=by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨H,hH,hHR,hHH,hνH,φ,_,hφ⟩:=WienerClosedProfile.exists_profile hρ hrk hη hM
    (fun n=>g (ns n)) (fun n=>hNorm (ns n)) (fun n=>hReal (ns n)) (fun n=>hHigh (ns n))
    (hb.comp hns) (fun n=>hμ1 (ns n)) hν1 (fun n=>hμ (ns n)) (hL.comp hns)
  have hID:=WienerPhysicalProfileIdentification.center_and_chart_eq (hρ.trans hrk).le hη
    c c H G (hH.trans (hM.trans (by norm_num))) hG hHH hGH hHR hGR (hνH.symm.trans hν)
  exact ⟨φ,by simpa only [hID.2] using hφ⟩

theorem tendsto_of_available_strips {ρ κ η M:ℝ} (hρ:0<ρ) (hrk:ρ<κ) (hη:0<η)
    (hM:M≤1/1024) {κn:ℕ→ℝ} (hκn:∀n,κ≤κn n)
    (g:ℕ→E) (hNorm:∀n,‖g n‖≤M)
    (hReal:∀n,WienerReality.reality (g n)=g n) (hHigh:∀n,WienerProjections.low (g n)=0)
    {G:E} (hG:‖G‖≤1/64) (hGR:WienerReality.reality G=G) (hGH:WienerProjections.low G=0)
    {b:ℕ→Plane} {c:Plane} (hb:Tendsto b atTop (𝓝 c))
    {μ:ℕ→Plane→ℝ} {ν:Plane→ℝ} (hμ1:∀n,MemLp (μ n) 1 volume) (hν1:MemLp ν 1 volume)
    (hμ:∀n,μ n=ᵐ[volume] initialDensity ((hρ.trans hrk).le.trans (hκn n)) η (b n) (g n))
    (hν:ν=ᵐ[volume] initialDensity (hρ.trans hrk).le η c G)
    (hL:Tendsto (fun n=>(hμ1 n).toLp (μ n)) atTop (𝓝 (hν1.toLp ν))):
    Tendsto (fun n=>radiusOperator (hrk.le.trans (hκn n)) 1 (g n)) atTop
      (𝓝 (radiusOperator hrk.le 1 G)):=by
  let F:ℕ→E:=fun n=>radiusOperator (hκn n) 1 (g n)
  have hFN (n:ℕ):‖F n‖≤M:=
    (WienerChartRadiusCompatibility.norm_radius_le (hκn n) _).trans (hNorm n)
  have hFR (n:ℕ):WienerReality.reality (F n)=F n:=
    WienerChartRadiusCompatibility.preserves_reality (hκn n) _ (hReal n)
  have hFH (n:ℕ):WienerProjections.low (F n)=0:=
    WienerChartRadiusCompatibility.preserves_high (hκn n) _ (hHigh n)
  have hμF (n:ℕ):μ n=ᵐ[volume] initialDensity (hρ.trans hrk).le η (b n) (F n):=by
    have hD:=initialDensity_radius (hρ.trans hrk).le ((hρ.trans hrk).le.trans (hκn n))
      (hκn n) η (b n) (g n) ((hNorm n).trans (hM.trans (by norm_num)))
    exact (hμ n).trans (Filter.Eventually.of_forall (fun x=>congrFun hD.symm x))
  have hT:=tendsto_restriction hρ hrk hη hM F hFN hFR hFH hG hGR hGH hb hμ1 hν1 hμF hν hL
  have hEq (n:ℕ):radiusOperator (hrk.le.trans (hκn n)) 1 (g n)=radiusOperator hrk.le 1 (F n):=by
    apply WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 1)
    simp only [F,physical_coefficients_radiusOperator]
  exact hT.congr' (Eventually.of_forall (fun n=>(hEq n).symm))

end EulerLean.Patch.WienerProfileEndpointContinuity
