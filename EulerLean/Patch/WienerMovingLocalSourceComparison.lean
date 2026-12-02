/-
Actual original-field comparison with MOVING available higher strips,
source PDF87--88. The stored low model supplies original coefficient jets;
genuine higher moving summability and small order1 caps give the analytic
gap controls, without a fixed higher-radius Banach path. Original physical
joint-smooth fields and continuous centers derive the literal translated
gradient-difference finite norm, continuity and true time integrability.
All source slice/Delta certificates precede the proved moving-strip
energy absorption and Gronwall estimate. No Delta time derivative, energy
law, higher-norm smallness or uniform continuation is supplied or claimed.
The actual source ODEs and absolute higher caps remain prior material outputs.
-/
import EulerLean.Patch.WienerMovingSourceComparison
import EulerLean.Patch.TranslatedGradientDifference

noncomputable section
namespace EulerLean.Patch.WienerMovingLocalSourceComparison
open Set Filter MeasureTheory Metric Euler WeightedWienerSpace CircularMultiplier
open scoped Topology
local notation "E"=>Space ℤ

theorem source_comparison {ρ η ε T R A J δ ρ₀ v:ℝ}
    (hρ:0≤ρ) (hρmax:ρ≤1/4) (hη:0<η) (hη1:η≤1) (hε:ε^2=1) (hT:0≤T)
    (hR:0<R) (hηR:η≤R/4) (hA0:0≤A) (hJ0:0≤J) (hδ:0<δ) (hv:0≤v)
    {g h:ℝ→E} {b c:ℝ→Plane} (hg:ContDiffOn ℝ 1 g (Ioo 0 T)) (hh:ContDiffOn ℝ 1 h (Ioo 0 T))
    (hgC:ContinuousOn g (Icc 0 T)) (hhC:ContinuousOn h (Icc 0 T))
    (hb:ContinuousOn b (Icc 0 T)) (hc:ContinuousOn c (Icc 0 T))
    (hgs:∀t∈Icc (0:ℝ) T,‖g t‖≤1/64) (hhs:∀t∈Icc (0:ℝ) T,‖h t‖≤1/64)
    (hgl:∀t∈Ioo (0:ℝ) T,WienerProjections.low (g t)=0)
    (hhl:∀t∈Ioo (0:ℝ) T,WienerProjections.low (h t)=0)
    (hgr:∀t∈Ioo (0:ℝ) T,WienerReality.reality (g t)=g t)
    (hhr:∀t∈Ioo (0:ℝ) T,WienerReality.reality (h t)=h t)
    (hg2:∀t∈Ioo (0:ℝ) T,Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (g t) m‖))
    (hh2:∀t∈Ioo (0:ℝ) T,Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (h t) m‖))
    {V W:ℝ→Plane→Plane} {U S:Set (ℝ×Plane)} (hU:IsOpen U) (hS:IsOpen S)
    (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hW:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry W) S)
    (hdivV:∀p∈U,PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
    (hcurlV:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    (hdivW:∀p∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (W p.1) p.2)=0)
    (hcurlW:∀p∈S,PlanarConvection.curlMap (fderiv ℝ (W p.1) p.2)=0)
    (hTubeV:∀t∈Icc (0:ℝ) T,∀z∈closedBall (0:Plane) R,(η^2*t,b t+z)∈U)
    (hTubeW:∀t∈Icc (0:ℝ) T,∀z∈closedBall (0:Plane) R,(η^2*t,c t+z)∈S)
    (hA:∀t∈Ioo (0:ℝ) T,∀x∈sphere (b t) R,‖fderiv ℝ (V (η^2*t)) x‖≤A)
    (hB:∀t∈Ioo (0:ℝ) T,∀x∈sphere (c t) R,‖fderiv ℝ (W (η^2*t)) x‖≤A)
    (hODEg:∀t∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun s=>coefficients (weight ρ 1) (g s) m)
      (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (g t)) m+
        ChartAreaNormalRemainder.reducedCoefficients hρ ε (g t) m+
        WienerSourceNormalRate.forcing hρ η (V (η^2*t)) (b t) (g t) m else 0) t)
    (hODEh:∀t∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun s=>coefficients (weight ρ 1) (h s) m)
      (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (h t)) m+
        ChartAreaNormalRemainder.reducedCoefficients hρ ε (h t) m+
        WienerSourceNormalRate.forcing hρ η (W (η^2*t)) (c t) (h t) m else 0) t)
    (hrange:∀t∈Icc (0:ℝ) T,0≤ρ₀-v*t-δ ∧ ρ≤ρ₀-v*t ∧ ρ₀-v*t≤1/4)
    (hGSum:∀t∈Icc (0:ℝ) T,Summable (fun m=>weight (ρ₀-v*t) 1 m*‖coefficients (weight ρ 1) (g t) m‖))
    (hHSum:∀t∈Icc (0:ℝ) T,Summable (fun m=>weight (ρ₀-v*t) 1 m*‖coefficients (weight ρ 1) (h t) m‖))
    (hG:∀t∈Icc (0:ℝ) T,wienerNorm (ρ₀-v*t) 1 (coefficients (weight ρ 1) (g t))≤J*η^2)
    (hH:∀t∈Icc (0:ℝ) T,wienerNorm (ρ₀-v*t) 1 (coefficients (weight ρ 1) (h t))≤J*η^2)
    (hSmall:J*η^2≤1/64)
    (hAbs:WienerDifferenceRadiusBounds.boundConstant A J δ*η^2≤(2/3:ℝ)*v):
    let Δ:=TranslatedGradientDifference.norm R (fun t=>V (η^2*t)) (fun t=>W (η^2*t)) b c
    let D:=fun t=>wienerNorm (ρ₀-v*t-δ) 1 (coefficients (weight ρ 1) (g t-h t))
    let C:=WienerDifferenceRadiusBounds.boundConstant A J δ
    ContinuousOn Δ (Icc 0 T) ∧ IntervalIntegrable Δ volume 0 T ∧ ContinuousOn D (Icc 0 T) ∧
      (∀a∈Icc (0:ℝ) T,∀d∈Icc a T,D d≤D a+C*η^2*(∫t in a..d,D t+Δ t)) ∧
      ∀t∈Icc (0:ℝ) T,D t≤(D 0+C*η^2*(∫s in 0..t,Δ s))*Real.exp (C*η^2*t):=by
  let V₀:ℝ→Plane→Plane:=fun t=>V (η^2*t)
  let W₀:ℝ→Plane→Plane:=fun t=>W (η^2*t)
  let U₀:Set (ℝ×Plane):=(fun p:ℝ×Plane=>(η^2*p.1,p.2)) ⁻¹' U
  let S₀:Set (ℝ×Plane):=(fun p:ℝ×Plane=>(η^2*p.1,p.2)) ⁻¹' S
  have hMap:ContDiff ℝ (⊤:ℕ∞) (fun p:ℝ×Plane=>(η^2*p.1,p.2)):=
    (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
  have hU₀:IsOpen U₀:=hU.preimage hMap.continuous
  have hS₀:IsOpen S₀:=hS.preimage hMap.continuous
  have hV₀:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V₀) U₀:=hV.comp hMap.contDiffOn (fun p hp=>hp)
  have hW₀:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry W₀) S₀:=hW.comp hMap.contDiffOn (fun p hp=>hp)
  have hTubeV₀:∀t∈Icc (0:ℝ) T,∀z∈closedBall (0:Plane) R,(t,b t+z)∈U₀:=hTubeV
  have hTubeW₀:∀t∈Icc (0:ℝ) T,∀z∈closedBall (0:Plane) R,(t,c t+z)∈S₀:=hTubeW
  have hΔ:=TranslatedGradientDifference.properties hT hR hb hc hU₀ hS₀ hV₀ hW₀ hTubeV₀ hTubeW₀
  let SV:ℝ→Set Plane:=fun t=>(fun x:Plane=>(t,x)) ⁻¹' U₀
  let SW:ℝ→Set Plane:=fun t=>(fun x:Plane=>(t,x)) ⁻¹' S₀
  have hSV (t:ℝ):IsOpen (SV t):=hU₀.preimage (continuous_const.prodMk continuous_id)
  have hSW (t:ℝ):IsOpen (SW t):=hS₀.preimage (continuous_const.prodMk continuous_id)
  have hdV (t:ℝ):DifferentiableOn ℝ (V₀ t) (SV t):=
    (hV₀.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx=>hx)).differentiableOn (by simp)
  have hdW (t:ℝ):DifferentiableOn ℝ (W₀ t) (SW t):=
    (hW₀.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx=>hx)).differentiableOn (by simp)
  have hbV (t:ℝ) (ht:t∈Ioo (0:ℝ) T):closedBall (b t) R⊆SV t:=by
    intro x hx
    have hz:x-b t∈closedBall (0:Plane) R:=by
      simpa only [Metric.mem_closedBall,dist_eq_norm,dist_zero_right,sub_zero] using hx
    change (η^2*t,x)∈U
    simpa only [add_sub_cancel] using hTubeV t (Ioo_subset_Icc_self ht) (x-b t) hz
  have hbW (t:ℝ) (ht:t∈Ioo (0:ℝ) T):closedBall (c t) R⊆SW t:=by
    intro x hx
    have hz:x-c t∈closedBall (0:Plane) R:=by
      simpa only [Metric.mem_closedBall,dist_eq_norm,dist_zero_right,sub_zero] using hx
    change (η^2*t,x)∈S
    simpa only [add_sub_cancel] using hTubeW t (Ioo_subset_Icc_self ht) (x-c t) hz
  have hResult:=WienerMovingSourceComparison.source_comparison hρ hρmax hη hR hηR hg hh hgs hhs hgl hhl hgr hhr hg2 hh2
    (fun t _=>hSV t) (fun t _=>hSW t) (fun t _=>hdV t) (fun t _=>hdW t)
    (fun t _ x hx=>hdivV (η^2*t,x) hx) (fun t _ x hx=>hcurlV (η^2*t,x) hx)
    (fun t _ x hx=>hdivW (η^2*t,x) hx) (fun t _ x hx=>hcurlW (η^2*t,x) hx)
    hbV hbW hA hB hODEg hODEh hT hgC hhC hA0 hJ0 hδ hε hη1 hv (fun _ _=>le_rfl)
    (fun t ht z hz=>(hΔ.1 t (Ioo_subset_Icc_self ht)).2 z (sphere_subset_closedBall hz)) hΔ.2.2
    hrange hGSum hHSum hG hH hSmall hAbs
  exact ⟨hΔ.2.1,hΔ.2.2,hResult.1,hResult.2.2.2.1,hResult.2.2.2.2⟩

end EulerLean.Patch.WienerMovingLocalSourceComparison
