import EulerLean.Patch.CanonicalPairNormalizedMaterialBoundsC1
import EulerLean.Patch.SourceOutgoingQueryGapsC1
import EulerLean.Vortex.SourceOutgoingWholePairGeometry
import EulerLean.Patch.SourceOutgoingCompanionClock

/-!
# Actual outgoing normalized pair material cap in the original source clock

Source PDF23--25,30--32,41--42. The SAME original histories retain all
qualitative and remote material geometry of176. Outgoing annuli and
small actual cores are used ONLY at the queried original interior time.
They derive the point/patch/ordered-active query gaps and the whole-pair
region clearance, with frozen/receiving labels independent. Actual
original kernel rows/field/point/material identities and genuine
raw finite norms precede the normalized literal Fin2 material bound.

The companion pole ap*d/2 remains SEPARATE from remote c*d. Exactly TWO
complementary patches and the ORIGINAL tau=d^2/Gamma give the literal
6144/ap D^-3+16384*(tau*h^beta)D^-2+1536D^-4, plus tau^2 times the remote
cap. No current norm, desired derivative/cap, pre-entry outgoing geometry,
phase reset, concentration or stopped continuation is input or claimed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalPairOutgoingMaterialBoundsC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem at_time {T q L δ c rNorm s ellCenter ap D:ℝ} {n N:ℕ}
    (hT:0<T) (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    (hcGap:0<c) (hc1:c≤1) (hr:0<rNorm) (hmargin:3*(Scales.d q L n*rNorm)+s<ellCenter)
    (hnN:n≤N) (hrmax:3*(Scales.d q L n*rNorm)≤δ*Scales.R L n)
    (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1) (P:Finset (Fin 4))
    {Z:ℝ→Plane} (hZ:ContinuousOn Z (Icc (0:ℝ) T))
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀k≤N,∀j,Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit:Ω₀=ᵐ[volume]HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1:∀k≤N,∀j,MemLp (μ₀ k j) 1 volume)
    (hTop:∀k≤N,∀j,MemLp (μ₀ k j) ⊤ volume)
    (hpos:∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),0≤μ₀ k j y)
    (hmass:∀k≤N,∀j,(∫y:Plane,μ₀ k j y)=1)
    (hCS:∀k≤N,∀j,HasCompactSupport (μ₀ k j))
    (hμ:∀k≤N,∀j,AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hcarrier:∀t∈Icc (0:ℝ) T,∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j t y=0)
    (hPoint:∀t∈Ioo (0:ℝ) T,∀i∈P,∀j∈P.erase i,
      c*Scales.d q L n≤‖centroid (μ n i) t-centroid (μ n j) t‖)
    (hPatch:∀t∈Ioo (0:ℝ) T,∀i∈P,∀j∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),
      μ n j t y≠0→c*Scales.d q L n≤‖centroid (μ n i) t-y‖)
    (hSameRemote:∀t∈Ioo (0:ℝ) T,∀k∈(Finset.range (N+1)).erase n,∀l:Fin 4,
      ∀ᵐy∂(volume:Measure Plane),μ k l t y≠0→∀j∈Finset.univ.erase l,
        ∀ᵐz∂(volume:Measure Plane),μ k j t z≠0→c*Scales.d q L k≤‖y-z‖)
    (hlocal:∀t∈Icc (0:ℝ) T,∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ n l) t) s→μ n l t y=0)
    (hsep:∀t∈Icc (0:ℝ) T,∀j∈P,∀l∈Finset.univ\P,
      ellCenter≤‖centroid (μ n j) t-centroid (μ n l) t‖)
    (tin σ:ℝ) (hTime:time tin (Scales.tau q L n) σ∈Ioo (0:ℝ) T)
    (e:Fin 2≃P)
    (hP:P={0,2}∨P={1,3}) (hap:0<ap) (hapmax:ap≤1/2) (hD:4≤D)
    (hSmall:rNorm≤min (1/4) (ap/8))
    (hCore:∀j,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ n j) (time tin (Scales.tau q L n) σ))
        (Scales.d q L n*rNorm)→μ n j (time tin (Scales.tau q L n) σ) y=0)
    (hOutgoing:let BN:=fun j:Fin 4=>(Scales.d q L n)⁻¹ • centroid (μ n j) (time tin (Scales.tau q L n) σ)
      D≤‖Vortex.GeneralPairs.q BN‖ ∧ ap≤‖Vortex.GeneralPairs.d₁ BN‖ ∧ ‖Vortex.GeneralPairs.d₁ BN‖≤2 ∧
      ap≤‖Vortex.GeneralPairs.d₂ BN‖ ∧ ‖Vortex.GeneralPairs.d₂ BN‖≤2) :
    let d:=Scales.d q L n
    let Γ:=Scales.Gamma q L n
    let τ:=Scales.tau q L n
    let t:=time tin τ σ
    let F:=CanonicalPairExteriorMaterialC1.field Γ ε (μ n) Ω P
    let b:=fun i:P=>centroid (μ n i)
    let εP:=fun i:P=>ε i
    let bn:=centers tin τ d b
    let Fn:=velocity tin τ d F
    let cap:=6144/ap*((D^3)⁻¹)+16384*(τ*Scales.h L^Scales.beta q)*((D^2)⁻¹)+1536*((D^4)⁻¹)+
      τ^2*((131072/c)*Scales.h L^(2*Scales.beta q-1))
    (∀j,Integrable (fun y:Plane=>μ n j t y • y) volume) ∧
    SourceNormReindex.materialRaw (2*(d*rNorm)) (fun i:P=>Γ*εP i) b F t<⊤ ∧
    SourceNormReindex.materialRaw (2*rNorm) (εP∘e) (bn∘e) Fn σ<⊤ ∧
    SourceNormReindex.materialRaw (2*rNorm) (εP∘e) (bn∘e) Fn σ≤ENNReal.ofReal cap ∧
    SourceExteriorNormIdentification.materialNorm (2*rNorm) (εP∘e) (bn∘e) Fn σ=
      τ^2*SourceExteriorNormIdentification.materialNorm (2*(d*rNorm)) (fun i:P=>Γ*εP i) b F t ∧
    SourceExteriorNormIdentification.materialNorm (2*rNorm) (εP∘e) (bn∘e) Fn σ≤cap:=by
  dsimp only
  let d:=Scales.d q L n
  let Γ:=Scales.Gamma q L n
  let τ:=Scales.tau q L n
  let t:=time tin τ σ
  let BN:=fun j:Fin 4=>d⁻¹ • centroid (μ n j) t
  let M:=((Finset.univ\P).card:ℝ)*
    (2*(12*Γ/(ap*d/2))*Γ/(d*(D/4))^3+8*(64*Scales.h L^Scales.beta q)*Γ/(d*(D/4))^2+
      3*Γ^2/(d*(D/4))^4)+(131072/c)*Scales.h L^(2*Scales.beta q-1)
  let cap:=6144/ap*((D^3)⁻¹)+16384*(τ*Scales.h L^Scales.beta q)*((D^2)⁻¹)+1536*((D^4)⁻¹)+
    τ^2*((131072/c)*Scales.h L^(2*Scales.beta q-1))
  have hd:0<d:=Scales.d_pos q L n
  have hΓ:0<Γ:=Scales.Gamma_pos q L n
  have hD0:0<D:=(by norm_num:(0:ℝ)<4).trans_le hD
  have ha:0<ap*d/2:=div_pos (mul_pos hap hd) (by norm_num)
  have hell:0<d*(D/4):=mul_pos hd (div_pos hD0 (by norm_num))
  have hG:=SourceOutgoingQueryGapsC1.at_time hd hD hap hapmax hr.le (le_min_iff.mp hSmall).2
    hflow (μ n) (μ₀ n) (htr n hnN) (hTop n hnN) t (Ioo_subset_Icc_self hTime) 0 hCore
    (by simpa only [sub_zero] using hOutgoing)
  have hPointQ (i:Fin 4) (_hi:i∈P) (l:Fin 4) (hl:l∈P.erase i):
      ap*d/2≤‖centroid (μ n i) t-centroid (μ n l) t‖:=
    (half_le_self (mul_nonneg hap.le hd.le)).trans (hG.2.1 i l (Finset.mem_erase.mp hl).1.symm)
  have hPatchQ (i:Fin 4) (hi:i∈P) (l:Fin 4) (hl:l∈Finset.univ\P):
      ∀ᵐy∂(volume:Measure Plane),μ n l t y≠0→ap*d/2≤‖centroid (μ n i) t-y‖:=by
    have hli:l≠i:=by intro he;subst l;exact (Finset.mem_sdiff.mp hl).2 hi
    exact hG.2.2.1 i l (Finset.mem_erase.mpr ⟨hli,Finset.mem_univ _⟩)
  have hSameComp (l:Fin 4) (_hl:l∈Finset.univ\P):
      ∀ᵐy∂(volume:Measure Plane),μ n l t y≠0→∀v∈Finset.univ.erase l,
        ∀ᵐz∂(volume:Measure Plane),μ n v t z≠0→ap*d/2≤‖y-z‖:=hG.2.2.2 l
  have hCenters (j:Fin 4):d • BN j=centroid (μ n j) t:=by
    dsimp only [BN]
    rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  have hWhole:=Vortex.SourceOutgoingWholePairGeometry.scaled_regions BN hd hD hOutgoing.1
    hOutgoing.2.2.1 hOutgoing.2.2.2.2 hr (le_min_iff.mp hSmall).1 (0:Plane) P hP
  simp only [zero_add,hCenters] at hWhole
  have hAE (l:Fin 4):∀ᵐy∂(volume:Measure Plane),μ n l t y≠0→
      y∈Metric.closedBall (centroid (μ n l) t) (d*rNorm):=by
    filter_upwards [hCore l] with y hy hn
    by_contra hout
    exact hn (hy hout)
  have hGap (j:Fin 4) (hj:j∈P) (x:Plane) (hx:x∈Metric.closedBall (centroid (μ n j) t) (2*(d*rNorm)))
      (l:Fin 4) (hl:l∈Finset.univ\P):
      ∀ᵐy∂(volume:Measure Plane),μ n l t y≠0→d*(D/4)≤‖x-y‖:=by
    filter_upwards [hAE l] with y hy hn
    exact (hWhole.2.2 j hj l hl x ((hWhole.2.1 j hj) hx) y (hy hn)).1
  have hDistance (i:Fin 4) (hi:i∈P) (j:Fin 4) (hj:j∈P) (x:Plane)
      (hx:x∈Metric.closedBall (centroid (μ n j) t) (2*(d*rNorm))) (l:Fin 4) (hl:l∈Finset.univ\P):
      ∀ᵐy∂(volume:Measure Plane),μ n l t y≠0→‖centroid (μ n i) t-y‖≤4*‖x-y‖:=by
    filter_upwards [hAE l] with y hy hn
    exact (hWhole.2.2 i hi l hl x ((hWhole.2.1 j hj) hx) y (hy hn)).2
  have hActual:=CanonicalPairNormalizedMaterialBoundsC1.at_time hT hq hL hScale hδ hδmax hcGap hc1
    (mul_pos hd hr) hmargin ha hell hnN hrmax ε hε P hZ hflow hΩtr hΩ1 hΩTop
    μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ hcarrier hPoint hPatch hSameRemote hlocal hsep
    tin σ hTime e hPointQ hPatchQ hSameComp hGap hDistance
  dsimp only at hActual
  have hRadius:(d*rNorm)/d=rNorm:=by field_simp [hd.ne']
  rw [hRadius] at hActual
  have hCard:((Finset.univ\P).card:ℝ)=2:=by
    have hh:(Finset.univ\P).card=2:=by rcases hP with rfl|rfl <;> decide
    exact_mod_cast hh
  have hClock:=SourceOutgoingCompanionClock.material_clock hd hΓ hap hD0 (τ:=τ) rfl
    (m:=Scales.h L^Scales.beta q)
  have hCap:τ^2*M=cap:=by
    dsimp only [M,cap]
    rw [hCard,mul_add,hClock]
  have hRaw:=hActual.2.2.2.1
  have hBound:=hActual.2.2.2.2.2
  change _≤ENNReal.ofReal (τ^2*M) at hRaw
  change _≤τ^2*M at hBound
  rw [hCap] at hRaw hBound
  exact ⟨hG.1,hActual.1,hActual.2.1,hRaw,hActual.2.2.2.2.1,hBound⟩

end EulerLean.Patch.CanonicalPairOutgoingMaterialBoundsC1
