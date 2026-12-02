import EulerLean.Patch.TransportedHierarchyCentroidSpeed
import EulerLean.Patch.NonselfMaterialCentroidIndexing

/-!
# Actual transported-centroid correction of every spatial material order

Source PDF p.32, actual-centroid direction in (4.5)/(7.1).
The SAME original canonical RLF, total/tag transports and INITIAL signed
partition derive all current norms/probability and the original physical
velocity identity. Genuine canonical Fubini supplies every weighted
source-velocity integral. Actual centroid separation and core carriers
derive one active gap for EVERY nonself source on the receiving ball.

Only after BOTH original material rows and correction rows are integrable
is the actual centroid-direction integral identified on a NEIGHBORHOOD
with the frozen point-direction integral plus Hessian(nonself)[delta v].
Primary calculus yields the exact ALL-spatial-derivative identity.
The actual centroid speed correction is derived from genuine variance
and transport, not supplied as a bound or jet. The actual all-order
nonself Hessian estimate then yields the original tau_n^-2*d_n^-m scale.

No current norm, weighted integral, velocity decomposition, variance,
centroid ODE, correction bound or derivative estimate is an input. Only
honest stopped geometry, original flow/transport and initial certificates
enter. The directions are fixed in SPACE at the original physical time;
no endpoint or higher time jet, time-infinity, mixed material derivative
identification or complete (4.5) is asserted by this spatial consumer.
-/

noncomputable section
namespace EulerLean.Patch.NonselfMaterialCentroidCorrection
open Set Filter MeasureTheory Euler TransportMoment
open scoped Topology

theorem correction_at {T q L δ cstar : ℝ} (hT : 0 < T) (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hc : 0 < cstar) (hc1 : cstar ≤ 1)
    (hMargin : Scales.h L*cstar/4 ≤ δ) {k N : ℕ} (hkN : k ≤ N)
    (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1) (i : Fin 4)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ j ≤ N, ∀ l, Flow.ExactTransportOn T (μ j l) (μ₀ j l) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ j ≤ N, ∀ l, MemLp (μ₀ j l) 1 volume)
    (hTop : ∀ j ≤ N, ∀ l, MemLp (μ₀ j l) ⊤ volume)
    (hpos : ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ j l y)
    (hmass : ∀ j ≤ N, ∀ l, (∫ y : Plane, μ₀ j l y)=1)
    (hsupp : HasCompactSupport (μ₀ k i))
    (hμ : AEStronglyMeasurable (Function.uncurry (μ k i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (Z : Plane)
    (hcarrier : ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z+(Scales.R L j : Plane)) (δ*Scales.R L j) → μ j l t y=0)
    (hbi : centroid (μ k i) t ∈ Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k))
    (hsep : ∀ j ∈ Finset.univ.erase i,
      cstar*Scales.d q L k ≤ ‖centroid (μ k i) t-centroid (μ k j) t‖)
    (hLocal : ∀ j : Fin 4, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (centroid (μ k j) t) (cstar*Scales.d q L k/32) → μ k j t y=0)
    (x:Plane) (hx:x∈Metric.closedBall (centroid (μ k i) t) (cstar*Scales.d q L k/8)) (m:ℕ):
    let ν:=fun j l=>μ j l t
    let b:Fin 4→Plane:=fun l=>centroid (μ k l) t
    let s:=NonselfMaterialCentroidIndexing.indices N k i
    let a:=fun p:ℕ×Fin 4=>Scales.Gamma q L p.1*ε p.2
    let ρ:=fun p:ℕ×Fin 4=>ν p.1 p.2
    let u:=canonicalVelocity (Ω t)
    let v:=deriv (centroid (μ k i)) t
    let w:=FrozenComponentVelocity.physical q L N k ε ν b {i} i
    let V:=HierarchyVelocitySplitting.nonself q L N k i ε ν
    let F:=NonselfMaterialCentroidAlgebra.field s a ρ v u
    (∀p∈s,Integrable (ExteriorMaterialRate.materialDensity (fun y=>a p*ρ p y) x v u) volume ∧
      Integrable (ExteriorMaterialRate.materialDensity (fun y=>a p*ρ p y) x w u) volume ∧
      Integrable (fun y:Plane=>(a p*ρ p y) • (fderiv ℝ (fderiv ℝ kernel) (x-y)) (v-w)) volume) ∧
      F=ᶠ[𝓝 x] (fun z=>NonselfMaterialAllDerivatives.field q L N k ε ν b i z+
        fderiv ℝ (fderiv ℝ V) z (v-w)) ∧
      ContDiffAt ℝ (⊤:ℕ∞) F x ∧
      iteratedFDeriv ℝ m F x=
        iteratedFDeriv ℝ m (NonselfMaterialAllDerivatives.field q L N k ε ν b i) x+
          iteratedFDeriv ℝ m (fun z=>fderiv ℝ (fderiv ℝ V) z (v-w)) x ∧
      ‖iteratedFDeriv ℝ m (fun z=>fderiv ℝ (fderiv ℝ V) z (v-w)) x‖≤
        ((131072/cstar^4)*(16/cstar)^2)*(16/cstar)^m*((m+2).factorial:ℝ)/
          ((Scales.tau q L k)^2*(Scales.d q L k)^m):=by
  let ν:=fun j l=>μ j l t
  let b:Fin 4→Plane:=fun l=>centroid (μ k l) t
  let s:=NonselfMaterialCentroidIndexing.indices N k i
  let a:=fun p:ℕ×Fin 4=>Scales.Gamma q L p.1*ε p.2
  let ρ:=fun p:ℕ×Fin 4=>ν p.1 p.2
  let u:=canonicalVelocity (Ω t)
  let v:=deriv (centroid (μ k i)) t
  let w:=FrozenComponentVelocity.physical q L N k ε ν b {i} i
  let V:=HierarchyVelocitySplitting.nonself q L N k i ε ν
  let F:=NonselfMaterialCentroidAlgebra.field s a ρ v u
  have htC:t∈Icc (0:ℝ) T:=⟨ht.1.le,ht.2.le⟩
  have hcur1 (j:ℕ) (hj:j≤N) (l:Fin 4):MemLp (ν j l) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj l) (h1 j hj l) t htC).1
  have hcurTop (j:ℕ) (hj:j≤N) (l:Fin 4):MemLp (ν j l) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj l) (hTop j hj l) t htC).1
  have hProb (j:ℕ) (hj:j≤N) (l:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t htC)
      (htr j hj l t htC) (memLp_one_iff_integrable.mp (h1 j hj l)) (hpos j hj l)
  have hMass (j:ℕ) (hj:j≤N) (l:Fin 4):(∫y:Plane,ν j l y)=1:=
    (hProb j hj l).2.2.trans (hmass j hj l)
  have hU:u=canonicalVelocity (HierarchyVelocitySplitting.density q L N ε ν):=by
    funext y
    exact (TransportedHierarchyIdentification.canonical_at q L N ε hflow hΩtr hΩ1 hΩTop
      μ μ₀ htr hInit h1 hTop t htC y).2.2.2.1
  have hI (p:ℕ×Fin 4) (hp:p∈s):Integrable (ρ p) volume:=
    memLp_one_iff_integrable.mp (hcur1 p.1 (NonselfMaterialCentroidIndexing.mem_indices.mp hp).1 p.2)
  have hIU (p:ℕ×Fin 4) (hp:p∈s):Integrable (fun y=>ρ p y • u y) volume:=by
    rw [hU]
    exact (HierarchyCentroidAverage.self_free_mean q L
      (NonselfMaterialCentroidIndexing.mem_indices.mp hp).1 ε ν p.2 hcur1 hcurTop).2.2.1
  have hPos:∀p∈s,∀ᵐy ∂(volume:Measure Plane),0≤ρ p y:=
    fun p hp=>(hProb p.1 (NonselfMaterialCentroidIndexing.mem_indices.mp hp).1 p.2).2.1
  have hM:∀p∈s,(∫y:Plane,ρ p y)=1:=
    fun p hp=>hMass p.1 (NonselfMaterialCentroidIndexing.mem_indices.mp hp).1 p.2
  have hd:0<Scales.d q L k:=Scales.d_pos q L k
  have hτ:0<Scales.tau q L k:=Scales.tau_pos q L k
  have hcd:0<cstar*Scales.d q L k:=mul_pos hc hd
  have hRadius:=NonselfCentroidBallSpatial.observation_radius_le hq
    (Scales.L_pos_of_log_eight_le hL).le hc.le hMargin k
  have hBall:Metric.closedBall (b i) (cstar*Scales.d q L k/8)⊆
      Metric.closedBall (Z+(Scales.R L k:Plane)) (2*δ*Scales.R L k):=
    Metric.closedBall_subset_closedBall' (by
      have hh:=Metric.mem_closedBall.mp hbi
      linarith only [hh,hRadius,hcd])
  have hx4:x∈Metric.closedBall (b i) (cstar*Scales.d q L k/4):=
    Metric.closedBall_subset_closedBall (by linarith only [hcd]) hx
  have hCompGap:=NonselfCentroidBallSpatial.active_gap hc hd b (ν k) i hsep
    (fun j _=>hLocal j) hx4
  have hGap:∀p∈s,∀ᵐy ∂(volume:Measure Plane),ρ p y≠0→cstar*Scales.d q L k/2≤‖x-y‖:=by
    rintro ⟨j,l⟩ hp
    have hmem:=NonselfMaterialCentroidIndexing.mem_indices.mp hp
    by_cases hjk:j=k
    · subst j
      simpa only [div_mul_eq_mul_div] using
        hCompGap l (Finset.mem_erase.mpr ⟨by simpa using hmem.2,Finset.mem_univ _⟩)
    · have hRem:=StoppedHierarchySeparation.active_source_gap hL hδ hδmax (Ne.symm hjk) Z x (hBall hx) (hcarrier j hmem.1 l)
      have hCore:cstar*Scales.d q L k≤max (Scales.R L k) (Scales.R L j):=
        ((mul_le_mul_of_nonneg_right hc1 hd.le).trans_eq (one_mul _)).trans
          ((HierarchyConfigurationSpeed.d_le_radius hq (Scales.L_pos_of_log_eight_le hL).le k).trans (le_max_left _ _))
      exact hRem.mono (fun y hy hn=>(by linarith only [hCore] : cstar*Scales.d q L k/2≤max (Scales.R L k) (Scales.R L j)/2).trans (hy hn))
  have hNear:=NonselfMaterialCentroidAlgebra.finite_change_near s a ρ u hI hIU hPos hM
    (half_pos hcd) hGap v w
  have hRows:=(NonselfMaterialCentroidAlgebra.finite_change s a ρ u hI hIU hPos hM
    (half_pos hcd) hGap v w).1
  have hVe:NonselfMaterialCentroidAlgebra.velocity s a ρ=V:=
    NonselfMaterialCentroidIndexing.velocity_eq q L hkN ε ν i
  have hBase:NonselfMaterialCentroidAlgebra.field s a ρ w u=
      NonselfMaterialAllDerivatives.field q L N k ε ν b i:=by
    rw [hU]
    exact NonselfMaterialCentroidIndexing.frozen_field_eq q L hkN ε ν b i
  have hNear':F=ᶠ[𝓝 x] (fun z=>NonselfMaterialAllDerivatives.field q L N k ε ν b i z+
      fderiv ℝ (fderiv ℝ V) z (v-w)):=by
    simpa only [hVe,hBase] using hNear
  have hSpatial:=NonselfCentroidBallSpatial.bounds_on_ball hq hL hScale hδ hδmax hc hc1 hMargin hkN ε hε ν b i Z
    (fun j hj l=>memLp_one_iff_integrable.mp (hcur1 j hj l))
    (fun j hj l=>(hProb j hj l).2.1) hMass hcarrier hbi hsep (fun j _=>hLocal j)
    (by linarith only [hcd] : cstar*Scales.d q L k/8≤cstar*Scales.d q L k/4) x hx
  have hCorr:=MaterialDirectionCorrection.hessian_direction_bound hSpatial.2.1 (v-w) m
  have hNew:ContDiffAt ℝ (⊤:ℕ∞) F x:=
    NonselfMaterialCentroidAlgebra.field_smooth s a ρ u hI hIU (half_pos hcd) hGap v
  have hOld:ContDiffAt ℝ (⊤:ℕ∞) (NonselfMaterialAllDerivatives.field q L N k ε ν b i) x:=by
    rw [←hBase]
    exact NonselfMaterialCentroidAlgebra.field_smooth s a ρ u hI hIU (half_pos hcd) hGap w
  have hm:(m:WithTop ℕ∞)≤(⊤:ℕ∞):=by exact_mod_cast (show (m:ℕ∞)≤⊤ from le_top)
  have hJet:iteratedFDeriv ℝ m F x=
      iteratedFDeriv ℝ m (NonselfMaterialAllDerivatives.field q L N k ε ν b i) x+
        iteratedFDeriv ℝ m (fun z=>fderiv ℝ (fderiv ℝ V) z (v-w)) x:=
    ((hNear'.iteratedFDeriv ℝ m).eq_of_nhds).trans
      (fun_iteratedFDeriv_add_apply (hOld.of_le hm) (hCorr.1.of_le hm))
  have hSpeed:=TransportedHierarchyCentroidSpeed.correction_bound hT hq hL hScale hδ hδmax hc hc1 hMargin hkN ε hε i
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hsupp hμ t ht Z hcarrier hbi hsep hLocal
  have hSpeed':‖v-w‖≤(256/cstar^2)*(Scales.d q L k/Scales.tau q L k):=by
    dsimp only [v,w]
    rw [HierarchyMaterialRemoteAllDerivatives.frozen_singleton_eq_nonself]
    exact hSpeed.2.2.2.1
  refine ⟨hRows,hNear',hNew,hJet,hCorr.2.trans ?_⟩
  calc
    _≤((256/cstar^2)*(Scales.d q L k/Scales.tau q L k))*‖iteratedFDeriv ℝ (m+2) V x‖:=
      mul_le_mul_of_nonneg_right hSpeed' (norm_nonneg _)
    _≤((256/cstar^2)*(Scales.d q L k/Scales.tau q L k))*
        ((512/cstar^2)*(16/cstar)^(m+2)*((m+2).factorial:ℝ)/
          (Scales.tau q L k*(Scales.d q L k)^(m+2-1))):=
      mul_le_mul_of_nonneg_left (hSpatial.2.2 (m+2) (by omega)) (by positivity)
    _=_:=by
      rw [show m+2-1=m+1 by omega,pow_succ (Scales.d q L k),pow_add]
      field_simp
      ring

end EulerLean.Patch.NonselfMaterialCentroidCorrection
