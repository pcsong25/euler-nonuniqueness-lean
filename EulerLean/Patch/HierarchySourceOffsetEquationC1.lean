import EulerLean.Patch.HierarchyNormalizedPatchRemainderC1
import EulerLean.Patch.HierarchyNormalizedRemoteSplit
import EulerLean.Vortex.SourceOffsetProjection

/-! The actual same-sign offset equation, source23/53--54.
Original transport supplies genuine moments and both centroid jets before
the offset functional is applied. The isolated point field and constants
are annihilated before the exact lower/OWN-upper split. No chart, phase,
graph, quantitative error bound or moving-frame velocity is an input. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceOffsetEquationC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open SourceNormalizationJetsC1 Vortex ConfigurationField SourceOffsetProjection
open HierarchyNormalizedRemoteSplit
open scoped ENNReal Topology

theorem equation_at {H q L tin s:ℝ} (hH:0<H) {n N:ℕ} (hn:n≤N)
    {Ω:ℝ→Plane→ℝ} {Ω0:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn H Ω Ω0 X) (hΩ1:MemLp Ω0 1 volume) (hΩTop:MemLp Ω0 ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ0:ℕ→Fin 4→Plane→ℝ)
    (htr:∀k≤N,∀i,Flow.ExactTransportOn H (μ k i) (μ0 k i) X)
    (hInit:Ω0=ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ0)
    (h1:∀k≤N,∀i,MemLp (μ0 k i) 1 volume)
    (hTop:∀k≤N,∀i,MemLp (μ0 k i) ⊤ volume)
    (hc:∀i,HasCompactSupport (μ0 n i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ n i))
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane)))
    (ht:time tin (Scales.tau q L n) s∈Ioo (0:ℝ) H):
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let t:=time tin τ s
    let u:=fun t=>canonicalVelocity (Ω t)
    let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un:=velocity tin τ d u
    let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
    let V:=fun t=>HierarchyExteriorFiniteGradient.field q L N n strength (fun k i=>μ k i t)
    ((∀y,Vn s y=velocity tin τ d V s y) ∧
      ∀i:Fin 4,
        Integrable (fun x:Plane=>μ n i t x • x) volume ∧
        Integrable (fun y:Plane=>ν i s y • y) volume ∧
        centers ν i s=d⁻¹ • centers (μ n) i t ∧
        Integrable (fun x:Plane=>μ n i t x • u t x) volume ∧
        Integrable (fun y:Plane=>ν i s y • un s y) volume ∧
        HasDerivAt (centroid (μ n i)) (centroidRate (μ n i) u t) t ∧
        HasDerivAt (centroid (ν i)) (centroidRate (ν i) un s) s ∧
        centroidRate (ν i) un s=(τ/d) • centroidRate (μ n i) u t ∧
        deriv (centroid (ν i)) s-
          PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s i=
        (τ/d) • (deriv (centroid (μ n i)) t-V t (centers (μ n) i t)-
          ∑l∈Finset.univ.erase i,(Scales.Gamma q L n*strength l) •
            kernel (centers (μ n) i t-centers (μ n) l t))) ∧
    let y:=fun z i=>centroid (ν i) z
    let m:=Vortex.centroid (y s 0) (y s 1) (y s 2) (y s 3)
    let yc:=fun i=>y s i-m
    let Xi:=fun z=>Loff (y z)
    let e:=fun i=>deriv (centroid (ν i)) s-
      PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s i
    let Hl:=centered tin τ d (lower q L n strength μ) s m
    let Hu:=centered tin τ d (upper q L N n strength μ) s m
    let rhs:=projected yc Hl+projected yc Hu+Loff e
    HasDerivAt y ((field (y s)+(fun i=>Vn s (y s i)))+e) s ∧
      HasDerivAt Xi rhs s ∧ deriv Xi s=rhs:=by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let t:=time tin τ s
  let u:=fun t=>canonicalVelocity (Ω t)
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un:=velocity tin τ d u
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let V:=fun t=>HierarchyExteriorFiniteGradient.field q L N n strength (fun k i=>μ k i t)
  have hRaw:=HierarchyNormalizedPatchRemainderC1.identity_at hH hn strength
    hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hc hμ ht
  refine ⟨hRaw,?_⟩
  let y:=fun z i=>centroid (ν i) z
  let m:=Vortex.centroid (y s 0) (y s 1) (y s 2) (y s 3)
  let yc:=fun i=>y s i-m
  let Xi:=fun z=>Loff (y z)
  let e:=fun i=>deriv (centroid (ν i)) s-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s i
  let Hl:=centered tin τ d (lower q L n strength μ) s m
  let Hu:=centered tin τ d (upper q L N n strength μ) s m
  let rhs:=projected yc Hl+projected yc Hu+Loff e
  have hD (i:Fin 4):HasDerivAt (centroid (ν i)) (centroidRate (ν i) un s) s:=
    (hRaw.2 i).2.2.2.2.2.2.1
  have hJet:HasDerivAt y ((field (y s)+(fun i=>Vn s (y s i)))+e) s:=by
    apply hasDerivAt_pi.mpr
    intro i
    apply (hD i).congr_deriv
    rw [←(hD i).deriv]
    change deriv (centroid (ν i)) s=(field (y s) i+Vn s (y s i))+e i
    have he:PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s i=
        field (y s) i+Vn s (y s i):=by
      simp only [PrescribedExteriorTransport.sourcePointVelocity,field_eq_sum_erase,y,
        ClusterCorrectedTransport.centers,CorrectedEnergyStatic.center,TransportMoment.centroid]
    change _=_+(deriv (centroid (ν i)) s-
      PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s i)
    rw [←he]
    exact ((add_comm _ _).trans (sub_add_cancel _ _)).symm
  have hLRaw:Loff ((field (y s)+(fun i=>Vn s (y s i)))+e)=
      Loff (fun i=>Vn s (y s i))+Loff e:=by
    rw [map_add,map_add,Loff_internal_field,zero_add]
  have hCentered:Loff (fun i=>Vn s (y s i))=
      Loff (fun i=>Vn s (y s i)-Vn s m):=by
    change Loff (fun i=>Vn s (y s i))=
      Loff ((fun i=>Vn s (y s i))-(fun _=>Vn s m))
    rw [map_sub,Loff_constant,sub_zero]
  have hSplit:=normalized_exterior_split q L hn strength hflow hΩtr μ μ0
    htr hInit h1 hTop tin s (Ioo_subset_Icc_self ht)
  have hRows:(fun i=>Vn s (y s i)-Vn s m)=(fun i=>Hl (yc i))+(fun i=>Hu (yc i)):=by
    funext i
    simpa only [yc,Hl,Hu,Pi.add_apply,add_sub_cancel] using hSplit.2.2.1 m (y s i-m)
  have hProj:Loff (fun i=>Vn s (y s i))=projected yc Hl+projected yc Hu:=by
    rw [hCentered,hRows,map_add]
    rfl
  have hL:Loff ((field (y s)+(fun i=>Vn s (y s i)))+e)=rhs:=by
    rw [hLRaw,hProj]
  have hXi:HasDerivAt Xi rhs s:=(hasDerivAt_offset hJet).congr_deriv hL
  exact ⟨hJet,hXi,hXi.deriv⟩

end EulerLean.Patch.HierarchySourceOffsetEquationC1
