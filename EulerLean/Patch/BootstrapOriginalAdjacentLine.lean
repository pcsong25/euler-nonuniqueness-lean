import EulerLean.Patch.BootstrapCentroidDrift
import EulerLean.Patch.MaterialAdjacentLineFromTags

/-! The actual adjacent line on the complete physical-zero history, with the prescribed
initial mean separation from p. 56. All four individual center displacements are free. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapOriginalAdjacentLine
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales TransportMoment
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41
open SelectedCurrentAdjacentLineHelper
open scoped ENNReal
open private normalized_from_original from EulerLean.Patch.HierarchyAdjacentMeanNormalizedLineC1

variable {q L:ℝ} {N:ℕ} {hq:1<q}

def InitialGap (h:Pair q L N hq) (n:ℕ) : Prop :=
  let c:=fun j=>(4:ℝ)⁻¹ • ∑i:Fin 4,h.initialCenters 1 j i
  c n-c (n+1)=((R L n-R L (n+1):ℝ):Plane)

theorem of_prepared {h:Pair q L N hq} {P ψ:ℝ} {v:VortexState} (hp:Prepared h P v ψ) {n:ℕ}
    (hn:n<N) : InitialGap h n := by
  obtain ⟨p,hp⟩:=hp
  have hMean (j:ℕ) (hj:j≤N) : (4:ℝ)⁻¹ • ∑i:Fin 4,h.initialCenters 1 j i=(R L j:Plane) := by
    let J:Fin (N+1):=⟨j,by omega⟩
    let Y:Configuration:=if j=N then fun i=>rotation (Circle.exp ψ) (centralState v.1 v.2 i)
      else CenteredGeometry.configuration 1 (p.val J) 0 0 0
    have hY:(∑i:Fin 4,Y i)=0:=by
      by_cases he:j=N
      · simp only [Y,if_pos he,Fin.sum_univ_four,centralState_zero,centralState_one,
          centralState_two,centralState_three,map_neg,add_neg_cancel,zero_add]
      · simpa only [Y,if_neg he,CenteredGeometry.configuration] using CenteredGeometry.points_sum (0:Plane)
          (Reconstruction.fromSaddle 1 (p.val J) 0 0).1 (Reconstruction.fromSaddle 1 (p.val J) 0 0).2
    have hb (i:Fin 4):h.initialCenters 1 j i=(R L j:Plane)+d q L j • Y i:=by
      rw [show h.initialCenters 1 j i=TriggeredHierarchyInitialData.centers q L P p v ψ (J,i) from (hp J i).2]
      by_cases he:j=N <;> simp [TriggeredHierarchyInitialData.centers,QuietHierarchyEulerParameterFamily.centers,Y,J,he]
    simp_rw [hb]
    rw [Finset.sum_add_distrib,←Finset.smul_sum,hY,smul_zero,add_zero]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    norm_num [Complex.real_smul]
    ring
  dsimp only [InitialGap]
  rw [hMean n hn.le,hMean (n+1) hn]
  exact (Complex.ofReal_sub _ _).symm

theorem on_prefix {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq}
    {H te S:ℝ} {n:ℕ} (hg:Regime C B r h H) (hH:0<H) (hL:Real.log 8≤L)
    (hscale:Real.log 2≤3*alpha q*L) (hmargin:Scales.h L/4≤C.δloc) (ha:C.δarc≤1/128)
    (hk:4≤C.c₀*C.Kout) (hn:n<N) (hgap:InitialGap h n) (hte:0≤te) (hS:0≤S)
    (hend:te+tau q L n*S≤H) :
    CurrentAdjacentData q L C.δloc (2*C.cstar) H te S n N (h.evolution 1).vorticity (canonicalTags h 1) := by
  let μ:=canonicalTags h 1
  let Ω:=(h.evolution 1).vorticity
  let Z:=reference h 1
  let c:=fun j=>SourceMeanCenter.mean (fun i:Fin 4=>TransportMoment.centroid (μ j i))
  let v:=fun j t=>(4:ℝ)⁻¹ • ∑i:Fin 4,centroidRate (μ j i) (fun t=>canonicalVelocity (Ω t)) t
  let g:=fun t=>c n t-c (n+1) t
  let gr:=fun t=>v n t-v (n+1) t
  let K:=256/C.cstar^2+8/C.cstar
  have hH1:=hg.2.2.choose_spec.2.1.1.2
  have hC:=hg.2.1.1
  have hc:0<C.cstar:=hC.2.2.2.2.1
  have hgeo (t:ℝ) (ht:t∈Icc (0:ℝ) H):=(BootstrapStageMaterial.geometry hg ha hk 1 ht).2
  obtain ⟨hF,hΩ,htag⟩:=on_unit h hg.1 1
  have hbase:=HierarchyAdjacentMeanDisplacementC1.bound hH hH1 hg.1 hL hscale hC.1.le hC.2.1.le hc hmargin hn
    strength (fun i=>by fin_cases i <;> norm_num [strength]) hF hΩ (OriginalFiniteDiskNorms.mem_finite _ _ _ _ 1)
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ ⊤) μ (initial h 1) (fun j _ i=>(htag j i).1)
    (EventuallyEq.of_eq (initial_partition h 1)) (fun j _ i=>(disk_properties h 1 j i).1 1)
    (fun j _ i=>(disk_properties h 1 j i).1 ⊤) (fun j _ i=>Eventually.of_forall (disk_properties h 1 j i).2.1)
    (fun j _ i=>(disk_properties h 1 j i).2.2.1) (fun j _ i=>(disk_properties h 1 j i).2.2.2)
    (fun j _ i=>(htag j i).2.1) (fun t ht=>(hgeo t ht).coarse)
    (fun t=>Lemma42StageGeometry.allowance C h H 1 t)
    (fun t ht j hj=>⟨(hgeo t ht).lower j (hj.2.trans hn),(hgeo t ht).upper j (hj.2.trans hn)⟩)
    (fun t ht j hj=>(hgeo t ht).separation j (hj.2.trans hn)) (fun t ht j hj=>(hgeo t ht).core j (hj.2.trans hn))
  obtain ⟨hMom,_,hgAC,hgrC,_,hgJet,_,hgDrift⟩:=hbase
  have hz:g 0=((R L n-R L (n+1):ℝ):Plane):=by
    change (4:ℝ)⁻¹ • ∑i:Fin 4,TransportMoment.centroid (μ n i) 0-
      (4:ℝ)⁻¹ • ∑i:Fin 4,TransportMoment.centroid (μ (n+1) i) 0=_
    simpa only [InitialGap,μ,BootstrapCentroidDrift.center_zero h hg.1 1] using hgap
  have hNorm:=normalized_from_original hH hL (show 0<2*K+272 by dsimp only [K];positivity) hte hS hend
    g gr hz hgAC hgrC hgJet hgDrift
  have hMean (t:ℝ) (ht:t∈Icc (0:ℝ) H) (j:ℕ) (hj:j≤N):‖c j t-(Z t+(R L j:Plane))‖≤C.δloc*R L j:=by
    simpa only [c,Z,reference,dist_eq_norm] using Metric.mem_closedBall.mp (HierarchyRecenteredExteriorBallC1.mean_mem_closedBall
      (b:=fun i=>TransportMoment.centroid (μ j i)) (fun i=>(hMom t ht j hj i).2.2.2.2.2.1))
  refine ⟨?_,hMom,hMean,?_⟩
  · simpa only [mul_div_cancel_left₀ _ (by norm_num:(2:ℝ)≠0)] using hNorm
  intro s hs
  let gap:=R L n-R L (n+1)
  let τ:=tau q L n
  let t:=te+τ*s
  let z:=gap⁻¹ • g t
  have hGap:0<gap:=hNorm.1
  have hτ:=tau_pos q L n
  have ht:t∈Icc (0:ℝ) H:=by
    have hstart:te+τ*(-(te/τ))=0:=by rw [mul_neg,mul_div_cancel₀ _ hτ.ne',add_neg_cancel]
    exact ⟨hstart.symm.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hs.1 hτ.le) _),
      (add_le_add_right (mul_le_mul_of_nonneg_left hs.2 hτ.le) _).trans hend⟩
  have hSep:‖g t-(gap:Plane)‖≤C.δloc*R L n+C.δloc*R L (n+1):=by
    have he:g t-(gap:Plane)=(c n t-(Z t+(R L n:Plane)))-(c (n+1) t-(Z t+(R L (n+1):Plane))):=by
      dsimp only [g,gap];push_cast;abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (hMean t ht n hn.le) (hMean t ht (n+1) hn))
  have hR:=StoppedHierarchySeparation.finer_radius_le_eighth hL (Nat.lt_succ_self n)
  have he1:gap⁻¹ • (gap:Plane)=(1:Plane):=by simp [Complex.real_smul,hGap.ne']
  have hClose:‖z-1‖≤3*C.δloc:=by
    rw [show z-1=gap⁻¹ • (g t-(gap:Plane)) by rw [smul_sub,he1],norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hGap.le)]
    calc
      _≤gap⁻¹*(C.δloc*R L n+C.δloc*R L (n+1)):=mul_le_mul_of_nonneg_left hSep (inv_nonneg.mpr hGap.le)
      _=(C.δloc*(R L n+R L (n+1)))/gap:=by ring
      _≤3*C.δloc:=(div_le_iff₀ hGap).mpr (by
        have hsum:R L n+R L (n+1)≤3*gap:=by dsimp only [gap];linarith only [hR,(R_pos L n).le]
        exact (mul_le_mul_of_nonneg_left hsum hC.1.le).trans_eq (by ring))
  refine ⟨hClose,?_⟩
  have hh:=norm_sub_norm_le (1:Plane) z
  rw [norm_one,norm_sub_rev] at hh
  change 1/2≤‖z‖
  linarith only [hClose,hC.2.1,hh]

end EulerLean.Patch.BootstrapOriginalAdjacentLine
