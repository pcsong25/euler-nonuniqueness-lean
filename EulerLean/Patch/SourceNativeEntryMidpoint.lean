import EulerLean.Patch.SourceConvexEntryMidpoint
import EulerLean.Patch.SourceNativePairVector
import EulerLean.Patch.HierarchyExteriorCoarseHessian
import EulerLean.Scales.ReferenceBoxSmall

/-! Actual entry-relative signed midpoint rate on the native outgoing stage. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceNativeEntryMidpoint
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 SourceCanonicalCompanionSharp
open scoped ENNReal Topology

/-- The actual original flow supplies all spatial, probability and moment
guards on its common macro ball, including the variance-sensitive remote error. -/
theorem at_time {q L:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout t:ℝ}
    (ht:t∈Ioo sout H)
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout):
    let μ:=canonicalTags h 1
    let b:=fun u i=>centroid (μ n i) u
    let y:=fun u=>GeneralPairs.q (b u)
    let d:=Scales.d q L n
    let Γ:=Scales.Gamma q L n
    let w0:=-kernel (d⁻¹ • GeneralPairs.d₁ (b sout))+kernel (d⁻¹ • GeneralPairs.d₂ (b sout))
    HasDerivAt y (deriv y t) t ∧
    ‖deriv y t-(Γ/d) • w0‖≤
      (Γ/((3/4:ℝ)*d)^2)*(‖GeneralPairs.d₁ (b t)-GeneralPairs.d₁ (b sout)‖+
        ‖GeneralPairs.d₂ (b t)-GeneralPairs.d₂ (b sout)‖)+32*Γ*d/‖y t‖^2+
      (2048*Γ/((3/4:ℝ)*d)^3+128*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))*
        (∑i:Fin 4,CorrectedEnergyStatic.variance (μ n i t))+
      (64*Scales.h L^Scales.beta q)*(‖y t‖+(‖GeneralPairs.d₁ (b t)‖+‖GeneralPairs.d₂ (b t)‖)/2):=by
  have h3:=hreg.1
  obtain ⟨_,hv,turn,hm,hg,hcmp⟩:=hreg
  let μ:=canonicalTags h 1
  let d:=Scales.d q L n
  let Γ:=Scales.Gamma q L n
  let F:=HierarchyExteriorFiniteGradient.field q L N n strength (fun k l=>μ k l t)
  let V:=ClusterVarianceDynamics.exteriorField (fun i=>Γ*strength i) (μ n)
    (fun s=>canonicalVelocity ((h.evolution 1).vorticity s))
  let Z:=reference h 1 t+(Scales.R L n:Plane)
  let rad:=C.δloc*Scales.R L n
  let S:=Metric.ball Z (2*rad)
  have hd:0<d:=Scales.d_pos q L n
  have hδ0:0<C.δloc:=hg.2.1.1
  have hδ64:C.δloc≤1/64:=hg.2.1.2.1.le
  have hrad:0<rad:=mul_pos hδ0 (Scales.R_pos L n)
  have he:sout∈Icc (0:ℝ) H:=
    (BootstrapSectionTimes.section_mem (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout)
      hg.1.1 (tags h) (N-n)).2 sout (by simpa only [BootstrapSectionTimes.outgoing,if_pos hn] using hout)
  have htH:t∈Icc (0:ℝ) H:=⟨he.1.trans ht.1.le,ht.2.le⟩
  have ht1:t∈Ioo (0:ℝ) 1:=⟨he.1.trans_lt ht.1,ht.2.trans_le hg.1.2⟩
  have hu:=on_unit h h3 1
  have hCur (k:ℕ) (l:Fin 4) (a:ℝ≥0∞):MemLp (μ k l t) a volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hu.1 (hu.2.2 k l).1 ((disk_properties h 1 k l).1 a) t (Ioo_subset_Icc_self ht1)).1
  have hp (k:ℕ) (l:Fin 4):=ActiveTransportTransfer.properties_of_original_transport
    (hu.1.inverse_at t (Ioo_subset_Icc_self ht1)) ((hu.2.2 k l).1 t (Ioo_subset_Icc_self ht1))
    (memLp_one_iff_integrable.mp ((disk_properties h 1 k l).1 1)) (Eventually.of_forall (disk_properties h 1 k l).2.1)
  have hMass (k:ℕ) (l:Fin 4):(∫x,μ k l t x)=1:=(hp k l).2.2.trans (disk_properties h 1 k l).2.2.1
  have hb (u:ℝ) (hU:u∈Icc (0:ℝ) H) (l:Fin 4):centroid (μ n l) u=BootstrapFinitePair.centers h 1 n u l:=
    integral_congr_ae (((hu.2.2 n l).2.2 u ⟨hU.1,hU.2.trans hg.1.2⟩).mono fun x hx=>congrArg (fun w:ℝ=>w • x) hx)
  have hGeom:=pair_geometry ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone hn htH ht.1.le hout
  have hEntry:=pair_geometry ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone hn he le_rfl hout
  have hGeo:=(BootstrapStageMaterial.geometry ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone 1 htH).2
  have hPairStage:BootstrapSectionTimes.inStage q L N n H C.hStar C.Rout (tags h) 1 .pair t:=⟨rfl,sout,ht.1.le,hout⟩
  have hGap (i j:Fin 4) (hij:j≠i):(3/4:ℝ)*d≤‖centroid (μ n i) t-centroid (μ n j) t‖:=by
    simpa only [Lemma42StageGeometry.allowance,if_pos hPairStage] using
      hGeo.separation n hn i j (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩)
  have hcore (i:Fin 4):∀ᵐx∂(volume:Measure Plane),
      x∉Metric.ball (centroid (μ n i) t) (pairRadius h n sout*d)→μ n i t x=0:=by
    rw [hb t htH]
    exact vanishes_off h3 1 n i (Ioo_subset_Icc_self ht1) (hGeom.core i)
  have hInit:SignedHierarchyData.finiteDatum q L (N+1) (h.initialCenters 1)=ᵐ[volume]
      HierarchyVelocitySplitting.density q L N strength (initial h 1):=Eventually.of_forall (fun x=>congrFun (initial_partition h 1) x)
  have hU:canonicalVelocity ((h.evolution 1).vorticity t)=canonicalVelocity (HierarchyVelocitySplitting.density q L N strength (fun k l=>μ k l t)):=by
    funext x
    exact (TransportedHierarchyIdentification.canonical_at q L N strength hu.1 hu.2.1
      (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
      μ (initial h 1) (fun k _ l=>(hu.2.2 k l).1) hInit (fun k _ l=>(disk_properties h 1 k l).1 1)
      (fun k _ l=>(disk_properties h 1 k l).1 ⊤) t (Ioo_subset_Icc_self ht1) x).2.2.2.1
  have hV:V t=F:=by
    funext x
    change canonicalVelocity ((h.evolution 1).vorticity t) x-canonicalVelocity _ x=_
    rw [hU]
    change canonicalVelocity (HierarchyVelocitySplitting.density q L N strength (fun k l=>μ k l t)) x-
      canonicalVelocity (fun y=>∑l:Fin 4,(Scales.Gamma q L n*strength l)*μ n l t y) x=_
    simpa only [Finset.sdiff_self,Finset.sum_empty,add_zero,Γ,ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity] using
      (CanonicalPairExteriorMaterialC1.canonical_split q L hn strength (fun k l=>μ k l t) Finset.univ x
        (fun k _ l=>hCur k l 1) (fun k _ l=>hCur k l ⊤)).2.2
  have hC:∀x∈S,ContDiffAt ℝ 2 (V t) x:=by
    have hh:=(HierarchyExteriorSpatialRegularity.spatially_smooth (q:=q) (n:=n)
      hL hδ0.le hδ64 strength (fun k l=>μ k l t) (reference h 1 t)
      (fun k _ l=>(hp k l).1) hGeo.coarse).1
    rw [hV]
    intro x hx
    exact (hh.contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa only [S,Z,rad,mul_assoc] using hx))).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))
  have hA:∀x∈S,‖fderiv ℝ (V t) x‖≤64*Scales.h L^Scales.beta q:=by
    rw [hV]
    intro x hx
    exact (HierarchyExteriorFiniteGradient.gradient_bound h3 hL hScale hδ0.le hδ64 hn strength
      (fun l=>by fin_cases l <;> norm_num [strength]) (fun k l=>μ k l t) (reference h 1 t) x
      (fun k _ l=>(hp k l).1) (fun k _ l=>(hp k l).2.1) (fun k _ l=>hMass k l) hGeo.coarse
      (by simpa only [S,Z,rad,mul_assoc] using Metric.ball_subset_closedBall hx)).2.2
  have hH:∀x∈S,‖fderiv ℝ (fderiv ℝ (V t)) x‖≤256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3):=by
    rw [hV]
    intro x hx
    exact (HierarchyExteriorCoarseHessian.finite_field_hessian_bound h3 hL hδ0.le hδ64 hn strength
      (fun l=>by fin_cases l <;> norm_num [strength]) (fun k l=>μ k l t) (reference h 1 t) x
      (fun k _ l=>(hp k l).1) (fun k _ l=>(hp k l).2.1) (fun k _ l=>hMass k l) hGeo.coarse
      (by simpa only [S,Z,rad,mul_assoc] using hx)).2.2
  have hh:=SourceConvexEntryMidpoint.at_time (by norm_num:(0:ℝ)<1) hu.1 hu.2.1
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (Scales.Gamma_pos q L n).le
    (μ n) (initial h 1 n) (fun l=>(hu.2.2 n l).1) (fun l=>(disk_properties h 1 n l).1 1)
    (fun l=>(disk_properties h 1 n l).1 ⊤) (fun l=>(disk_properties h 1 n l).2.2.2)
    (fun l=>(hu.2.2 n l).2.1) (fun l=>Eventually.of_forall (disk_properties h 1 n l).2.1)
    (fun l=>(disk_properties h 1 n l).2.2.1) ht1 ⟨he.1,he.2.trans hg.1.2⟩ ht.1.le hd
    (mul_pos hGeom.radius_pos hd) (by positivity:(0:ℝ)<(3/4:ℝ)*d)
    (by linarith only [hGeom.receiving,hd]) hcore hGap
    (by simpa only [hb t htH] using hGeom.separation) le_rfl
    (by simpa only [GeneralPairs.d₁,GeneralPairs.d₂,hb t htH] using And.intro hGeom.first.2 hGeom.second.2)
    (by simpa only [GeneralPairs.d₁,GeneralPairs.d₂,hb sout he] using And.intro hEntry.first.1 hEntry.second.1)
    (convex_ball Z (2*rad)) hrad.le (fun i=>hGeo.coarse n hn i)
    (Metric.closedBall_subset_ball (by linarith only [hrad])) hC hA hH
  refine ⟨hh.1,?_⟩
  convert! hh.2 using 1; ring

/-- Explicit small coefficient, before any choice of a stricter cone. -/
def price (q L:ℝ) (C:Constants) (n:ℕ) (age:ℝ):ℝ:=
  1600/(C.c₀^3*C.Kout^2)+32/(C.c₀^2*C.Kout^2)+40000*C.Cpair*(Scales.eta q L n)^2+
    128*Scales.tau q L n*Scales.h L^Scales.beta q+640*Scales.h L^Scales.beta q*age

/-- Both true dipole drifts and the physical pair variance give the signed
entry-relative rate. The original physical elapsed time stays explicit. -/
theorem rate {q L:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout t:ℝ}
    (ht:t∈Ioo sout H)
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout):
    let μ:=canonicalTags h 1
    let b:=fun u i=>centroid (μ n i) u
    let y:=fun u=>GeneralPairs.q (b u)
    let d:=Scales.d q L n
    let Γ:=Scales.Gamma q L n
    let w0:=-kernel (d⁻¹ • GeneralPairs.d₁ (b sout))+kernel (d⁻¹ • GeneralPairs.d₂ (b sout))
    HasDerivAt y (deriv y t) t ∧
    ‖deriv y t-(Γ/d) • w0‖≤(Γ/d)*price q L C n (t-sout)+64*Scales.h L^Scales.beta q*‖y t‖:=by
  have h3:=hreg.1
  obtain ⟨_,hv,turn,hm,hg,hcmp⟩:=hreg
  rcases hg.2.1 with ⟨hδloc,_,_,_,_,_,hK,_,_,_,hCp,_,_,_,_,_,hc0,_,_⟩
  let μ:=canonicalTags h 1
  let b:=fun u i=>centroid (μ n i) u
  let y:=fun u=>GeneralPairs.q (b u)
  let d:=Scales.d q L n
  let Γ:=Scales.Gamma q L n
  let τ:=Scales.tau q L n
  let a:ℝ:=(3/4:ℝ)*d
  let g:=Scales.h L^Scales.beta q
  let D:=400/(C.c₀^3*C.Kout^2)+160*g*(t-sout)
  have hd:0<d:=Scales.d_pos q L n
  have hΓ:0<Γ:=Scales.Gamma_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hg0:0<g:=Real.rpow_pos_of_pos (Scales.h_pos L) _
  have ha:0<a:=by positivity
  have hAge:0≤t-sout:=sub_nonneg.mpr ht.1.le
  have hR:0<Scales.R L n:=Scales.R_pos L n
  have hD:0≤D:=by dsimp only [D];positivity
  have he:sout∈Icc (0:ℝ) H:=
    (BootstrapSectionTimes.section_mem (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout)
      hg.1.1 (tags h) (N-n)).2 sout (by simpa only [BootstrapSectionTimes.outgoing,if_pos hn] using hout)
  have htH:t∈Icc (0:ℝ) H:=⟨he.1.trans ht.1.le,ht.2.le⟩
  have hu:=on_unit h h3 1
  have hb (u:ℝ) (hU:u∈Icc (0:ℝ) H):b u=BootstrapFinitePair.centers h 1 n u:=by
    funext l
    exact integral_congr_ae (((hu.2.2 n l).2.2 u ⟨hU.1,hU.2.trans hg.1.2⟩).mono fun x hx=>congrArg (fun w:ℝ=>w • x) hx)
  have hGeom:=pair_geometry ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone hn htH ht.1.le hout
  have hVsum:(∑i:Fin 4,CorrectedEnergyStatic.variance (μ n i t))≤8*C.Cpair*(d*Scales.eta q L n)^2:=by
    have hEach (i:Fin 4):CorrectedEnergyStatic.variance (μ n i t)≤2*C.Cpair*(d*Scales.eta q L n)^2:=by
      have hp:BootstrapPatchQuantity.quantity d (Scales.eta q L n) (t/τ) (μ n i t)≤2*C.Cpair:=by
        rw [quantity_congr ((hu.2.2 n i).2.2 t ⟨htH.1,htH.2.trans hg.1.2⟩) hd]
        exact (hg.2.2 1 n hn t htH).2.2.1 .pair ⟨rfl,sout,ht.1.le,hout⟩ i
      have hh:CorrectedEnergyStatic.variance (μ n i t)/(d*Scales.eta q L n)^2≤2*C.Cpair:=
        (le_max_left _ _).trans hp
      exact (div_le_iff₀ (sq_pos_of_pos (mul_pos hd (Scales.eta_pos q L n)))).mp hh
    calc
      _≤∑_i:Fin 4,2*C.Cpair*(d*Scales.eta q L n)^2:=Finset.sum_le_sum (fun i _=>hEach i)
      _=_:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  have hDrift (p:Fin 2):‖centroid (μ n (tag p 0)) t-centroid (μ n (tag p 1)) t-
      (centroid (μ n (tag p 0)) sout-centroid (μ n (tag p 1)) sout)‖≤d*D:=by
    have hclock:τ*((t-sout)/τ)=t-sout:=mul_div_cancel₀ _ hτ.ne'
    have hEnd:sout+τ*((t-sout)/τ)=t:=by rw [hclock];ring
    have hh:=SourceNativePairVector.drift ⟨h3,hv,turn,hm,hg,hcmp⟩ hL hScale hδ hcone hn hout
      (div_nonneg (sub_nonneg.mpr ht.1.le) hτ.le) (hEnd.le.trans ht.2.le) p
    change ‖(centroid (μ n (tag p 0)) (sout+τ*((t-sout)/τ))-
      centroid (μ n (tag p 1)) (sout+τ*((t-sout)/τ)))-
      (centroid (μ n (tag p 0)) sout-centroid (μ n (tag p 1)) sout)‖≤
      d*(400/(C.c₀^3*C.Kout^2)+160*g*(τ*((t-sout)/τ))) at hh
    rw [hEnd,hclock] at hh
    exact hh
  have hD1:‖GeneralPairs.d₁ (b t)-GeneralPairs.d₁ (b sout)‖≤d*D:=hDrift 0
  have hD2:‖GeneralPairs.d₂ (b t)-GeneralPairs.d₂ (b sout)‖≤d*D:=hDrift 1
  have hdR:d≤Scales.R L n:=by
    have hp:Scales.positionRatio q L n≤1:=(Scales.positionRatio_le_one_eighth h3 hL n).trans (by norm_num)
    exact (div_le_one (Scales.R_pos L n)).mp hp
  have hHess:g*Scales.R L n^(Scales.nu q-3)≤Γ/d^3:=by
    have hid:Γ/(Scales.R L n)^3=g*Scales.R L n^(Scales.nu q-3):=by
      simpa only [Nat.cast_ofNat] using Scales.ExteriorHierarchySums.Gamma_div_radius_pow q L n 3
    rw [←hid]
    exact div_le_div_of_nonneg_left hΓ.le (pow_pos hd 3) (pow_le_pow_left₀ hd.le hdR 3)
  have hCoeff:2048*Γ/a^3+128*g*Scales.R L n^(Scales.nu q-3)≤5000*Γ/d^3:=by
    calc
      _≤2048*Γ/a^3+128*(Γ/d^3):=by nlinarith only [hHess]
      _=(134528/27:ℝ)*(Γ/d^3):=by dsimp only [a];field_simp;ring
      _≤5000*(Γ/d^3):=mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hΓ.le (pow_pos hd 3).le)
      _=_:=by ring
  have hVar:(2048*Γ/a^3+128*g*Scales.R L n^(Scales.nu q-3))*
      (∑i:Fin 4,CorrectedEnergyStatic.variance (μ n i t))≤(Γ/d)*(40000*C.Cpair*(Scales.eta q L n)^2):=by
    calc
      _≤(2048*Γ/a^3+128*g*Scales.R L n^(Scales.nu q-3))*(8*C.Cpair*(d*Scales.eta q L n)^2):=
        mul_le_mul_of_nonneg_left hVsum (by positivity)
      _≤(5000*Γ/d^3)*(8*C.Cpair*(d*Scales.eta q L n)^2):=
        mul_le_mul_of_nonneg_right hCoeff (by positivity)
      _=_:=by field_simp;ring
  have hDip:(Γ/a^2)*(‖GeneralPairs.d₁ (b t)-GeneralPairs.d₁ (b sout)‖+
      ‖GeneralPairs.d₂ (b t)-GeneralPairs.d₂ (b sout)‖)≤(Γ/d)*(4*D):=by
    calc
      _≤(Γ/a^2)*(d*D+d*D):=mul_le_mul_of_nonneg_left (add_le_add hD1 hD2) (by positivity)
      _=(32/9:ℝ)*((Γ/d)*D):=by dsimp only [a];field_simp;ring
      _≤4*((Γ/d)*D):=mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _=_:=by ring
  have hEll:C.c₀*C.Kout*d≤‖y t‖:=by
    dsimp only [y]
    rw [hb t htH]
    simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg hΓ.le hd.le) (sub_nonneg.mpr ht.1.le))) hc0.le).trans hGeom.cone
  have hPoint:32*Γ*d/‖y t‖^2≤(Γ/d)*(32/(C.c₀^2*C.Kout^2)):=by
    calc
      _≤32*Γ*d/(C.c₀*C.Kout*d)^2:=div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hEll 2)
      _=_:=by field_simp
  have hLen:‖GeneralPairs.d₁ (b t)‖+‖GeneralPairs.d₂ (b t)‖≤4*d:=by
    rw [hb t htH]
    linarith only [hGeom.first.2,hGeom.second.2]
  have hRemote:64*g*(‖y t‖+(‖GeneralPairs.d₁ (b t)‖+‖GeneralPairs.d₂ (b t)‖)/2)≤
      64*g*‖y t‖+(Γ/d)*(128*τ*g):=by
    calc
      _≤64*g*(‖y t‖+2*d):=mul_le_mul_of_nonneg_left (by linarith only [hLen]) (by positivity)
      _=_:=by dsimp only [τ,Scales.tau,d,Γ];field_simp [(Scales.Gamma_pos q L n).ne'];ring
  have hh:=at_time ⟨h3,hv,turn,hm,hg,hcmp⟩ hL hScale hδ hcone hn ht hout
  refine ⟨hh.1,?_⟩
  have hTotal:=(add_le_add (add_le_add (add_le_add hDip hPoint) hVar) hRemote)
  exact hh.2.trans (hTotal.trans_eq (by dsimp only [price,D,g,τ,d,Γ];ring))

/-- The fixed K margin is paid before the single scale L, uniformly in
all indices and all physical outgoing ages at most one. -/
theorem eventually_price {q ε:ℝ} (hq:3≤q) (C:Constants) (hCp:0≤C.Cpair)
    (hK:1600/(C.c₀^3*C.Kout^2)+32/(C.c₀^2*C.Kout^2)<ε):
    ∀ᶠL:ℝ in atTop,∀n:ℕ,∀age∈Icc (0:ℝ) 1,price q L C n age<ε:=by
  let base:=1600/(C.c₀^3*C.Kout^2)+32/(C.c₀^2*C.Kout^2)
  let margin:=ε-base
  let B:=40000*C.Cpair+128
  have hm:0<margin:=sub_pos.mpr hK
  have hB:0≤B:=by dsimp only [B];positivity
  have hDecay:Tendsto (fun L:ℝ=>640*Scales.h L^Scales.beta q) atTop (𝓝 0):=by
    have he:Tendsto (fun L:ℝ=>Real.exp (-Scales.beta q*L)) atTop (𝓝 0):=
      Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos (Scales.beta_pos hq))).mpr tendsto_id)
    have hEq:(fun L:ℝ=>640*Scales.h L^Scales.beta q)=
        (fun L:ℝ=>640*Real.exp (-Scales.beta q*L)):=by
      funext L
      have hExp:Scales.h L^Scales.beta q=Real.exp (-Scales.beta q*L):=by
        rw [Scales.h,←Real.exp_mul]
        congr 1
        ring
      rw [hExp]
    rw [hEq]
    simpa only [mul_zero] using he.const_mul 640
  filter_upwards [Scales.ReferenceBox.eventually_all_small hq hB (half_pos hm),
    hDecay.eventually (gt_mem_nhds (half_pos hm))] with L hw hg
  intro n age hage
  have hgPow:0<Scales.h L^Scales.beta q:=Real.rpow_pos_of_pos (Scales.h_pos L) _
  have hτ:0≤Scales.tau q L n*Scales.h L^Scales.beta q:=mul_nonneg (Scales.tau_pos q L n).le hgPow.le
  have hη:0≤(Scales.eta q L n)^2:=sq_nonneg _
  have hBound:40000*C.Cpair*(Scales.eta q L n)^2+128*Scales.tau q L n*Scales.h L^Scales.beta q≤
      B*Scales.ReferenceBox.width q L n:=by
    dsimp only [B,Scales.ReferenceBox.width]
    nlinarith only [mul_nonneg (show 0≤40000*C.Cpair by positivity) hτ,hη]
  have hAge:640*Scales.h L^Scales.beta q*age≤640*Scales.h L^Scales.beta q:=by
    exact (mul_le_mul_of_nonneg_left hage.2 (by positivity)).trans_eq (mul_one _)
  have hPrice:price q L C n age≤base+B*Scales.ReferenceBox.width q L n+640*Scales.h L^Scales.beta q:=by
    dsimp only [price,base]
    linarith only [hBound,hAge]
  have hStrict:=add_lt_add (hw.2 n) hg
  dsimp only [margin,base] at hStrict hPrice
  linarith only [hStrict,hPrice]

/-- A genuine numerical margin gives a strict signed entry-relative rate,
with the remote linear term retained. No desired slope is an input. -/
theorem strict_rate {q L ε:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout t:ℝ}
    (ht:t∈Ioo sout H)
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout)
    (hSmall:price q L C n (t-sout)<ε):
    let μ:=canonicalTags h 1
    let b:=fun u i=>centroid (μ n i) u
    let y:=fun u=>GeneralPairs.q (b u)
    let d:=Scales.d q L n
    let Γ:=Scales.Gamma q L n
    let w0:=-kernel (d⁻¹ • GeneralPairs.d₁ (b sout))+kernel (d⁻¹ • GeneralPairs.d₂ (b sout))
    HasDerivAt y (deriv y t) t ∧
    ‖deriv y t-(Γ/d) • w0‖<ε*(Γ/d)+64*Scales.h L^Scales.beta q*‖y t‖:=by
  have hh:=rate hreg hL hScale hδ hcone hn ht hout
  refine ⟨hh.1,hh.2.trans_lt ?_⟩
  have hMargin:=mul_lt_mul_of_pos_left hSmall (div_pos (Scales.Gamma_pos q L n) (Scales.d_pos q L n))
  linarith only [hMargin]

end EulerLean.Patch.SourceNativeEntryMidpoint
