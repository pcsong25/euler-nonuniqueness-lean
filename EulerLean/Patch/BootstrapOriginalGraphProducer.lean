import EulerLean.Patch.ClosedNonselfExteriorEstimates
import EulerLean.Patch.BootstrapFiniteMaterial
import EulerLean.Patch.OriginalFamilyLowerGraph
import EulerLean.Patch.BootstrapRegimeComparison
import EulerLean.Patch.BootstrapCoarserClock

/-! The Section 7 analytic disk theorem applied on the original physical
Euler histories. Its input consists of the material carriers and their
physical separations throughout the proposed interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapOriginalGraphProducer
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic ConfigurationField
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeComparison
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyMatchedLowerCoordinatePhaseC1
open scoped ENNReal

def bound : ℝ :=
  let c:ℝ := 1/8
  7*((512/c^2)+(33554432/c^4)+(1179648/c^4)*(16/c)^2)*(16/c)

theorem eventually_from_geometry {κ Λ Cg τStar J Cp Cchart Cpatch Cproj Cy Cphase η₀ q δ:ℝ}
    (hκ:0<κ) (hη:0<η₀) (h3:3≤q) (hδ:0<δ) (hδmax:δ≤1/64)
    (producer:RawGraphApplication (1/8) (1/2) κ Λ (1/8) bound Cg τStar J Cp Cchart Cpatch Cproj
      Cy Cphase (comparisonConstant Cy Cphase) η₀ hκ) :
    ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {T:ℝ} (σ:Fin 2→ℝ→ℕ→ℝ),
    0<T → T≤1 → n≤N →
    (∀mode t (_:t∈Icc (0:ℝ) T),∀j:Fin n,σ mode t j=1/2) →
    (∀mode t (_:t∈Icc (0:ℝ) T),ClosedNonselfExteriorEstimates.GeometryAt q L δ (1/8) N
      (canonicalTags h mode) (σ mode t) t (reference h mode t)) →
    ∃G:Graphs n,GraphComparisonData (1/8) q L T κ Λ (1/2) (1/8) bound Cg τStar J Cp
      Cchart Cpatch Cproj Cy Cphase (comparisonConstant Cy Cphase) hκ (fun _=>N) strength
      (fun mode=>(h.evolution mode).vorticity) (canonicalTags h) n G := by
  filter_upwards [eventually_scale_admissible h3,SourceEtaSmall.eventually_all_small h3 hη,
    ConcentricMarginParameters.eventually_margin hδ 1] with L hl hsmall hmargin
  intro N n hq h T σ hT hT1 hn matchObserver hgeo
  have horig (mode:Fin 2):=on_unit h h3 mode
  have hd (mode:Fin 2) (k:ℕ) (i:Fin 4):=disk_properties h mode k i
  have hDisk (mode:Fin 2) (j:Fin n) (i:Fin 4) : initial h mode j i=ᵐ[volume]
      InitialClusterEnergy.translatedDensity (a q L j) (h.initialCenters mode j i):= by
    apply Eventually.of_forall
    intro x
    simp only [initial,TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg]
  exact producer (H:=fun _=>1) (N:=fun _=>N) hT (fun _=>hT1)
    h3 hl.1 hl.2 hδ.le hδmax (by simpa only [mul_one] using hmargin) (fun _=>hn)
    (fun j=>(hsmall.2 j).2.1) strength (fun i=>by fin_cases i <;> norm_num [strength])
    (fun mode=>(horig mode).1) (fun mode=>(horig mode).2.1)
    (fun mode=>OriginalFiniteDiskNorms.mem_finite _ _ _ (h.initialCenters mode) 1)
    (fun mode=>OriginalFiniteDiskNorms.mem_finite _ _ _ (h.initialCenters mode) ⊤)
    (canonicalTags h) (initial h) σ (fun mode t ht j hj=>(hgeo mode t ht).lower j hj)
    (fun mode t ht=>(hgeo mode t ht).upper) matchObserver
    (fun mode j _ i=>((horig mode).2.2 j i).1) (fun mode=>Eventually.of_forall (congrFun (initial_partition h mode)))
    (fun mode j _ i=>(hd mode j i).1 1) (fun mode j _ i=>(hd mode j i).1 ⊤)
    (fun mode j _ i=>Eventually.of_forall (hd mode j i).2.1) (fun mode j _ i=>(hd mode j i).2.2.1)
    (fun mode j _ i=>(hd mode j i).2.2.2) (fun mode j _ i=>((horig mode).2.2 j i).2.1)
    (fun mode t ht=>(hgeo mode t ht).separation) (fun mode t ht=>(hgeo mode t ht).coarse)
    (fun mode t ht=>(hgeo mode t ht).core) (fun mode j i=>h.initialCenters mode j i) hDisk

end EulerLean.Patch.BootstrapOriginalGraphProducer
