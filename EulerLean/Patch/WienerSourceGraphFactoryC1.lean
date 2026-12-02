/-
ONE prior source numerical choice and TWO actual material graph selections,
source PDF26--27/86--88. Only INTERIOR material norm data enter History;
actual transport derives the closed gradient bounds and all initial
certificates. Closed V and FULL closed spatial Jacobian are merely C0. Spatial slices
are smooth on OPEN balls, and actual time-C1 V/Jacobian data are required
ONLY on the interior open tube. The actual C1 source graph factory is
invoked ONCE before all scales, lifetimes, signs and both histories.
Each branch selects its graph ONCE, retaining original equations, literal
initial disk, full physical graph properties and all-time admissibility.
Evolution is a transparent OUTPUT predicate, never a supplied existence
or PDE field. No norm, ODE, energy, graph cap or analytic path is added
to History. Final single-C comparison packaging is separate.
-/
import EulerLean.Patch.WienerSourceContractC1
import EulerLean.Patch.WienerInteriorSourceGraphC1

noncomputable section
namespace EulerLean.Patch.WienerSourceGraphFactoryC1
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerAdmissiblePrefix WienerSourceContractC1
open WienerSourceContract (Evolution)
open scoped Topology ENNReal
local notation "E"=>Space ℤ

theorem exists_parameters {Rext κstar M:ℝ} (hRext:0<Rext) (hκpos:0<κstar)
    (hκmax:κstar≤1/4) (hM:0≤M):
    ∃K>0,∃Kloc>0,∃Λ>0,∃τ>0,∃η₀>0,
      Kloc=8*(K+16*DiskForcingCoefficients.boundConstant*M+1) ∧ η₀<Rext/16 ∧
      Λ*τ≤κstar/4 ∧ 3*WienerMaterialResidualTame.boundConstant M M*(K+1)<Λ ∧
      (3/2:ℝ)*WienerDifferenceRadiusBounds.boundConstant M
        (K+16*DiskForcingCoefficients.boundConstant*M) (κstar/2)<Λ ∧
      (3/2:ℝ)*(32768*Kloc+2000*M)+Kloc<Λ ∧
      (∀η∈Ioc (0:ℝ) η₀,η≤(Rext/32)/16 ∧ η≤1 ∧ 0<Kloc*η^2 ∧
        Kloc*η^2≤min ((Rext/32)/64) (1/1024:ℝ) ∧
        (K+16*DiskForcingCoefficients.boundConstant*M)*η^2≤Kloc*η^2/8 ∧
        (K+16*DiskForcingCoefficients.boundConstant*M)*η^2≤1/1024) ∧
      ∀{η T₀ ε:ℝ},η∈Ioc (0:ℝ) η₀→0<T₀→ε^2=1→
      ∀{u X Y:Fin 2→ℝ→Plane→Plane} {μ:Fin 2→ℝ→Plane→ℝ} {μ₀:Fin 2→Plane→ℝ}
        {V:Fin 2→ℝ→Plane→Plane} {U:Fin 2→Set (ℝ×Plane)} {b₀:Fin 2→Plane},
      (∀i:Fin 2,History (T:=T₀) (η:=η) (ε:=ε) (R:=Rext) (M:=M)
        (u i) (X i) (Y i) (μ i) (μ₀ i) (V i) (U i) (b₀ i))→
      ∃G:Fin 2→ℝ→E,
        (∀i:Fin 2,Evolution (η:=η) (H:=min T₀ τ) (ε:=ε) (Λ:=Λ)
          (J:=K+16*DiskForcingCoefficients.boundConstant*M) hκpos (μ i) (V i) (G i)) ∧
        ∀i:Fin 2,∀t∈Icc (0:ℝ) (min T₀ τ),AdmissibleAt η ε κstar Λ
          ((K+16*DiskForcingCoefficients.boundConstant*M)*η^2)
          (16*DiskForcingCoefficients.boundConstant*M*η^2)
          (WienerMaterialResidualTame.boundConstant M M*(K+1)*η^2) (V i) (μ i) t:=by
  classical
  obtain ⟨K,hK,Kloc,hKloc,Λ,hΛ,τ,hτ,η₀,hη₀,hLevel,hηR,hTime,hAbs,hDiff,hSlope,hSmall,hAll⟩:=
    WienerInteriorSourceGraphC1.exists_parameters hRext hκpos hκmax hM
  refine ⟨K,hK,Kloc,hKloc,Λ,hΛ,τ,hτ,η₀,hη₀,hLevel,hηR,hTime,hAbs,hDiff,hSlope,hSmall,?_⟩
  intro η T₀ ε hη hT₀ hε u X Y μ μ₀ V U b₀ hHistory
  have hBranch (i:Fin 2):∃g:ℝ→E,
      Evolution (η:=η) (H:=min T₀ τ) (ε:=ε) (Λ:=Λ)
        (J:=K+16*DiskForcingCoefficients.boundConstant*M) hκpos (μ i) (V i) g ∧
      ∀t∈Icc (0:ℝ) (min T₀ τ),AdmissibleAt η ε κstar Λ
        ((K+16*DiskForcingCoefficients.boundConstant*M)*η^2)
        (16*DiskForcingCoefficients.boundConstant*M*η^2)
        (WienerMaterialResidualTame.boundConstant M M*(K+1)*η^2) (V i) (μ i) t:=by
    obtain ⟨hflow,htransport,hμ,hSupport,hU,hVC,hV,hG,hSlice,hJ,hDivClosed,hCurlClosed,hDiv,hCurl,hTube,hNorm,hfield,hInitial⟩:=hHistory i
    have hh:=hAll hη hT₀ hε hflow htransport hμ hSupport hU hVC hV hG hSlice hJ hDivClosed hCurlClosed hDiv hCurl hTube hNorm hfield hInitial
    obtain ⟨hAd,g,hEvolution⟩:=hh
    exact ⟨g,hEvolution,hAd⟩
  choose G hEvolution hAd using hBranch
  exact ⟨G,hEvolution,hAd⟩

end EulerLean.Patch.WienerSourceGraphFactoryC1
