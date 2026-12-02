/-
The actual initial disk belongs to the analytic-prefix set, source PDF87.
Its raw first moment is proved from the true centered chart before the
profile is placed at that moment. The corrected initial value is retained
literally, so neither a future budget nor an energy law is assumed.
-/
import EulerLean.Patch.WienerAdmissiblePrefix
import EulerLean.Patch.WienerPhysicalDensityFlow

noncomputable section
namespace EulerLean.Patch.WienerInitialPrefix
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerSlowPhysicalEvolution WienerAdmissiblePrefix
open scoped Topology
local notation "E"=>Space ℤ

/-- The zero chart is the literal normalized physical disk. -/
theorem density_zero {κ η:ℝ} (hκ:0≤κ) (hη:0<η) (b:Plane):
    initialDensity hκ η b (0:E)=fun x=>DiskDensity.density η (x-b):=by
  funext x
  have hh:=WienerPhysicalDensityFlow.initial_density hκ hη (1:ℝ)
    (g:=fun _:ℝ=>(0:E)) (c:=fun _:ℝ=>b) rfl rfl x
  simpa only [WienerPhysicalDensityFlow.density,initialDensity,zero_div,one_mul] using hh

theorem initial_admissible {η ε κstar Λ M L:ℝ} (hη:0<η) (hκ:0≤κstar) (hM:0≤M)
    {V:ℝ→Plane→Plane} {μ:ℝ→Plane→ℝ} {b:Plane}
    (hInitial:μ 0=ᵐ[volume] initialDensity hκ η b (0:E)):
    AdmissibleAt η ε κstar Λ M
      (wienerNorm κstar 1 (WienerIntrinsicProfile.corrected η ε V μ 0)) L V μ 0:=by
  have hReal:WienerReality.reality (0:E)=0:=by
    apply lp.ext
    funext m
    rw [WienerReality.reality_apply]
    change star (0:ℂ)=0
    exact star_zero _
  have hRep:WienerIntrinsicProfile.Represents η (μ 0) κstar b (0:E):=
    ⟨hκ,by simp,by simp,hReal,hInitial⟩
  have hb:MaterialDiskForcingTime.firstMoment μ 0=b:=(WienerIntrinsicProfile.firstMoment_eq hη hRep).2
  simp only [AdmissibleAt,mul_zero,sub_zero,zero_div,add_zero]
  refine ⟨hκ,(0:E),by simpa only [norm_zero] using hM,hReal,by simp,?_,le_rfl⟩
  have hEq:initialDensity hκ η (MaterialDiskForcingTime.firstMoment μ 0) (0:E)=
      initialDensity hκ η b (0:E):=congrArg (fun c:Plane=>initialDensity hκ η c (0:E)) hb
  have hAE:initialDensity hκ η b (0:E)=ᵐ[volume]
      initialDensity hκ η (MaterialDiskForcingTime.firstMoment μ 0) (0:E):=
    Eventually.of_forall (fun x=>congrFun hEq.symm x)
  have hAt (r:ℝ) (hr:0≤r) (e:r=κstar):μ 0=ᵐ[volume]
      initialDensity hr η (MaterialDiskForcingTime.firstMoment μ 0) (0:E):=by
    subst r
    exact hInitial.trans hAE
  exact hAt (κstar-Λ*0) (by simpa only [mul_zero,sub_zero] using hκ) (by simp)

theorem zero_mem {η ε κstar Λ M L H:ℝ} (hη:0<η) (hκ:0≤κstar) (hM:0≤M) (hH:0≤H)
    {V:ℝ→Plane→Plane} {μ:ℝ→Plane→ℝ} {b:Plane}
    (hInitial:μ 0=ᵐ[volume] initialDensity hκ η b (0:E)):
    (0:ℝ)∈prefixes η ε κstar Λ M
      (wienerNorm κstar 1 (WienerIntrinsicProfile.corrected η ε V μ 0)) L H V μ:=by
  refine ⟨⟨le_rfl,hH⟩,?_⟩
  intro t ht
  have he:t=0:=le_antisymm ht.2 ht.1
  subst t
  exact initial_admissible hη hκ hM hInitial

end EulerLean.Patch.WienerInitialPrefix
