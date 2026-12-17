import EinsteinSmallDiameter.Approx.CurvatureEquivAux1

/-!
# Stage 3: equivariance of `curvF`

`curvF_equivariant` is assembled from `Curv.CE.curvAt_act` and `Curv.CE.exists_piDat`
(`Approx/CurvatureEquivAux1.lean` and its successors).
-/

open scoped ContDiff Manifold
namespace EinsteinSmallDiameter
namespace Approx
open Construction Nil Curv Construction.PrequantumCert

/-- **Stage 3.** `curvF` is `Π̂`-equivariant with the orientation character (F2): `g^*F = w(g) F`.
Proof: `curvF = curvRough` (`curvF_val'`), `curvAt_act` (equivariance of `curvAt` with the coordinate data of `g`,
`exists_piDat`); the lemmas are in `CurvatureEquivAux1.lean`. -/
theorem curvF_equivariant (P : Params) (h23 : P.L2 = P.L3) : FormEquivariant (curvF P) := by
  intro g y v
  obtain ⟨A, w, ⟨D⟩, hd, hw⟩ := Curv.CE.exists_piDat g
  have e := Curv.CE.curvAt_act D P h23 g.2 (by rw [hw]) (y : H) y.2
  have e2 := DFunLike.congr_fun e (v)
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at e2
  rw [curvF_val' P h23]
  simp only [hd]
  rw [← hw]
  exact e2

end Approx
end EinsteinSmallDiameter
