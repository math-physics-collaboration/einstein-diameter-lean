import EinsteinSmallDiameter.Existence.SolvInstSymbOps2
import EinsteinSmallDiameter.Existence.SolvInstSymbDirac

/-!
# The explicit symbols `σ(Op)(ξ) = A ∘ σ(d)(ξ) ∘ C` of the `ExplT` packages

For each `explT_*` of `SolvInstSymbOps*.lean`/`SolvInstSymbDirac.lean`, the field `symb` evaluated on a
vector: only the `d` part contributes (`dSymb D k x ξ = σ(d : Ω^k → Ω^(k+1))(ξ)`, i.e. `ξ ∧ ·`, see
`symbol_dSec_eq`), the order-zero summands have symbol `0`.
-/

open scoped Manifold ContDiff
open Bundle TauCeti

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

variable (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))

/-- `σ(D.P)(ξ) = σ(d)(ξ)`. -/
theorem explT_P_symb (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ)
    (v : FormBundle D.toSevenManifold 3 x) :
    (explT_P D o).symb x ξ v = dSymb D 3 x ξ v := by
  simp [explT_P, ExplT.add, ExplT.smul, ExplT.ptComp, ExplT.pt, ExplT.congr] <;> rfl

/-- `σ(d ∘ P)(ξ) = -τ₀ σ(d)(ξ) ∘ Θ'`. -/
theorem explT_dP_symb (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ)
    (v : FormBundle D.toSevenManifold 3 x) :
    (explT_dP D o).symb x ξ v = (-D.τ₀) • dSymb D 4 x ξ (dThetaL D x v) := by
  simp [explT_dP, ExplT.smul, ExplT.ptComp, ExplT.compPt, ExplT.congr] <;> exact (neg_smul _ _).symm

/-- `σ(𝔤*)(ξ) = G₂ ∘ σ(d)(ξ) ∘ ⋆`. -/
theorem explT_gauge_symb (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ)
    (v : FormBundle D.toSevenManifold 3 x) :
    (explT_gauge D o).symb x ξ v = sdoG2 D x (dSymb D 4 x ξ (starL D x v)) := by
  simp [explT_gauge, ExplT.add, ExplT.smul, ExplT.ptComp, ExplT.compPt, ExplT.pt, ExplT.congr] <;> rfl

/-- `σ(𝔤* ∘ 𝖳)(ξ) = G₂ ∘ σ(d)(ξ) ∘ ⋆ ∘ 𝖳`. -/
theorem explT_gaugeT_symb (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ)
    (v : FormBundle D.toSevenManifold 3 x) :
    (explT_gaugeT D o).symb x ξ v = sdoG2 D x (dSymb D 4 x ξ (starL D x (opTL D x v))) := by
  simp [explT_gaugeT, explT_gauge, ExplT.add, ExplT.smul, ExplT.ptComp, ExplT.compPt, ExplT.pt, ExplT.congr] <;> rfl

/-- `σ(𝔞)(ξ) = A₂ ∘ σ(d)(ξ)`. -/
theorem explT_a_symb (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ)
    (v : FormBundle D.toSevenManifold 3 x) :
    (explT_a D o).symb x ξ v = sdoA2 D x (dSymb D 3 x ξ v) := by
  simp [explT_a, ExplT.add, ExplT.smul, ExplT.ptComp, ExplT.compPt, ExplT.pt, ExplT.congr] <;> rfl

/-- `σ(𝔤_φ)(ξ) = σ(d)(ξ) ∘ ι_·φ`. -/
theorem explT_gmap_symb (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ)
    (v : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) :
    (explT_gmap D o).symb x ξ v = dSymb D 2 x ξ (intL D D.φ x v) := by
  simp [explT_gmap, ExplT.add, ExplT.smul, ExplT.ptComp, ExplT.compPt, ExplT.pt, ExplT.congr] <;> rfl

/-- `σ(V ↦ d(ι_Vψ))(ξ) = σ(d)(ξ) ∘ ι_·ψ`. -/
theorem explT_muVec_symb (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ)
    (v : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) :
    (explT_muVec D o).symb x ξ v = dSymb D 3 x ξ (intL D D.ψ x v) := rfl

/-- `σ(u ↦ d(uφ))(ξ) = σ(d)(ξ) ∘ (· φ)`. -/
theorem explT_muFun_symb (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ)
    (v : FormBundle D.toSevenManifold 0 x) :
    (explT_muFun D o).symb x ξ v = dSymb D 3 x ξ (scalL D x v) := rfl

/-- `σ(V ↦ d*V♭)(ξ) = (-⋆) ∘ σ(d)(ξ) ∘ ⋆ ∘ ♭`. -/
theorem explT_dstar_symb (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ)
    (v : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) :
    (explT_dstar D o).symb x ξ v = negStarL70 D x (dSymb D 6 x ξ (starL16 D x (flatL D x v))) := by
  simp [explT_dstar, ExplT.add, ExplT.smul, ExplT.ptComp, ExplT.compPt, ExplT.pt, ExplT.congr] <;> rfl

/-- `σ(V ↦ E_s d(ι_Vψ))(ξ) = E_s ∘ σ(d)(ξ) ∘ ι_·ψ`. -/
theorem explT_diracVec_symb (s : ℝ) (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ)
    (v : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) :
    (explT_diracVec D o s).symb x ξ v = diracL D s x (dSymb D 3 x ξ (intL D D.ψ x v)) := by
  simp [explT_diracVec, ExplT.ptComp, explT_muVec] <;> rfl

/-- `σ(u ↦ E_s d(uφ))(ξ) = E_s ∘ σ(d)(ξ) ∘ (· φ)`. -/
theorem explT_diracFun_symb (s : ℝ) (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ)
    (v : FormBundle D.toSevenManifold 0 x) :
    (explT_diracFun D o s).symb x ξ v = diracL D s x (dSymb D 3 x ξ (scalL D x v)) := by
  simp [explT_diracFun, ExplT.ptComp, explT_muFun] <;> rfl

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
