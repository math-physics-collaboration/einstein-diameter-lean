import EinsteinSmallDiameter.Existence.CoreStep2Aux2

open Module TauCeti Set
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep2Aux
open AsdAux

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [_i : Fact (finrank ℝ V = 4)] (o : Orientation ℝ V (Fin 4))

/-- The 1-form `⟨u, ·⟩`-dual: `E1 u` with `⟨γ, E1 u⟩ = γ(u)`. -/
noncomputable def E1 (u : Fin 1 → V) : V [⋀^Fin 1]→L[ℝ] ℝ :=
  alternatingFormEquiv V 1 (exteriorPower.ιMulti ℝ 1 u)

theorem inner_E1 (γ : V [⋀^Fin 1]→L[ℝ] ℝ) (u : Fin 1 → V) :
    alternatingFormInner V 1 γ (E1 u) = γ u := by
  rw [alternatingFormInner_apply, E1, LinearEquiv.symm_apply_apply,
    inner_alternatingFormEquiv_symm_ιMulti]

/-- `(∗γ)(v) = ⟨γ, -∗E1 v⟩` for a 3-form `γ` in dimension 4. -/
theorem star3_apply (h31 : 3 + 1 = finrank ℝ V) (h13 : 1 + 3 = finrank ℝ V)
    (γ : V [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin 1 → V) :
    o.formHodgeStar h31 γ v =
      alternatingFormInner V 3 γ (-(o.formHodgeStar h13 (E1 v))) := by
  have e1 : o.formHodgeStar h31 (o.formHodgeStar h13 (E1 v)) = -E1 v := by
    rw [o.formHodgeStar_formHodgeStar h13 h31]; ext w; norm_num
  have h := o.alternatingFormInner_formHodgeStar h31 γ (o.formHodgeStar h13 (E1 v))
  rw [e1, map_neg] at h
  rw [map_neg (alternatingFormInner V 3 γ), ← h, inner_E1]
  simp

end CoreStep2Aux
end Existence
end EinsteinSmallDiameter
