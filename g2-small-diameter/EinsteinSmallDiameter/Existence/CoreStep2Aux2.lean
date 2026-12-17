import EinsteinSmallDiameter.Existence.CoreStep2Aux1
import EinsteinSmallDiameter.Existence.CoreStep1AuxB4

open Module TauCeti Set
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep2Aux
open AsdAux

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [_i : Fact (finrank ℝ V = 4)] (o : Orientation ℝ V (Fin 4))
  (F : OrthonormalBasis (Fin 4) ℝ V) (hs' : o.volumeForm ⇑F = -1)

theorem swap2 (β : V [⋀^Fin 2]→L[ℝ] ℝ) (p q : Fin 4) :
    β ![F q, F p] = - β ![F p, F q] := by
  have := β.map_swap (![F p, F q]) (i := 0) (j := 1) (by decide)
  have e : (![F p, F q] ∘ Equiv.swap 0 1) = ![F q, F p] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [e] at this
  exact this

include hs' in
theorem star_pair (hkl : 2 + 2 = finrank ℝ V) (β : V [⋀^Fin 2]→L[ℝ] ℝ) (p q : Fin 4) :
    o.formHodgeStar hkl β ![F p, F q] =
      alternatingFormInner V 2 β (o.formHodgeStar hkl (E2 ![F p, F q])) := by
  rw [← o.alternatingFormInner_formHodgeStar_left even_two hkl, ← inner_E2]


include hs' in
theorem asd_alg (hkl : 2 + 2 = finrank ℝ V) (β : V [⋀^Fin 2]→L[ℝ] ℝ)
    (h0 : β ![F 0, F 1] = β ![F 2, F 3]) (h1 : β ![F 0, F 2] = - β ![F 1, F 3])
    (h2 : β ![F 0, F 3] = β ![F 1, F 2]) : o.formHodgeStar hkl β = -β := by
  have s23 := swap2 F β 2 3
  have s13 := swap2 F β 1 3
  have s12 := swap2 F β 1 2
  have s01 := swap2 F β 0 1
  have s02 := swap2 F β 0 2
  have s03 := swap2 F β 0 3
  have k01 : o.formHodgeStar hkl β ![F 0, F 1] = - β ![F 0, F 1] := by
    rw [star_pair o F hs' hkl, sE01 o F hs' hkl, map_neg, inner_E2]; linarith
  have k02 : o.formHodgeStar hkl β ![F 0, F 2] = - β ![F 0, F 2] := by
    rw [star_pair o F hs' hkl, sE02 o F hs' hkl, inner_E2]; linarith
  have k03 : o.formHodgeStar hkl β ![F 0, F 3] = - β ![F 0, F 3] := by
    rw [star_pair o F hs' hkl, sE03 o F hs' hkl, map_neg, inner_E2]; linarith
  have k23 : o.formHodgeStar hkl β ![F 2, F 3] = - β ![F 2, F 3] := by
    rw [star_pair o F hs' hkl, sE23 o F hs' hkl, map_neg, inner_E2]; linarith
  have k13 : o.formHodgeStar hkl β ![F 1, F 3] = - β ![F 1, F 3] := by
    rw [star_pair o F hs' hkl, sE13 o F hs' hkl, inner_E2]; linarith
  have k12 : o.formHodgeStar hkl β ![F 1, F 2] = - β ![F 1, F 2] := by
    rw [star_pair o F hs' hkl, sE12 o F hs' hkl, map_neg, inner_E2]; linarith
  refine ext_basis2 F fun p q hpq => ?_
  have sw : ∀ p q : Fin 4, o.formHodgeStar hkl β ![F q, F p] = - o.formHodgeStar hkl β ![F p, F q] :=
    fun p q => swap2 F (o.formHodgeStar hkl β) p q
  simp only [ContinuousAlternatingMap.neg_apply]
  fin_cases p <;> fin_cases q <;> simp at hpq ⊢ <;>
    linarith [sw 0 1, sw 0 2, sw 0 3, sw 1 2, sw 1 3, sw 2 3]

end CoreStep2Aux
end Existence
end EinsteinSmallDiameter
