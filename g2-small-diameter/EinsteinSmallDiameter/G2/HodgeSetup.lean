import EinsteinSmallDiameter.G2.StandardForm
import EinsteinSmallDiameter.G2.StandardCoeffIdentities
import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
import Mathlib.Analysis.InnerProductSpace.Orientation

/-!
# The orientation `o7` of `ℝ⁷` and the volume form on basis tuples

The orientation is the one with `vol = -e⁰¹²³⁴⁵⁶` (it is forced by
`(ι_u φ) ∧ (ι_v φ) ∧ φ = 6 g(u,v) vol` for `φ = φ₀`, see `HodgeIdentities.lean`).  We define
`o7 = -(orientation of the standard basis)`.  The volume form of `o7` on a tuple of standard
basis vectors is `-sgnProd` (`vol_e_comp`), where `sgnProd` is the sign function of
`StandardCoeffIdentities.lean`.
-/

open scoped RealInnerProductSpace
open Module

namespace EinsteinSmallDiameter
namespace G2
open E7

/-- `ℝ⁷ = E7` has dimension `7`. -/
instance finrank_E7 : Fact (finrank ℝ E7 = 7) :=
  ⟨by
    have : finrank ℝ (EuclideanSpace ℝ (Fin 7)) = 7 := by simp
    exact this⟩

/-- The standard orthonormal basis `e 0, …, e 6` of `E7`. -/
noncomputable def eb : OrthonormalBasis (Fin 7) ℝ E7 :=
  (EuclideanSpace.basisFun (Fin 7) ℝ : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7)))

theorem eb_apply (i : Fin 7) : eb i = e i := by
  ext j
  change ((EuclideanSpace.basisFun (Fin 7) ℝ) i) j = (if j = i then 1 else 0)
  simp [EuclideanSpace.basisFun_apply]


/-- **The orientation `o7`**: `vol = -e⁰¹²³⁴⁵⁶`, i.e. the opposite of the orientation of the
standard basis. -/
noncomputable def o7 : Orientation ℝ E7 (Fin 7) := -eb.toBasis.orientation

/-- `vol_{o7} = -det` of the standard basis. -/
theorem vol_o7 : o7.volumeForm = -eb.toBasis.det := by
  rw [o7, Orientation.volumeForm_neg_orientation, Orientation.volumeForm_robust _ eb rfl]

/-- **Characterisation of `o7`**: the volume form of `o7` evaluated on the standard basis
`(e 0, …, e 6)` is `-1`, i.e. `vol = -e⁰¹²³⁴⁵⁶`. -/
theorem vol_o7_e : o7.volumeForm ![e 0, e 1, e 2, e 3, e 4, e 5, e 6] = -1 := by
  have h : (![e 0, e 1, e 2, e 3, e 4, e 5, e 6] : Fin 7 → E7) = (eb : Fin 7 → E7) := by
    funext i; fin_cases i <;> simp [eb_apply]
  have h1 := eb.toBasis.det_self
  rw [OrthonormalBasis.coe_toBasis] at h1
  rw [vol_o7, h]
  simp [h1]

/-- `o7` is the only orientation of `ℝ⁷` with `vol(e₀,…,e₆) = -1` (an orientation is determined by
the sign of its volume form on one basis). -/
theorem eq_o7_of_vol (o : Orientation ℝ E7 (Fin 7))
    (h : o.volumeForm ![e 0, e 1, e 2, e 3, e 4, e 5, e 6] = -1) : o = o7 := by
  have hb : (![e 0, e 1, e 2, e 3, e 4, e 5, e 6] : Fin 7 → E7) = (eb : Fin 7 → E7) := by
    funext i; fin_cases i <;> simp [eb_apply]
  rw [hb] at h
  by_cases ho : eb.toBasis.orientation = o
  · rw [o.volumeForm_robust eb ho, ← OrthonormalBasis.coe_toBasis, Basis.det_self] at h
    norm_num at h
  · have h2 : eb.toBasis.orientation = -o := by
      rcases Orientation.eq_or_eq_neg eb.toBasis.orientation o
        (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact finrank_E7.out.symm) with h3 | h3
      · exact absurd h3 ho
      · exact h3
    rw [o7, h2]
    exact (neg_neg o).symm

end G2
end EinsteinSmallDiameter
