import EinsteinSmallDiameter.MainStatement
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lebesgue measure on `E7`

`EinsteinSmallDiameter.E7` is a `def` for `EuclideanSpace ℝ (Fin 7)`; it does not inherit the
measure-theoretic instances. They are transported here (definitionally those of
`EuclideanSpace ℝ (Fin 7)`), so that chart readings `E7 → Λᵏ` can be integrated (weak exterior
derivatives, `WeakExtDeriv.lean`). If another file of the project needs the same instances it
should import this file rather than declare further ones.
-/

namespace EinsteinSmallDiameter

noncomputable instance : MeasurableSpace E7 :=
  inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ (Fin 7)))

instance : BorelSpace E7 :=
  inferInstanceAs (BorelSpace (EuclideanSpace ℝ (Fin 7)))

noncomputable instance : MeasureTheory.MeasureSpace E7 :=
  inferInstanceAs (MeasureTheory.MeasureSpace (EuclideanSpace ℝ (Fin 7)))

instance : MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure E7) :=
  inferInstanceAs (MeasureTheory.Measure.IsAddHaarMeasure
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 7))))

end EinsteinSmallDiameter
