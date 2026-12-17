import EinsteinSmallDiameter.Construction.PrequantumDoubleQAux6
import EinsteinSmallDiameter.Construction.PrequantumDoubling

/-!
# The doubling as an existence statement (top file: `exists_doubledBulk` only)

`doubling_core` quantified over every `Π`-datum `D₂`; for an abstract `D₂` the fibre product `P₂ ×_σ P₂` would need
submanifold theory. Only existence is used (`exists_bulkDatum`), so the single lemma here produces the `Π`-datum `D₂`
of curvature `F/2 − δ` together with the doubled bundle `L` and its structure `DblCore D₂ L` (which contains the
connection identity `dbl_theta`).
-/

open scoped ContDiff Manifold Matrix

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

/-- The doubled bulk datum from `exists_doubled_core'` and the formal `doubledBulk_of_core`. -/
theorem exists_doubledBulk (P : Params) {F δ : Form2} (hF : ChargeForm P.gs F) (hδ : FormEquivariant δ)
    (hcl : TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 ((1 / 2 : ℝ) • F - δ) = 0)
    (hinv : FormPiInvariant ((1 / 2 : ℝ) • F - δ))
    (hint : ∀ S : Chain2, S.IsClosed → S.InHcirc →
      ∃ n : ℤ, plInt ((1 / 2 : ℝ) • F - δ) S = 2 * Real.pi * P.gs * n)
    (hdisc : ∀ j, (discChain j).InHcirc)
    (hrel : ∃ (u : Fin 30 → ℤ) (t : Fin 8 → ℝ), ∀ j,
      plInt ((1 / 2 : ℝ) • F - δ) (discChain j) = 2 * Real.pi * P.gs * ((u j : ℝ) + (Er *ᵥ t) j)) :
    Nonempty (DoubledBulk P ((1 / 2 : ℝ) • F - δ) (F - (2 : ℝ) • δ)) := by
  obtain ⟨D₂, L, ⟨C⟩⟩ := exists_doubled_core' P hF hδ hcl hinv hint hdisc hrel
  exact ⟨doubledBulk_of_core P C⟩

end EinsteinSmallDiameter.Construction.PrequantumCert
