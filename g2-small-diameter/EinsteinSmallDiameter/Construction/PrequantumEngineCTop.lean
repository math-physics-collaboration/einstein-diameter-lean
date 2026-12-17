import EinsteinSmallDiameter.Construction.PrequantumLift

/-!
# The engine from the existence lemma
`equivariant_prequantisation_ex`, proved from
`exists_datum_with_lifts'` of `PrequantumLift.lean` and `generator_lifts_of_normalised`.
-/

open scoped ContDiff Manifold Matrix

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

/-- **The engine** (`equivariant_prequantisation` with the extra, true, hypothesis that the relator discs lie in `H°`),
from `exists_datum_with_lifts'`, `generator_lifts_of_normalised` and the formal `datum_of_generator_lifts`. -/
theorem equivariant_prequantisation_ex {gs : ℝ} (hgs : 0 < gs) (F' : Form2)
    (hclosed : TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 F' = 0) (hinv : FormPiInvariant F')
    (hint : ∀ S : Chain2, S.IsClosed → S.InHcirc → ∃ n : ℤ, plInt F' S = 2 * Real.pi * gs * n)
    (hdisc : ∀ j, (discChain j).InHcirc)
    (hrel : ∃ (u : Fin 30 → ℤ) (t : Fin 8 → ℝ), ∀ j,
      plInt F' (discChain j) = 2 * Real.pi * gs * ((u j : ℝ) + (Er *ᵥ t) j)) :
    Nonempty (EqPrequantumDatum 𝓘(ℝ, E6) HcircOpens F' Pi actPi 1 gs 𝓘(ℝ, E7)) := by
  obtain ⟨D, f, hf, hproj, s, hs, hr⟩ := exists_datum_with_lifts' hgs F' hclosed hinv hint hdisc
  obtain ⟨f', hf', hproj', hr'⟩ := generator_lifts_of_normalised hgs D f hf hproj s hs hr hrel
  exact datum_of_generator_lifts D f' hf' hproj' hr'

end EinsteinSmallDiameter.Construction.PrequantumCert
