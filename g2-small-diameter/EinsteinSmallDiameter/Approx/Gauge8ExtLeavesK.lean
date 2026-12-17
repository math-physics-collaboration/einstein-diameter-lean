import EinsteinSmallDiameter.Approx.Gauge8ExtDefs
import EinsteinSmallDiameter.Approx.EndRadialKAux1

/-!
# `exists_gaugeExt`: the radial-homotopy jets used by the assembly

`ExtGammaLeaves.endRadialK_framed_jets` (lemma K2, in `EndRadialKAux*.lean`) is declared
AFTER `exists_gaugeExt` in `ExtGammaLeaves.lean` and that file imports this development, so the assembly cannot cite it.
This lemma is its statement for `j = 5` (`EndRadialKJets 5` unfolds to it verbatim).
-/

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX

/-- **K2 at order 5** (`endRadialK_framed_jets 5`: `|∇^iKω| ≤ C L sup_{j≤i}|∇^jω|`-type bound). -/
theorem endRadialK_jets5 : EndRadialKJets 5 :=
  endRadialK_framed_jets_X5 5

end GaugeExtX
end Approx
end EinsteinSmallDiameter
