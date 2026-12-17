import EinsteinSmallDiameter.G2.StandardCoeffIdentities

/-!
# Finite check: `⋆φ₀ = ψ₀` on increasing index tuples

`∑_{ijk} φ_{ijk} ε_{ijk abcd} = -6 ψ_{abcd}` for `a<b<c<d`; this is the index form of
`⋆φ₀ = ψ₀` for the orientation `vol = -e⁰¹²³⁴⁵⁶` (`vol(e_g) = -sgnProd g`).
-/

namespace EinsteinSmallDiameter
namespace G2

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- `∑_{i,j,k} φ_{ijk} ε_{ijk abcd} = -6 ψ_{abcd}` for `a < b < c < d` (kernel evaluation of
`35 · 343` terms). -/
theorem phi_eps_psi : ∀ a b c d : Fin 7, a < b → b < c → c < d →
    sum7 (fun i => sum7 fun j => sum7 fun k => phiC i j k * eps7 i j k a b c d) =
      -6 * psiC a b c d := by decide +kernel

end G2
end EinsteinSmallDiameter
