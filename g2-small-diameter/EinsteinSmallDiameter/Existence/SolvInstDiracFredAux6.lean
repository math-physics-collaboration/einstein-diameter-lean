import EinsteinSmallDiameter.Existence.SolvInstDiracFredAux5

/-!
# `index_nonneg_dirac1`, auxiliary file 6: the lemma modulo the symmetry statement

`DiracIdx.SymStmt` is the ONE ingredient of `index_nonneg_dirac1`: for every `D`, `O`
there are `cc ≠ 0` (namely `-4`) and a bounded order-zero operator `κ` on
`L²_φ(Λ¹) ×₂ L²_φ(Λ⁰)` such that `S = Qc 0 - κ ∘ ι` is symmetric with respect to `ι`.
(Mathematically: with `n(V,u) = ι_Vψ + uφ`, `S(V,u) = (𝔻(V,u), φ∧dn(V,u)/vol)` has
`⟪ι y, S x⟫ = ∫ n(y)∧dn(x) = ∫ n(x)∧dn(y)` (Stokes), and
`φ∧dn(V,u)/vol = -4 d*V♭ + (dφ∧ι_Vψ + uφ∧dφ)/vol` from `φ∧ι_Vψ = -4⋆V♭`; so
`κ(V♭, u) = (0, -(dφ∧ι_Vψ + uφ∧dφ)/vol)`.)
`index_nonneg_dirac1_of_sym`: the lemma statement follows from `SymStmt`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace DiracIdx

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

/-- The symmetry statement (see the module docstring). -/
def SymStmt : Prop :=
  ∀ (D : G2Datum) (O : SolvOps D), ∃ (cc : ℝ) (hcc : cc ≠ 0)
    (κ : WithLp 2 (L2F D 1 × L2F D 0) →L[ℝ] WithLp 2 (L2F D 1 × L2F D 0)),
    ∀ x y, ⟪iotaX D y, Qc O cc hcc 0 x - κ (iotaX D x)⟫ =
      ⟪iotaX D x, Qc O cc hcc 0 y - κ (iotaX D y)⟫

/-- **`index_nonneg_dirac1` modulo `SymStmt`.** -/
theorem index_nonneg_dirac1_of_sym (hS : SymStmt) :
    ∃ c > 0, ∀ (D : G2Datum) (O : SolvOps D), SmallT D c → 0 ≤ (O.dirac 1).index := by
  obtain ⟨c1, hc1, h1⟩ := DiracFred.isFredholm_dirac_aux
  obtain ⟨c2, hc2, h2⟩ := exists_c_diracGard
  obtain ⟨c3, hc3, h3⟩ := exists_c_diracAdjReg
  refine ⟨min (min c1 c2) c3, lt_min (lt_min hc1 hc2) hc3, fun D O hSm => ?_⟩
  have e1 : SmallT D c1 := hSm.mono ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : SmallT D c2 := hSm.mono ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : SmallT D c3 := hSm.mono (min_le_right _ _)
  obtain ⟨cc, hcc, κ, hsym⟩ := hS D O
  exact index_reduced O cc hcc (fun s hs => h1 D O e1 s hs) (h2 D O e2 0 ⟨le_rfl, zero_le_one⟩)
    (h3 D e3 0 ⟨le_rfl, zero_le_one⟩) κ hsym

end DiracIdx
end Existence
end EinsteinSmallDiameter
