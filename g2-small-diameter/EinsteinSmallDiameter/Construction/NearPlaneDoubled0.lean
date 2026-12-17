import EinsteinSmallDiameter.Construction.PrequantumAnalytic
import EinsteinSmallDiameter.Construction.Tubes

/-!
# `ProductMonopole` (separate file so that the near-plane files can use it)

The namespace is that of `PrequantumAssembly`. See `PrequantumAssembly.lean` for the discussion.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

/-- The transverse coordinates `Xpl` of the base plane of family `F` as a map to `ℝ³`. -/
noncomputable def XplF (P : Params) (Fm : Fam) (y : H) : Fin 3 → ℝ :=
  ![(Xpl P.L2 P.L3 P.LT ⟨Fm, 0, 0, 0, by simp [Fam.par]⟩ y).1,
    (Xpl P.L2 P.L3 P.LT ⟨Fm, 0, 0, 0, by simp [Fam.par]⟩ y).2.1,
    (Xpl P.L2 P.L3 P.LT ⟨Fm, 0, 0, 0, by simp [Fam.par]⟩ y).2.2]

/-- **The monopole singularity in the product chart**: on the tube `{r_P < r₁}` of the base plane
of each family, `F + 2 g_s X_P^*Ω` is the restriction of a smooth form, `X_P = Xpl` the product-chart transverse
coordinates. Satisfied by the curvature `F` of the construction (`G_ext` smooth). -/
def ProductMonopole (P : Params) (F : Form2) : Prop :=
  ∀ Fm : Fam, ∃ G : E6 → E6 [⋀^Fin 2]→L[ℝ] ℝ, ContDiff ℝ ∞ G ∧
    ∀ y (hy : y ∈ Hcirc), rPlane P.L2 P.L3 P.LT ⟨Fm, 0, 0, 0, by simp [Fam.par]⟩ y < P.r1 →
      ∀ u v : E6, F.val ⟨y, hy⟩ ![u, v] = G (toE6 y) ![u, v] - 2 * P.gs * monoVal (XplF P Fm) y u v

end EinsteinSmallDiameter.Construction.PrequantumCert
