import EinsteinSmallDiameter.Existence.PackageSplit2AuxQ3

/-!
# Helpers of `PackageSplit2.lean`: the derivative of `p ↦ Q_{w(p)}(u(p))`

Through the basis `b` of `Alt 3` (so that no operator of type `Alt 3 →L Alt 3 →L Alt 3 →L Alt 4`
is ever formed): `G_i(x) = DΘ(x) b_i` (`hqG`), `rem_i(w,u) = G_i(w+u) - G_i(w) - DG_i(w)u` (`hqRem`), and

`D_p Q = (DΘ(w+u) - DΘ(w)) ∘ Du + ∑_i (cf_i ∘ Dw) ⊗ rem_i(w,u)`   (`hq_hasFDerivAt`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The `i`-th coordinate functional of the standard basis of `Alt 3`. -/
noncomputable def hqCf (i : Fin (Module.finrank ℝ (Alt 3))) : Alt 3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((Module.finBasis ℝ (Alt 3)).coord i)

/-- `G_i(x) = DΘ(x) b_i`. -/
noncomputable def hqG (i : Fin (Module.finrank ℝ (Alt 3))) (x : Alt 3) : Alt 4 :=
  fderiv ℝ Theta x (Module.finBasis ℝ (Alt 3) i)

/-- The Taylor remainder of `G_i`. -/
noncomputable def hqRem (i : Fin (Module.finrank ℝ (Alt 3))) (w u : Alt 3) : Alt 4 :=
  hqG i (w + u) - hqG i w - fderiv ℝ (hqG i) w u

theorem hq_contDiffOn_G (i : Fin (Module.finrank ℝ (Alt 3))) :
    ContDiffOn ℝ ∞ (hqG i) {w : Alt 3 | IsPositive w} := by
  have hP : IsOpen {w : Alt 3 | IsPositive w} := isOpen_setOf_isPositive
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ Theta) {w : Alt 3 | IsPositive w} :=
    contDiffOn_Theta.fderiv_of_isOpen hP (m := ∞) (by simp)
  exact (ContinuousLinearMap.apply ℝ (Alt 4) (Module.finBasis ℝ (Alt 3) i)).contDiff.comp_contDiffOn hD

theorem hq_sum_basis (A : Alt 3 →L[ℝ] Alt 4) (k : Alt 3) :
    ∑ i, hqCf i k • A (Module.finBasis ℝ (Alt 3) i) = A k := by
  conv_rhs => rw [← (Module.finBasis ℝ (Alt 3)).sum_repr k]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  rfl

theorem hq_hasFDerivAt_G {w : Alt 3} (hw : IsPositive w) (i : Fin (Module.finrank ℝ (Alt 3))) :
    ∀ u, fderiv ℝ (hqG i) w u = fderiv ℝ (fderiv ℝ Theta) w u (Module.finBasis ℝ (Alt 3) i) := by
  have hP : IsOpen {w : Alt 3 | IsPositive w} := isOpen_setOf_isPositive
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ Theta) {w : Alt 3 | IsPositive w} :=
    contDiffOn_Theta.fderiv_of_isOpen hP (m := ∞) (by simp)
  have hDd : HasFDerivAt (fderiv ℝ Theta) (fderiv ℝ (fderiv ℝ Theta) w) w :=
    ((hD.contDiffAt (hP.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
  have h := hDd.clm_apply (hasFDerivAt_const (Module.finBasis ℝ (Alt 3) i) w)
  intro u
  have h' : HasFDerivAt (𝕜 := ℝ) (hqG i) _ w := h
  rw [h'.fderiv]
  simp

theorem hq_hasFDerivAt {w u : E7 → Alt 3} {p : E7} (hw : DifferentiableAt ℝ w p)
    (hu : DifferentiableAt ℝ u p) (hwp : IsPositive (w p)) (hwu : IsPositive (w p + u p)) :
    HasFDerivAt (fun q => thetaRem (w q) (u q))
      ((fderiv ℝ Theta (w p + u p) - fderiv ℝ Theta (w p)).comp (fderiv ℝ u p) +
        ∑ i, ((hqCf i).comp (fderiv ℝ w p)).smulRight (hqRem i (w p) (u p))) p := by
  have hP : IsOpen {w : Alt 3 | IsPositive w} := isOpen_setOf_isPositive
  have hΘ : ContDiffOn ℝ ∞ Theta {w : Alt 3 | IsPositive w} := contDiffOn_Theta
  have hΘat : ∀ x, IsPositive x → ContDiffAt ℝ ∞ Theta x := fun x hx =>
    hΘ.contDiffAt (hP.mem_nhds hx)
  have hΘd : ∀ x, IsPositive x → HasFDerivAt Theta (fderiv ℝ Theta x) x := fun x hx =>
    ((hΘat x hx).differentiableAt (by simp)).hasFDerivAt
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ Theta) {w : Alt 3 | IsPositive w} :=
    hΘ.fderiv_of_isOpen hP (m := ∞) (by simp)
  have hDd : HasFDerivAt (fderiv ℝ Theta) (fderiv ℝ (fderiv ℝ Theta) (w p)) (w p) :=
    ((hD.contDiffAt (hP.mem_nhds hwp)).differentiableAt (by simp)).hasFDerivAt
  have hsymm := (hΘat _ hwp).isSymmSndFDerivAt (by simp)
  have hwd := hw.hasFDerivAt
  have hud := hu.hasFDerivAt
  have h1 := (hΘd _ hwu).comp p (hwd.add hud)
  have h2 := (hΘd _ hwp).comp p hwd
  have h3 := (hDd.comp p hwd).clm_apply hud
  have h := (h1.sub h2).sub h3
  have h' : HasFDerivAt (𝕜 := ℝ) (fun q => thetaRem (w q) (u q)) _ p := h
  refine h'.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.flip_apply, map_add]
  set k := fderiv ℝ w p v with hk
  set b := Module.finBasis ℝ (Alt 3) with hb
  have hrem : ∑ i, hqCf i k • hqRem i (w p) (u p) =
      fderiv ℝ Theta (w p + u p) k - fderiv ℝ Theta (w p) k -
        fderiv ℝ (fderiv ℝ Theta) (w p) (u p) k := by
    have e : ∀ i, hqCf i k • hqRem i (w p) (u p) =
        hqCf i k • fderiv ℝ Theta (w p + u p) (b i) - hqCf i k • fderiv ℝ Theta (w p) (b i) -
          hqCf i k • fderiv ℝ (fderiv ℝ Theta) (w p) (u p) (b i) := by
      intro i
      rw [show hqRem i (w p) (u p) = hqG i (w p + u p) - hqG i (w p) - fderiv ℝ (hqG i) (w p) (u p) from rfl,
        hq_hasFDerivAt_G hwp i (u p)]
      simp only [hqG, smul_sub]
      rfl
    simp only [e, Finset.sum_sub_distrib]
    rw [hq_sum_basis (fderiv ℝ Theta (w p + u p)) k, hq_sum_basis (fderiv ℝ Theta (w p)) k,
      hq_sum_basis (fderiv ℝ (fderiv ℝ Theta) (w p) (u p)) k]
  rw [hrem, hsymm.eq (u p) k]
  simp only [Function.comp_apply]
  abel

end Existence
end EinsteinSmallDiameter
