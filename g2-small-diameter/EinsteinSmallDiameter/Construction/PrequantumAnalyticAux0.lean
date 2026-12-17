import EinsteinSmallDiameter.Construction.HSmooth
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Auxiliary facts for `PrequantumAnalytic`: elements of `Π̂` are affine in the chart `toE6`, and the
derivative of the action on `H°`.
-/

open scoped ContDiff Manifold
open EinsteinSmallDiameter.Nil

namespace EinsteinSmallDiameter.Construction


@[simp] theorem toE6_c0 (y : H) : (toE6 y).ofLp 0 = y.y1 := rfl
@[simp] theorem toE6_c1 (y : H) : (toE6 y).ofLp 1 = y.y2 := rfl
@[simp] theorem toE6_c2 (y : H) : (toE6 y).ofLp 2 = y.y3 := rfl
@[simp] theorem toE6_c3 (y : H) : (toE6 y).ofLp 3 = y.y4 := rfl
@[simp] theorem toE6_c4 (y : H) : (toE6 y).ofLp 4 = y.y5 := rfl
@[simp] theorem toE6_c5 (y : H) : (toE6 y).ofLp 5 = y.y6 := rfl

theorem extChartOpens (y z : HcircOpens) : (extChartAt 𝓘(ℝ, E6) y z) = toE6 z.1 := by
  simp [extChartAt, chartAt]
  rfl

theorem extChartOpens_symm (y : HcircOpens) (w : E6) (hw : w ∈ (extChartAt 𝓘(ℝ, E6) y).target) :
    toE6 ((extChartAt 𝓘(ℝ, E6) y).symm w).1 = w := by
  have := (extChartAt 𝓘(ℝ, E6) y).right_inv hw
  rwa [extChartOpens] at this

theorem mfderiv_opens_affine (f : HcircOpens → HcircOpens) (A : E6 →L[ℝ] E6) (b : E6)
    (h : ∀ z, toE6 (f z).1 = A (toE6 z.1) + b) (y : HcircOpens) (v : E6) :
    mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) f y v = A v := by
  have hcont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    have : (fun z : HcircOpens => (f z).1) = toE6.symm ∘ (fun w => A w + b) ∘ toE6 ∘ Subtype.val := by
      funext z; apply toE6.injective; simp [h]
    rw [this]
    exact continuous_toE6_symm.comp ((A.continuous.add continuous_const).comp
      (continuous_toE6.comp continuous_subtypeVal))
  have hw : ∀ w ∈ (extChartAt 𝓘(ℝ, E6) y).target,
      writtenInExtChartAt 𝓘(ℝ, E6) 𝓘(ℝ, E6) y f w = A w + b := by
    intro w hw
    simp only [writtenInExtChartAt, Function.comp]
    rw [extChartOpens, h, extChartOpens_symm y w hw]
  have hev : writtenInExtChartAt 𝓘(ℝ, E6) 𝓘(ℝ, E6) y f =ᶠ[nhds (extChartAt 𝓘(ℝ, E6) y y)]
      fun w => A w + b := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E6)) y] with w hw' using hw w hw'
  have hmd : MDifferentiableAt 𝓘(ℝ, E6) 𝓘(ℝ, E6) f y := by
    refine (mdifferentiableAt_iff _ _).2 ⟨hcont.continuousAt, ?_⟩
    refine DifferentiableWithinAt.congr_of_eventuallyEq ?_ (hev.filter_mono nhdsWithin_le_nhds) ?_
    · exact ((A.differentiableAt).add_const b).differentiableWithinAt
    · exact hev.self_of_nhds
  rw [mfderiv, if_pos hmd, ModelWithCorners.range_eq_univ, fderivWithin_univ, hev.fderiv_eq]
  have := ((A.hasFDerivAt (x := extChartAt 𝓘(ℝ, E6) y y)).add_const b).fderiv
  rw [this]
  rfl


/-- Permutations of `H` that are affine in the coordinates `toE6`. -/
def IsAffPerm (π : Equiv.Perm H) : Prop := ∃ f : E6 →ᵃ[ℝ] E6, ∀ y, toE6 (π y) = f (toE6 y)

theorem IsAffPerm.mul {a b : Equiv.Perm H} (ha : IsAffPerm a) (hb : IsAffPerm b) : IsAffPerm (a * b) := by
  obtain ⟨f, hf⟩ := ha; obtain ⟨g, hg⟩ := hb
  exact ⟨f.comp g, fun y => by simp [Equiv.Perm.mul_apply, hf, hg]⟩

theorem IsAffPerm.inv {a : Equiv.Perm H} (ha : IsAffPerm a) : IsAffPerm a⁻¹ := by
  obtain ⟨f, hf⟩ := ha
  have hb : Function.Bijective f := by
    have : (f : E6 → E6) = toE6 ∘ a ∘ toE6.symm := by funext z; simp only [Function.comp]; rw [hf]; simp
    rw [this]
    exact toE6.bijective.comp (a.bijective.comp toE6.symm.bijective)
  refine ⟨(AffineEquiv.ofBijective (φ := f) hb).symm, fun y => ?_⟩
  have h2 : f (toE6 (a⁻¹ y)) = toE6 y := by rw [← hf]; simp
  have : (AffineEquiv.ofBijective (φ := f) hb) (toE6 (a⁻¹ y)) = toE6 y := h2
  have h3 := congrArg (AffineEquiv.ofBijective (φ := f) hb).symm this
  rw [AffineEquiv.symm_apply_apply] at h3
  exact h3

theorem isAffPerm_of_linear (π : Equiv.Perm H) (A : E6 →L[ℝ] E6) (b : E6)
    (h : ∀ y, toE6 (π y) = A (toE6 y) + b) : IsAffPerm π :=
  ⟨(A : E6 →ₗ[ℝ] E6).toAffineMap + AffineMap.const ℝ E6 b, fun y => by simp [h]⟩

noncomputable def linMap6 (f : Fin 6 → (Fin 6 → ℝ) →ₗ[ℝ] ℝ) : E6 →L[ℝ] E6 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i => f i (fun j => v j))
      map_add' := fun v w => by
        ext i
        have : (fun j => v.ofLp j + w.ofLp j) = (fun j => v.ofLp j) + (fun j => w.ofLp j) := rfl
        simp [this]
      map_smul' := fun c v => by
        ext i
        have : (fun j => c * v.ofLp j) = c • (fun j => v.ofLp j) := rfl
        simp [this] }

theorem isAffPerm_L (a : H) : IsAffPerm (L a) := by
  refine isAffPerm_of_linear _ (linMap6 ![LinearMap.proj 0 + a.y2 • LinearMap.proj 2 + a.y4 • LinearMap.proj 4,
    LinearMap.proj 1, LinearMap.proj 2, LinearMap.proj 3, LinearMap.proj 4,
    LinearMap.proj 5 + a.y2 • LinearMap.proj 4 + a.y3 • LinearMap.proj 3])
    (WithLp.toLp 2 ![a.y1, a.y2, a.y3, a.y4, a.y5, a.y6]) fun y => ?_
  ext i; fin_cases i <;> simp [L_apply, linMap6, H.mul_y1, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5, H.mul_y6] <;> ring

theorem isAffPerm_sigma : IsAffPerm sigma := by
  refine isAffPerm_of_linear _ (linMap6 ![LinearMap.proj 0, LinearMap.proj 1, LinearMap.proj 2,
    -LinearMap.proj 3, -LinearMap.proj 4, -LinearMap.proj 5]) 0 fun y => ?_
  ext i; fin_cases i <;> simp [sigma_apply, linMap6]

theorem isAffPerm_theta1 : IsAffPerm theta1 := by
  refine isAffPerm_of_linear _ (linMap6 ![-LinearMap.proj 0, -LinearMap.proj 1, LinearMap.proj 2,
    -LinearMap.proj 3, LinearMap.proj 4, -LinearMap.proj 5 - (2:ℝ) • LinearMap.proj 3])
    (WithLp.toLp 2 ![0, 0, 2, 0, 0, 0]) fun y => ?_
  ext i; fin_cases i <;> simp [theta1_apply, linMap6] <;> ring

theorem isAffPerm_theta2 : IsAffPerm theta2 := by
  refine isAffPerm_of_linear _ (linMap6 ![-LinearMap.proj 0 - (2:ℝ) • LinearMap.proj 2, LinearMap.proj 1, -LinearMap.proj 2,
    LinearMap.proj 3, -LinearMap.proj 4, -LinearMap.proj 5 - (2:ℝ) • LinearMap.proj 4])
    (WithLp.toLp 2 ![0, 2, 0, 0, 0, 0]) fun y => ?_
  ext i; fin_cases i <;> simp [theta2_apply, linMap6] <;> ring

theorem isAffPerm_of_mem_Pi {π : Equiv.Perm H} (h : π ∈ Pi) : IsAffPerm π := by
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · obtain ⟨γ, _, rfl⟩ := (mem_GammaP_iff x).1 hx
      exact isAffPerm_L γ
    · rcases hx with rfl | rfl
      · exact isAffPerm_theta1
      · exact isAffPerm_theta2
  | one => exact isAffPerm_of_linear 1 (ContinuousLinearMap.id ℝ E6) 0 fun y => by simp
  | mul x y _ _ hx hy => exact hx.mul hy
  | inv x _ hx => exact hx.inv

theorem isAffPerm_of_mem_Pihat {π : Equiv.Perm H} (h : π ∈ Pihat) : IsAffPerm π := by
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact isAffPerm_of_mem_Pi hx
    · rcases hx with rfl; exact isAffPerm_sigma
  | one => exact isAffPerm_of_linear 1 (ContinuousLinearMap.id ℝ E6) 0 fun y => by simp
  | mul x y _ _ hx hy => exact hx.mul hy
  | inv x _ hx => exact hx.inv

theorem actPihat_mfderiv (g : Pihat) : ∃ (A : E6 →L[ℝ] E6) (b : E6),
    (∀ z : H, toE6 (g.1 z) = A (toE6 z) + b) ∧
    ∀ (y : HcircOpens) (v : E6), mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) (actPihat g) y v = A v := by
  obtain ⟨f, hf⟩ := isAffPerm_of_mem_Pihat g.2
  have hz : ∀ z : H, toE6 (g.1 z) = (LinearMap.toContinuousLinearMap f.linear) (toE6 z) + f 0 := by
    intro z
    rw [hf]
    have := f.map_vadd 0 (toE6 z)
    simpa [add_comm] using this
  exact ⟨_, _, hz, fun y v => mfderiv_opens_affine _ _ _ (fun z => hz z.1) y v⟩

end EinsteinSmallDiameter.Construction
