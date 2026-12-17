import EinsteinSmallDiameter.Existence.CoreAsdAux1
import EinsteinSmallDiameter.Existence.CoreRicciFlatAux3
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.NumberOperator

/-!
# Frame calculus on a 4-manifold for `CoreAsd`

Generic over a manifold `M` charted on `E4` (the instances of `Form4`). A *geodesic frame* at `x`
(`exists_frame`) is an orthonormal frame near `x`, parallel at `x`; derivatives of functions built
from forms and frame vectors are computed by `deriv1` (first derivative of a form) and `deriv2`
(second derivative); `asd_frame_gen` is `CoreAsd.asd_frame`.
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle Filter CovariantDerivative
set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence
namespace AsdAux
open Construction Form4

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold 𝓘(ℝ, E4) ∞ M]
  [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E4) ∞ E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]

/-- Geodesic frame at `x` extending `b`. -/
theorem exists_frame {x : M} (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x)) :
    ∃ e : Fin 4 → Π q : M, TangentSpace 𝓘₄ q,
      (∀ i, ContMDiff 𝓘₄ (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
        (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘₄) y (e i y))) ∧
      (∀ᶠ q in 𝓝 x, ∃ b' : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ q), ∀ i, b' i = e i q) ∧
      (∀ i, leviCivitaConnection 𝓘₄ M (e i) x = 0) ∧ ∀ i, e i x = b i :=
  TauCeti.Manifold.exists_contMDiff_geodesicFrame (I := 𝓘₄) (M := M) b

/-- First derivative of a form on frame vectors. -/
theorem deriv1 {k : ℕ} (ν : TauCeti.SmoothForm 𝓘₄ M ℝ k) {x : M}
    {e : Fin 4 → Π q : M, TangentSpace 𝓘₄ q}
    (he : ∀ i, ContMDiff 𝓘₄ (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
        (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘₄) y (e i y)))
    (he0 : ∀ i, leviCivitaConnection 𝓘₄ M (e i) x = 0) (w : Fin k → Fin 4)
    (u : TangentSpace 𝓘₄ x) :
    mvfderiv 𝓘₄ (fun y => ν.val y (fun i => e (w i) y)) x u =
      covForm ν.val x u (fun i => e (w i) x) :=
  (covForm_apply_of_parallelAt ν (x := x) (Y := fun i => e (w i))
    (fun i => ((he (w i)).mdifferentiableAt (by simp))) (fun i => he0 (w i)) u).symm

/-- Second derivative of a form on frame vectors. -/
theorem deriv2 {k : ℕ} (ν : TauCeti.SmoothForm 𝓘₄ M ℝ k) {x : M}
    {e : Fin 4 → Π q : M, TangentSpace 𝓘₄ q}
    (he : ∀ i, ContMDiff 𝓘₄ (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
        (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘₄) y (e i y)))
    (he0 : ∀ i, leviCivitaConnection 𝓘₄ M (e i) x = 0) (a : Fin 4) (w : Fin k → Fin 4)
    (u : TangentSpace 𝓘₄ x) :
    mvfderiv 𝓘₄ (fun y => covForm ν.val y (e a y) (fun i => e (w i) y)) x u =
      (formCov M k).secondCovariantDerivative (leviCivitaConnection 𝓘₄ M) (toMult ν.val)
        x u (e a x) (fun i => e (w i) x) := by
  have hA := contMDiff_toMult ν
  have hB := (formCov M k).contMDiff_apply (n := ∞) (σ := toMult ν.val) (he a) (by simpa using hA)
  have h1 := formCov_apply_of_parallel x hB (s := fun i => e (w i)) (fun i => he (w i))
    (fun i => he0 (w i)) u
  rw [secondCov_apply_of_parallelAt ν x (he a) (he0 a) u]
  exact h1.symm


/-- Anti-self-duality in a positively oriented orthonormal basis at a point. -/
theorem hodge_pt (o : TauCeti.Manifold.Orientation 𝓘₄ M (Fin 4)) (ν : TauCeti.SmoothForm 𝓘₄ M ℝ 2)
    (hasd : TauCeti.SmoothForm.hodgeStar o (show 2 + 2 = 4 by norm_num) ν = -ν) (y : M)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y))
    (hb : b.toBasis.orientation = o.orientationAt y) :
    ν.val y ![b 0, b 1] = -ν.val y ![b 2, b 3] ∧ ν.val y ![b 0, b 2] = ν.val y ![b 1, b 3] ∧
      ν.val y ![b 0, b 3] = -ν.val y ![b 1, b 2] := by
  letI := o.fact_finrank_tangentSpace y
  have h : (o.orientationAt y).formHodgeStar
      ((show 2 + 2 = 4 by norm_num).trans (o.fact_finrank_tangentSpace y).out.symm) (ν.val y) =
      -ν.val y := by
    have := congrArg (fun φ : TauCeti.SmoothForm 𝓘₄ M ℝ 2 => φ.val y) hasd
    simpa using this
  exact asd_pt (o.orientationAt y) _ b hb _ h

/-- Near `x`, a geodesic frame through a positively oriented basis is positively oriented. -/
theorem frame_eventually_oriented (o : TauCeti.Manifold.Orientation 𝓘₄ M (Fin 4)) {x : M}
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x))
    (hb : b.toBasis.orientation = o.orientationAt x)
    {e : Fin 4 → Π q : M, TangentSpace 𝓘₄ q}
    (he : ∀ i, ContMDiff 𝓘₄ (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
        (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘₄) y (e i y)))
    (hev : ∀ᶠ q in 𝓝 x, ∃ b' : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ q), ∀ i, b' i = e i q)
    (hex : ∀ i, e i x = b i) :
    ∀ᶠ q in 𝓝 x, ∃ b' : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ q),
      (∀ i, b' i = e i q) ∧ b'.toBasis.orientation = o.orientationAt q := by
  let vol : TauCeti.SmoothForm 𝓘₄ M ℝ 4 :=
    ⟨TauCeti.riemannianVolumeForm o, TauCeti.isSmoothForm_riemannianVolumeForm o⟩
  have hd : MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ) (fun y => vol.val y (fun i => e i y)) x :=
    vol.mdifferentiableAt_apply_vectorField (fun i => (he i).mdifferentiableAt (by simp))
  have hc := hd.continuousAt
  have h1 : vol.val x (fun i => e i x) = 1 := by
    have : (fun i => e i x) = ⇑b := funext hex
    rw [this]
    exact TauCeti.riemannianVolumeForm_apply_orthonormal o x b hb
  have hpos : ∀ᶠ y in 𝓝 x, 0 < vol.val y (fun i => e i y) := by
    apply hc.eventually (lt_mem_nhds (show (0 : ℝ) < vol.val x (fun i => e i x) by rw [h1]; norm_num))
  filter_upwards [hev, hpos] with y hy hy2
  obtain ⟨b', hb'⟩ := hy
  refine ⟨b', hb', ?_⟩
  by_contra hne
  have h := TauCeti.riemannianVolumeForm_apply_orthonormal_of_opposite o y b' hne
  have : (fun i => e i y) = ⇑b' := funext fun i => (hb' i).symm
  rw [this] at hy2
  have h' : vol.val y b' = -1 := h
  rw [h'] at hy2
  norm_num at hy2

/-- **`asd_frame`**, generic form. -/
theorem asd_frame_gen (o : TauCeti.Manifold.Orientation 𝓘₄ M (Fin 4)) (ν : TauCeti.SmoothForm 𝓘₄ M ℝ 2)
    (hasd : TauCeti.SmoothForm.hodgeStar o (show 2 + 2 = 4 by norm_num) ν = -ν)
    (x : M) (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x))
    (hb : b.toBasis.orientation = o.orientationAt x) :
    (ν.val x ![b 0, b 1] = -ν.val x ![b 2, b 3] ∧ ν.val x ![b 0, b 2] = ν.val x ![b 1, b 3] ∧
      ν.val x ![b 0, b 3] = -ν.val x ![b 1, b 2]) ∧
    ∀ v, (covForm ν.val x v ![b 0, b 1] = -covForm ν.val x v ![b 2, b 3] ∧
      covForm ν.val x v ![b 0, b 2] = covForm ν.val x v ![b 1, b 3] ∧
      covForm ν.val x v ![b 0, b 3] = -covForm ν.val x v ![b 1, b 2]) := by
  refine ⟨hodge_pt o ν hasd x b hb, fun v => ?_⟩
  obtain ⟨e, he, hev, he0, hex⟩ := exists_frame b
  have hor := frame_eventually_oriented o b hb he hev hex
  have hd := fun w : Fin 2 → Fin 4 => deriv1 ν he he0 w v
  have hfun : ∀ p q : Fin 4, (fun y => ν.val y (fun i => e (![p, q] i) y)) =
      fun y => ν.val y ![e p y, e q y] := by
    intro p q; funext y; congr 1; funext i; fin_cases i <;> rfl
  have hcov : ∀ p q : Fin 4, covForm ν.val x v (fun i => e (![p, q] i) x) =
      covForm ν.val x v ![b p, b q] := by
    intro p q; congr 1; funext i; fin_cases i <;> simp [hex]
  have hmd : ∀ p q : Fin 4, MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ) (fun y => ν.val y ![e p y, e q y]) x := by
    intro p q
    rw [← hfun p q]
    exact ν.mdifferentiableAt_apply_vectorField (V := fun i => e (![p, q] i))
      (fun i => (he _).mdifferentiableAt (by simp))
  have key : ∀ (p q r s : Fin 4) (σ : ℝ),
      (∀ᶠ y in 𝓝 x, ν.val y ![e p y, e q y] = σ * ν.val y ![e r y, e s y]) →
      covForm ν.val x v ![b p, b q] = σ * covForm ν.val x v ![b r, b s] := by
    intro p q r s σ hev'
    have h1 := Filter.EventuallyEq.mvfderiv_eq (I := 𝓘₄)
      (show (fun y => ν.val y ![e p y, e q y]) =ᶠ[𝓝 x] fun y => σ * ν.val y ![e r y, e s y]
        from hev')
    have h3 : mvfderiv 𝓘₄ (fun y => σ * ν.val y ![e r y, e s y]) x =
        σ • mvfderiv 𝓘₄ (fun y => ν.val y ![e r y, e s y]) x :=
      TauCeti.mvfderiv_const_smul_field (I := 𝓘₄) (fun y => ν.val y ![e r y, e s y]) x σ
    rw [h3] at h1
    have h2 := congrArg (fun L => L v) h1
    simp only [smul_apply, smul_eq_mul] at h2
    rw [← hcov p q, ← hcov r s, ← hd ![p, q], ← hd ![r, s], hfun, hfun]
    exact h2
  have hpt : ∀ᶠ y in 𝓝 x, (ν.val y ![e 0 y, e 1 y] = -1 * ν.val y ![e 2 y, e 3 y]) ∧
      (ν.val y ![e 0 y, e 2 y] = 1 * ν.val y ![e 1 y, e 3 y]) ∧
      (ν.val y ![e 0 y, e 3 y] = -1 * ν.val y ![e 1 y, e 2 y]) := by
    filter_upwards [hor] with y hy
    obtain ⟨b', hb1, hb2⟩ := hy
    have := hodge_pt o ν hasd y b' hb2
    have e1 : ∀ p q : Fin 4, (![e p y, e q y] : Fin 2 → TangentSpace 𝓘₄ y) = ![b' p, b' q] := by
      intro p q; funext i; fin_cases i <;> simp [hb1]
    simp only [e1]
    obtain ⟨t1, t2, t3⟩ := this
    refine ⟨by rw [t1]; ring, by rw [t2]; ring, by rw [t3]; ring⟩
  refine ⟨?_, ?_, ?_⟩
  · have := key 0 1 2 3 (-1) (hpt.mono fun y hy => hy.1)
    rw [this]; ring
  · have := key 0 2 1 3 1 (hpt.mono fun y hy => hy.2.1)
    rw [this]; ring
  · have := key 0 3 1 2 (-1) (hpt.mono fun y hy => hy.2.2)
    rw [this]; ring

end AsdAux
end Existence
end EinsteinSmallDiameter
