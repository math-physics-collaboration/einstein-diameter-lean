import EinsteinSmallDiameter.Existence.CoreSteps
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import EinsteinSmallDiameter.Existence.CoreBochner1Aux3
import EinsteinSmallDiameter.Existence.CoreRicciFlatAux4

/-!
# Helpers for `CoreVector.prodHodgeHarmonic1_eq_zero`

Stages: `inner1_eq_sum` (norm of a `1`-form in an orthonormal basis), `xpart` (flat part of the
product Laplacian of `|β|²`), `cond` (the conclusion from the Bochner inequality `HodgeBochner1`
and `cylinder`), and the statement `hodgeBochner1` (Weitzenböck for `1`-forms).
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open exteriorPower Bundle Filter
namespace EinsteinSmallDiameter.Existence.CoreVectorAux
/-- A real `1`-form on a finite-dimensional inner product space is `⟪v, ·⟫` for a vector `v`
(`alternatingFormEquiv` of the wedge `v`). -/
theorem exists_dual1 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (f : V [⋀^Fin 1]→L[ℝ] ℝ) :
    ∃ v : V, TauCeti.alternatingFormEquiv V 1 (ιMulti ℝ 1 ![v]) = f ∧
      ∀ x, f ![x] = ⟪v, x⟫_ℝ := by
  obtain ⟨φ, hφ⟩ := (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)).surjective f
  refine ⟨(InnerProductSpace.toDual ℝ V).symm φ, ?_, ?_⟩
  · ext x
    rw [TauCeti.alternatingFormEquiv_ιMulti_apply]
    simp [← hφ]
  · intro x
    simp [← hφ]

/-- In an orthonormal basis, the Gram inner product of two real `1`-forms is `∑ᵢ a(bᵢ) c(bᵢ)`. -/
theorem inner1_eq_sum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (a c : V [⋀^Fin 1]→L[ℝ] ℝ) :
    TauCeti.alternatingFormInner V 1 a c = ∑ i, a ![b i] * c ![b i] := by
  obtain ⟨u, hu, hu'⟩ := exists_dual1 a
  obtain ⟨w, hw, hw'⟩ := exists_dual1 c
  have h1 : TauCeti.alternatingFormInner V 1 a c = ⟪u, w⟫_ℝ := by
    rw [← hu, ← hw, TauCeti.alternatingFormInner_alternatingFormEquiv, inner_ιMulti_ιMulti]
    simp
  rw [h1]
  simp only [hu', hw']
  rw [← b.sum_inner_mul_inner u w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (b i) w]

open Construction

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Y : CoreY)

/-- **The Bochner inequality for `1`-forms on the Ricci-flat `Y`** (the one statement the library lacks):
for every smooth `1`-form `γ` on `Y` and every point `y`, `Δ|γ|² ≥ -2⟨Δ^Hγ, γ⟩` (`Δ` the Laplace-Beltrami
operator `div ∘ grad`, `Δ^H = dd* + d*d` the nonnegative Hodge Laplacian). It is the Weitzenböck
formula `Δ^Hγ = ∇*∇γ + Ric(γ♯)·`, i.e. `½Δ|γ|² = |∇γ|² - ⟨Δ^Hγ,γ⟩ + Ric(γ♯,γ♯)`, with `Ric = 0`
(`CoreY.ricciFlat`) and `|∇γ|² ≥ 0` dropped. -/
def HodgeBochner1 : Prop :=
  ∀ (γ : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 1) (y : Y.ah.Y),
    -2 * TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1
        ((TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 1 + 3 = 4 by norm_num) γ).val y)
        (γ.val y) ≤
      TauCeti.Manifold.laplaceBeltrami 𝓘₄
        (fun z => TauCeti.alternatingFormInner (TangentSpace 𝓘₄ z) 1 (γ.val z) (γ.val z)) y

/-- The `ℝ³`-part of the product Laplacian of `|β x|²_y`: if `∑ᵢ∂ᵢ²β = Δ^Hβ` then
`∑ᵢ∂ᵢ²|β|² ≥ 2⟨Δ^Hβ, β⟩` (Cauchy-Schwarz-free: `Δ(f²) ≥ 2fΔf` componentwise). -/
theorem xpart (β : EuclideanSpace ℝ (Fin 3) → TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 1)
    (hx : ∀ y (v : TangentSpace 𝓘₄ y), ContDiff ℝ 2 (fun x => (β x).val y ![v]))
    (heq : ∀ x y (v : TangentSpace 𝓘₄ y),
      ∑ i, iteratedFDeriv ℝ 2 (fun x' => (β x').val y ![v]) x
          ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] =
        (TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 1 + 3 = 4 by norm_num) (β x)).val
          y ![v]) (x : EuclideanSpace ℝ (Fin 3)) (y : Y.ah.Y) :
    2 * TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1
        ((TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 1 + 3 = 4 by norm_num) (β x)).val y)
        ((β x).val y) ≤
      ∑ i, iteratedFDeriv ℝ 2 (fun x' => TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1
          ((β x').val y) ((β x').val y)) x ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
  set b := stdOrthonormalBasis ℝ (TangentSpace 𝓘₄ y) with hb
  have hf : ∀ a, ContDiff ℝ 2 (fun x' => (β x').val y ![b a]) := fun a => hx y (b a)
  have hu : (fun x' => TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1
      ((β x').val y) ((β x').val y)) =
      fun x' => ∑ a, (β x').val y ![b a] * (β x').val y ![b a] :=
    funext fun x' => inner1_eq_sum b _ _
  rw [hu, iteratedFDeriv_fun_sum_apply (fun a _ => ((hf a).mul (hf a)).contDiffAt)]
  simp only [sum_apply]
  rw [Finset.sum_comm, inner1_eq_sum b, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := sum_iteratedFDeriv_sq_ge (hf a) x
  rw [heq x y (b a)] at h
  linarith [h]


/-- **`prodHodgeHarmonic1_eq_zero` from the Bochner inequality**: `u = |β|²` is a bounded, decaying,
nonnegative function with `prodLaplacian u ≥ 0`, so `cylinder` gives `u = 0`. -/
theorem cond (hB : HodgeBochner1 Y) (β : EuclideanSpace ℝ (Fin 3) → TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 1)
    (hx : ∀ y (v : TangentSpace 𝓘₄ y), ContDiff ℝ 2 (fun x => (β x).val y ![v]))
    (hjoint : Continuous fun q : EuclideanSpace ℝ (Fin 3) × Y.ah.Y =>
      TauCeti.alternatingFormInner (TangentSpace 𝓘₄ q.2) 1 ((β q.1).val q.2) ((β q.1).val q.2))
    (heq : ∀ x y (v : TangentSpace 𝓘₄ y),
      ∑ i, iteratedFDeriv ℝ 2 (fun x' => (β x').val y ![v]) x
          ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] =
        (TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 1 + 3 = 4 by norm_num) (β x)).val
          y ![v])
    {C δ : ℝ} (hδ : δ < 0)
    (hdecay : ∀ x y, TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1 ((β x).val y)
      ((β x).val y) ≤ (C * (1 + Y.ah.r y) ^ δ) ^ 2) :
    ∀ x, β x = 0 := by
  set u : EuclideanSpace ℝ (Fin 3) → Y.ah.Y → ℝ := fun x y =>
    TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1 ((β x).val y) ((β x).val y) with hu
  have hr1 : ∀ y, 1 ≤ 1 + Y.ah.r y := fun y => by linarith [Y.ah.r_nonneg y]
  have hpow : ∀ y, (1 + Y.ah.r y) ^ δ ≤ 1 := fun y =>
    Real.rpow_le_one_of_one_le_of_nonpos (hr1 y) hδ.le
  have hpos : ∀ y, 0 < (1 + Y.ah.r y) ^ δ := fun y =>
    Real.rpow_pos_of_pos (by linarith [hr1 y]) _
  have hu0 : ∀ x y, 0 ≤ u x y := fun x y => by
    simp only [hu, TauCeti.alternatingFormInner_apply]
    exact real_inner_self_nonneg
  have hbd : ∀ y, (C * (1 + Y.ah.r y) ^ δ) ^ 2 ≤ C ^ 2 := fun y => by
    rw [mul_pow]
    have : ((1 + Y.ah.r y) ^ δ) ^ 2 ≤ 1 := pow_le_one₀ (hpos y).le (hpow y)
    nlinarith [sq_nonneg C]
  have hux : ∀ y, ContDiff ℝ 2 (fun x => u x y) := by
    intro y
    set b := stdOrthonormalBasis ℝ (TangentSpace 𝓘₄ y)
    have : (fun x => u x y) = fun x => ∑ a, (β x).val y ![b a] * (β x).val y ![b a] :=
      funext fun x => inner1_eq_sum b _ _
    rw [this]
    exact ContDiff.sum fun a _ => (hx y (b a)).mul (hx y (b a))
  have huy : ∀ x, ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) 2 (u x) := by
    intro x
    have h2 : IsManifold 𝓘₄ (2 + 1) Y.ah.Y := inferInstance
    have h3 : IsContMDiffRiemannianBundle 𝓘₄ 2 E4 (fun y : Y.ah.Y => TangentSpace 𝓘₄ y) := inferInstance
    have hs : TauCeti.IsSmoothForm 𝓘₄ (2 : WithTop ℕ∞) (β x).val :=
      (β x).isSmoothForm.of_le (by simp)
    exact TauCeti.IsSmoothForm.contMDiff_alternatingFormInner (n := 2) hs hs
  have hsub : ∀ x y, 0 ≤ prodLaplacian Y u x y := by
    intro x y
    have h1 := xpart Y β hx heq x y
    have h2 := hB (β x) y
    unfold prodLaplacian
    have : (u x) = fun z => TauCeti.alternatingFormInner (TangentSpace 𝓘₄ z) 1
        ((β x).val z) ((β x).val z) := rfl
    rw [this]
    linarith
  have hv0 := cylinder Y u hu0 ⟨C ^ 2, fun x y => (hdecay x y).trans (hbd y)⟩ hjoint hux huy hsub
    (fun t => (C * (1 + t) ^ δ) ^ 2) ?_ (fun x y => hdecay x y)
  · intro x
    apply Subtype.ext
    funext y
    have h0 := hv0 x y
    simp only [hu, TauCeti.alternatingFormInner_apply, real_inner_self_eq_norm_sq] at h0
    have h00 : (TauCeti.alternatingFormEquiv (TangentSpace 𝓘₄ y) 1).symm ((β x).val y) = 0 := by
      simpa using h0
    have := (TauCeti.alternatingFormEquiv (TangentSpace 𝓘₄ y) 1).symm.map_eq_zero_iff.mp h00
    simpa using this
  · have h1 : Tendsto (fun t : ℝ => (1 + t) ^ δ) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < -δ)).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
        |>.congr (fun t => by simp)
    have := ((h1.const_mul C).pow 2)
    simpa using this

set_option maxRecDepth 20000 in
/-- **Bochner for 1-forms** (via `Bochner1Aux.hodgeBochner_gen`, `CoreBochner1Aux1-3`). Weitzenböck/Bochner for `1`-forms on the
Ricci-flat `Y`. Tau Ceti has Bochner only for functions (`laplaceBeltrami_norm_sq_mgradient`) and for
sections of bundles with the rough Laplacian (`RoughLaplacian/Bochner.lean`, `Kato.lean`), but no
identification `Δ^H = ∇*∇ + Ric` on forms, nor `d = alt ∘ ∇`, `d* = -tr ∇` for the Levi-Civita
connection on `T*Y`. -/
theorem hodgeBochner1 : HodgeBochner1 Y := by
  intro γ y
  have h := Bochner1Aux.hodgeBochner_gen Y.ah.orientation (CoreRicciFlatAux4.ricciFlat' Y) γ y
  exact h

end EinsteinSmallDiameter.Existence.CoreVectorAux
