import EinsteinSmallDiameter.Approx.EndModel
import EinsteinSmallDiameter.Existence.CoreStep1Aux
import EinsteinSmallDiameter.Existence.BlowupCoreSplit1
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxVol
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxModel


/-!
# Piece (B) of the three `*_pointRef` lemmas: the reference chart family on `ℝ³ × Y`

Reference charts `refChart' P AH q s : ℝ⁷ → ℝ³ × Y` centred at any `q = (n₀, y₀)` (so also at points of
`CoreCover`) at scale `s`, for `0 < s ≤ g_s max(1, r_Y(y₀))` (`refChart'_props`: centred, smooth on the unit ball,
`D(refChart') 0` invertible). They map into the *bigger* manifold `ℝ³ × Y` (a chart of size `≍ s` around a point near
the cut-off `g_s r_Y = r₁` lemmas `CoreCover`), so the forms read in them are the forms extended to `ℝ³ × Y`.

* every chart has the shape `v ↦ (nMul n₀ (s Λ⁻¹ tProj v), f (wProj v))` (`rawChart`, `chartT`, `lamScale`,
  `nMul_eq_add`), with `Λ = diag(L_T, L₂, L₃)`: left translation by `n₀` in `N` and the dilation
  `u = sΛ⁻¹t` (so `λⁱ` read as `s·(constant + O(s))`), and
* **end** (`r_Y(y₀) > 2R₁`; `endChart`): `f(w) = endMap(z₀ + δ w4C w)`, `endMap z₀ = y₀`, `|z₀|² = r_Y(y₀)`
  (`endPt`, `sqNorm_endPt`), `δ = s/(4 g_s |z₀|) ≤ |z₀|/4` (`endδ`); the chart stays in `{|z|² ≥ (9/16)|z₀|²}`,
  where `endMap` is a local diffeomorphism; `w4C : ℝ⁴ → ℂ²` is an isometry for `sqNorm`;
* **compact part** (`r_Y(y₀) ≤ 2R₁`; `cptChart`): `f(w) = χ_i(a + κ w)`, `κ = ρ0 s/(2 g_s max(1,2R₁))`, `χ_i` a chart
  `(extChartAt i).symm` of the finite atlas `CptData` of `{r_Y ≤ 2R₁}` (compactness of `{r ≤ R}`),
  `a ∈ ball (atlasC i) (atlasρ i)`, `χ_i a = y₀`; the chart stays in the domain `ball (atlasC i) (2 atlasρ i)`.

Smoothness into `ℝ³ × Y` for the `ℝ⁷`-charts goes through `core_contMDiffAt_iff'`, the differential is
`mfderiv (rawChart a T f) p w = e37 (T w, D f (wProj p) (wProj w))` (`rawChart_mfderiv`).
-/

open scoped ContDiff Manifold
open Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel
open Models

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)


/-- The `ℝ⁷ → ℝ³ × Y` map `v ↦ (a + T v, f (wProj v))`. -/
noncomputable def rawChart (AH : AtiyahHitchinData) (a : E3) (T : E7 →L[ℝ] E3) (f : E4 → AH.Y) :
    E7 → E3 × AH.Y := fun v ↦ (a + T v, f (wProj v))

theorem core_contMDiffAt_iff' (AH : AtiyahHitchinData) {X : Type*} [TopologicalSpace X]
    {H'' : Type*} [TopologicalSpace H''] {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {I'' : ModelWithCorners ℝ E'' H''} [ChartedSpace H'' X] (f : X → E3 × AH.Y) (x : X) :
    ContMDiffAt I'' 𝓘₇ ∞ f x ↔ ContMDiffAt I'' ((𝓘(ℝ, E3)).prod 𝓘₄) ∞ f x := by
  let Φ : ModelProd E3 E4 ≃ₘ^∞⟮𝓘(ℝ, E3).prod 𝓘(ℝ, E4), 𝓘(ℝ, E7)⟯ E7 :=
    { toEquiv := e37.toEquiv
      contMDiff_toFun := by
        have h : ContMDiff 𝓘(ℝ, E3 × E4) 𝓘(ℝ, E7) ∞ e37 := e37.contDiff.contMDiff
        rw [← modelWithCornersSelf_prod]
        exact h
      contMDiff_invFun := by
        have h : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E3 × E4) ∞ e37.symm := e37.symm.contDiff.contMDiff
        rw [← modelWithCornersSelf_prod]
        exact h }
  have h := Φ.contMDiffAt_chartedSpaceComp_iff (I'' := I'') (X := X) (M := E3 × AH.Y) (f := f) (x := x)
  rw [coreChartedSpace_eq]
  exact h

theorem rawChart_contMDiffAt (AH : AtiyahHitchinData) (a : E3) (T : E7 →L[ℝ] E3) (f : E4 → AH.Y)
    (p : E7) (hf : ContMDiffAt 𝓘₄ 𝓘₄ ∞ f (wProj p)) :
    ContMDiffAt 𝓘₇ 𝓘₇ ∞ (rawChart AH a T f) p := by
  rw [core_contMDiffAt_iff']
  have h1 : ContMDiffAt 𝓘₇ 𝓘(ℝ, E3) ∞ (fun v : E7 ↦ a + T v) p :=
    (contDiffAt_const.add T.contDiff.contDiffAt).contMDiffAt
  have h2 : ContMDiffAt 𝓘₇ 𝓘₄ ∞ (fun v : E7 ↦ f (wProj v)) p :=
    hf.comp p wProj.contDiff.contMDiff.contMDiffAt
  exact h1.prodMk h2

theorem rawChart_mfderiv (AH : AtiyahHitchinData) (a : E3) (T : E7 →L[ℝ] E3) (f : E4 → AH.Y)
    (p w : E7) (hf : ContMDiffAt 𝓘₄ 𝓘₄ ∞ f (wProj p)) :
    mfderiv 𝓘₇ 𝓘₇ (rawChart AH a T f) p w =
      e37 (T w, (show E4 →L[ℝ] E4 from mfderiv 𝓘₄ 𝓘₄ f (wProj p)) (wProj w)) := by
  set M : E4 →L[ℝ] E4 := mfderiv 𝓘₄ 𝓘₄ f (wProj p) with hM
  set Φ : E7 → E3 × AH.Y := rawChart AH a T f with hΦ
  have hsm : MDifferentiableAt 𝓘₄ 𝓘₄ f (wProj p) := hf.mdifferentiableAt (by simp)
  have hcont : ContinuousAt Φ p := (rawChart_contMDiffAt AH a T f p hf).continuousAt
  have hMd : HasFDerivAt (fun v : E4 => chartAt E4 (f (wProj p)) (f v)) M (wProj p) := by
    have h := hsm.hasMFDerivAt
    obtain ⟨-, h2⟩ := h
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, extChartAt, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, id_eq] at h2
    exact h2
  have hq := extChartAt_comp (I := 𝓘₇) (H' := ModelProd E3 E4) (M' := E3 × AH.Y) (H := E7) (Φ p)
  have hw : ∀ z : E7, writtenInExtChartAt 𝓘₇ 𝓘₇ p Φ z =
      e37 (a + T z, chartAt E4 (f (wProj p)) (f (wProj z))) := by
    intro z
    simp only [writtenInExtChartAt, Function.comp]
    rw [hq]
    simp [hΦ, rawChart, chartedSpace_E34, Topology.IsOpenEmbedding.singletonChartedSpace,
      extChartAt_model_space_eq_id]
  let L : E7 →L[ℝ] E7 := (e37 : E3 × E4 →L[ℝ] E7).comp (T.prod (M.comp wProj))
  have hL : HasFDerivAt (fun z : E7 => e37 (a + T z, chartAt E4 (f (wProj p)) (f (wProj z)))) L p := by
    have h1 : HasFDerivAt (fun z : E7 => (a + T z, chartAt E4 (f (wProj p)) (f (wProj z))))
        (T.prod (M.comp wProj)) p :=
      (T.hasFDerivAt.const_add a).prodMk (hMd.comp p wProj.hasFDerivAt)
    exact (e37 : E3 × E4 →L[ℝ] E7).hasFDerivAt.comp p h1
  have hmf : HasMFDerivAt 𝓘₇ 𝓘₇ Φ p L := by
    refine ⟨hcont, ?_⟩
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
    have : writtenInExtChartAt 𝓘₇ 𝓘₇ p Φ =
        fun z : E7 => e37 (a + T z, chartAt E4 (f (wProj p)) (f (wProj z))) := funext hw
    rw [this]
    exact hL
  rw [hmf.mfderiv]
  rfl

/-- `rawChart` has invertible differential at `p` if `T` and `wProj` are jointly injective and the
differential of `f` is invertible. -/
theorem rawChart_isInvertible (AH : AtiyahHitchinData) (a : E3) (T : E7 →L[ℝ] E3) (f : E4 → AH.Y)
    (p : E7) (hf : ContMDiffAt 𝓘₄ 𝓘₄ ∞ f (wProj p))
    (hT : ∀ w, T w = 0 → tProj w = 0) (hD : (mfderiv 𝓘₄ 𝓘₄ f (wProj p)).IsInvertible) :
    (mfderiv 𝓘₇ 𝓘₇ (rawChart AH a T f) p).IsInvertible := by
  obtain ⟨eM, heM⟩ := hD
  have hinj : Function.Injective (mfderiv 𝓘₇ 𝓘₇ (rawChart AH a T f) p : E7 →L[ℝ] E7) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    rw [rawChart_mfderiv AH a T f p w hf] at hw
    have h0 := e37.injective (hw.trans (map_zero e37).symm)
    have h1 : T w = 0 := congrArg Prod.fst h0
    have h2 : (show E4 →L[ℝ] E4 from mfderiv 𝓘₄ 𝓘₄ f (wProj p)) (wProj w) = 0 :=
      congrArg Prod.snd h0
    rw [← heM] at h2
    have h3 : wProj w = 0 := eM.injective (h2.trans (map_zero eM).symm)
    exact bcs1a_proj_inj w (hT w h1) h3
  refine ⟨(LinearMap.linearEquivOfInjective (mfderiv 𝓘₇ 𝓘₇ (rawChart AH a T f) p :
      E7 →L[ℝ] E7).toLinearMap hinj rfl).toContinuousLinearEquiv, ?_⟩
  ext w
  exact LinearMap.linearEquivOfInjective_apply hinj rfl w

/-- Helper: an injective endomorphism of a finite-dimensional space is invertible. -/
theorem prc_isInvertible_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →L[ℝ] E) (h : Function.Injective L) : L.IsInvertible := by
  refine ⟨(LinearMap.linearEquivOfInjective (L : E →L[ℝ] E).toLinearMap h rfl).toContinuousLinearEquiv, ?_⟩
  ext w
  exact LinearMap.linearEquivOfInjective_apply h rfl w

/-- The linear map `u ↦ (s u¹/L_T, s u²/L₂, s u³/L₃)`, i.e. `s Λ⁻¹` with `Λ = diag(L_T, L₂, L₃)`. -/
noncomputable def lamScale (P : Params) (s : ℝ) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 ![s / P.LT * u 0, s / P.L2 * u 1, s / P.L3 * u 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

/-- The linear part `u ↦ (u¹ + a²u³, u², u³)` of the left translation `nMul a`. -/
noncomputable def nMulL (a : E3) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 ![u 0 + a 1 * u 2, u 1, u 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }

theorem nMul_eq_add (a u : E3) : EndDefs.nMul a u = a + nMulL a u := by
  ext i; fin_cases i <;> simp [EndDefs.nMul, nMulL] <;> ring

theorem lamScale_inj (P : Params) {s : ℝ} (hs : s ≠ 0) (u : E3) (h : lamScale P s u = 0) : u = 0 := by
  have h0 := congrArg (fun v : E3 ↦ v 0) h
  have h1 := congrArg (fun v : E3 ↦ v 1) h
  have h2 := congrArg (fun v : E3 ↦ v 2) h
  simp [lamScale] at h0 h1 h2
  have hT := P.LT_pos.ne'
  have h2' := P.L2_pos.ne'
  have h3' := P.L3_pos.ne'
  ext i; fin_cases i
  · simpa [hs, hT] using h0
  · simpa [hs, h2'] using h1
  · simpa [hs, h3'] using h2

theorem nMulL_inj (a u : E3) (h : nMulL a u = 0) : u = 0 := by
  have h0 := congrArg (fun v : E3 ↦ v 0) h
  have h1 := congrArg (fun v : E3 ↦ v 1) h
  have h2 := congrArg (fun v : E3 ↦ v 2) h
  simp [nMulL] at h0 h1 h2
  ext i; fin_cases i
  · simpa [h2] using h0
  · simpa using h1
  · simpa using h2

/-- The `ℝ³`-part of the reference charts: `v ↦ a + nMulL a (sΛ⁻¹ tProj v)`, so that
`a + chartT P a s v = nMul a (s Λ⁻¹ tProj v)` (left translation by `a`). -/
noncomputable def chartT (P : Params) (a : E3) (s : ℝ) : E7 →L[ℝ] E3 :=
  (nMulL a).comp ((lamScale P s).comp tProj)

theorem chartT_inj (P : Params) (a : E3) {s : ℝ} (hs : s ≠ 0) (w : E7) (h : chartT P a s w = 0) :
    tProj w = 0 :=
  lamScale_inj P hs _ (nMulL_inj a _ h)

theorem prc_E4_norm_sq (w : E4) :
    ‖w‖ ^ 2 = w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 + w.ofLp 2 ^ 2 + w.ofLp 3 ^ 2 := by
  have h : ‖w‖ ^ 2 = ‖(show EuclideanSpace ℝ (Fin 4) from w)‖ ^ 2 := rfl
  rw [h, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_four]

theorem prc_E4_smul (c : ℝ) (x : E4) (i : Fin 4) : (c • x).ofLp i = c * x.ofLp i := by
  show (c • (show EuclideanSpace ℝ (Fin 4) from x)).ofLp i = c * (show EuclideanSpace ℝ (Fin 4) from x).ofLp i
  first | rfl | exact PiLp.smul_apply c _ i | rw [WithLp.ofLp_smul]; rfl

/-- `ℝ⁴ → ℂ²`, `(w⁰, w¹, w², w³) ↦ (w⁰ + i w¹, w² + i w³)` (an isometry for `|z|² = sqNorm z`). -/
noncomputable def w4C : E4 →L[ℝ] C2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ (Complex.mk (w.ofLp 0) (w.ofLp 1), Complex.mk (w.ofLp 2) (w.ofLp 3))
      map_add' := fun x y ↦ Prod.ext (Complex.ext (by first | rfl | simp) (by first | rfl | simp))
        (Complex.ext (by first | rfl | simp) (by first | rfl | simp))
      map_smul' := fun c x ↦ Prod.ext (Complex.ext (by simp [prc_E4_smul]) (by simp [prc_E4_smul]))
        (Complex.ext (by simp [prc_E4_smul]) (by simp [prc_E4_smul])) }

theorem sqNorm_w4C (w : E4) : sqNorm (w4C w) = ‖w‖ ^ 2 := by
  rw [prc_E4_norm_sq]
  simp [w4C, sqNorm, Complex.normSq_mk]
  ring

theorem w4C_inj : Function.Injective w4C := by
  intro x y h
  have : sqNorm (w4C (x - y)) = 0 := by
    rw [map_sub, h, sub_self]; simp [sqNorm]
  rw [sqNorm_w4C] at this
  have : ‖x - y‖ = 0 := by simpa using this
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

theorem prc_wProj_norm_le (v : E7) : ‖wProj v‖ ≤ ‖v‖ := by
  have h1 : ‖v‖ ^ 2 = ∑ i, E7.coord i v * E7.coord i v := E7.norm_sq_eq v
  have h2 : ‖wProj v‖ ^ 2 = E7.coord 0 v ^ 2 + E7.coord 4 v ^ 2 + E7.coord 5 v ^ 2 + E7.coord 6 v ^ 2 := by
    rw [prc_E4_norm_sq]
    have e0 : (wProj v).ofLp 0 = E7.coord 0 v := rfl
    have e1 : (wProj v).ofLp 1 = E7.coord 4 v := rfl
    have e2 : (wProj v).ofLp 2 = E7.coord 5 v := rfl
    have e3 : (wProj v).ofLp 3 = E7.coord 6 v := rfl
    rw [e0, e1, e2, e3]
  rw [Fin.sum_univ_seven] at h1
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h1, h2]
  nlinarith [sq_nonneg (E7.coord 1 v), sq_nonneg (E7.coord 2 v), sq_nonneg (E7.coord 3 v)]

theorem prc_sqNorm_add_ge (z u : C2) : 3 / 4 * sqNorm z - 3 * sqNorm u ≤ sqNorm (z + u) := by
  rw [AHEndAux.sqNorm_eq, AHEndAux.sqNorm_eq, AHEndAux.sqNorm_eq]
  simp only [Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg (z.1.re / 2 + 2 * u.1.re), sq_nonneg (z.1.im / 2 + 2 * u.1.im),
    sq_nonneg (z.2.re / 2 + 2 * u.2.re), sq_nonneg (z.2.im / 2 + 2 * u.2.im)]

/-- `w ↦ g (c + B w)`. -/
noncomputable def affF {AH : AtiyahHitchinData} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (g : E' → AH.Y) (c : E') (B : E4 →L[ℝ] E') : E4 → AH.Y := fun w ↦ g (c + B w)

theorem affF_contMDiffAt {AH : AtiyahHitchinData} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (g : E' → AH.Y) (c : E') (B : E4 →L[ℝ] E') (w : E4) (hg : ContMDiffAt 𝓘(ℝ, E') 𝓘₄ ∞ g (c + B w)) :
    ContMDiffAt 𝓘₄ 𝓘₄ ∞ (affF g c B) w :=
  hg.comp w (contDiffAt_const.add B.contDiff.contDiffAt).contMDiffAt

theorem affF_isInv {AH : AtiyahHitchinData} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (g : E' → AH.Y) (c : E') (B : E4 →L[ℝ] E') (w : E4) (hg : ContMDiffAt 𝓘(ℝ, E') 𝓘₄ ∞ g (c + B w))
    (hg' : Function.Injective (mfderiv 𝓘(ℝ, E') 𝓘₄ g (c + B w))) (hB : Function.Injective B) :
    (mfderiv 𝓘₄ 𝓘₄ (affF g c B) w).IsInvertible := by
  have hA : MDifferentiableAt 𝓘₄ 𝓘(ℝ, E') (fun w ↦ c + B w) w :=
    ((contDiffAt_const.add (B.contDiff : ContDiff ℝ ∞ B).contDiffAt).contMDiffAt : ContMDiffAt 𝓘₄ 𝓘(ℝ, E') ∞ (fun w ↦ c + B w) w).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (I := 𝓘₄) (I' := 𝓘(ℝ, E')) (I'' := 𝓘₄) w (hg.mdifferentiableAt (by simp)) hA
  have hAd : mfderiv 𝓘₄ 𝓘(ℝ, E') (fun w ↦ c + B w) w = B := by
    rw [mfderiv_eq_fderiv]; exact (B.hasFDerivAt.const_add c).fderiv
  refine prc_isInvertible_of_injective (E := E4) (mfderiv 𝓘₄ 𝓘₄ (affF g c B) w) ?_
  have h3 : (mfderiv 𝓘₄ 𝓘₄ (affF g c B) w : E4 →L[ℝ] E4) =
      (mfderiv 𝓘(ℝ, E') 𝓘₄ g (c + B w)).comp B := by
    have := hcomp
    rw [hAd] at this
    exact this
  rw [h3]
  exact hg'.comp hB

/-! ### The finite atlas of the compact part -/

/-- The chart `(extChartAt y).symm : ℝ⁴ → Y` at `y`. -/
noncomputable def atlasχ (AH : AtiyahHitchinData) (y : AH.Y) : E4 → AH.Y := (extChartAt 𝓘₄ y).symm

/-- Its centre `extChartAt y y`. -/
noncomputable def atlasC (AH : AtiyahHitchinData) (y : AH.Y) : E4 := extChartAt 𝓘₄ y y

theorem exists_atlasρ (AH : AtiyahHitchinData) (y : AH.Y) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (atlasC AH y) (2 * ρ) ⊆ (extChartAt 𝓘₄ y).target := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := 𝓘₄) y) (atlasC AH y)
    (mem_extChartAt_target y)
  exact ⟨ε / 2, by positivity, by rwa [show 2 * (ε / 2) = ε by ring]⟩

/-- Radius of the chart at `y`: `ball (atlasC y) (2 atlasρ y)` lies in the target of the chart. -/
noncomputable def atlasρ (AH : AtiyahHitchinData) (y : AH.Y) : ℝ := (exists_atlasρ AH y).choose

theorem atlasρ_pos (AH : AtiyahHitchinData) (y : AH.Y) : 0 < atlasρ AH y :=
  (exists_atlasρ AH y).choose_spec.1

theorem atlasρ_sub (AH : AtiyahHitchinData) (y : AH.Y) :
    Metric.ball (atlasC AH y) (2 * atlasρ AH y) ⊆ (extChartAt 𝓘₄ y).target :=
  (exists_atlasρ AH y).choose_spec.2

theorem atlas_smooth (AH : AtiyahHitchinData) (y : AH.Y) :
    ContMDiffOn 𝓘₄ 𝓘₄ ∞ (atlasχ AH y) (Metric.ball (atlasC AH y) (2 * atlasρ AH y)) :=
  (contMDiffOn_extChartAt_symm y).mono (atlasρ_sub AH y)

theorem atlas_inv (AH : AtiyahHitchinData) (y : AH.Y) {a : E4}
    (ha : a ∈ Metric.ball (atlasC AH y) (2 * atlasρ AH y)) :
    (mfderiv 𝓘₄ 𝓘₄ (atlasχ AH y) a).IsInvertible := by
  have hz : a ∈ interior (extChartAt 𝓘₄ y).target := by
    rw [(isOpen_extChartAt_target (I := 𝓘₄) y).interior_eq]; exact atlasρ_sub AH y ha
  exact (TauCeti.isLocalDiffeomorphAt_extChartAt_symm (n := ∞) hz).isInvertible_mfderiv (by simp)

theorem atlas_cover_open (AH : AtiyahHitchinData) (y : AH.Y) :
    atlasχ AH y '' Metric.ball (atlasC AH y) (atlasρ AH y) ∈ nhds y := by
  have hsub : Metric.ball (atlasC AH y) (atlasρ AH y) ⊆ (extChartAt 𝓘₄ y).target :=
    (Metric.ball_subset_ball (by linarith [atlasρ_pos AH y])).trans (atlasρ_sub AH y)
  have h1 : atlasχ AH y '' Metric.ball (atlasC AH y) (atlasρ AH y) =
      (extChartAt 𝓘₄ y).source ∩ (extChartAt 𝓘₄ y) ⁻¹' Metric.ball (atlasC AH y) (atlasρ AH y) :=
    (extChartAt 𝓘₄ y).symm_image_eq_source_inter_preimage hsub
  rw [h1]
  refine IsOpen.mem_nhds ((continuousOn_extChartAt y).isOpen_inter_preimage
    (isOpen_extChartAt_source y)
      (Metric.isOpen_ball : IsOpen (Metric.ball (atlasC AH y) (atlasρ AH y)))) ⟨mem_extChartAt_source y, ?_⟩
  exact (Metric.mem_ball_self (atlasρ_pos AH y) : atlasC AH y ∈ Metric.ball (atlasC AH y) (atlasρ AH y))

/-- A finite subatlas covering `{r ≤ R}` with a common lower bound `ρ0` of the radii. -/
structure CptData (AH : AtiyahHitchinData) (R : ℝ) where
  S : Finset AH.Y
  ρ0 : ℝ
  ρ0_pos : 0 < ρ0
  ρ0_le : ∀ i ∈ S, ρ0 ≤ atlasρ AH i
  cover : ∀ y : AH.Y, AH.r y ≤ R →
    ∃ i ∈ S, ∃ a ∈ Metric.ball (atlasC AH i) (atlasρ AH i), atlasχ AH i a = y

theorem exists_cptData (AH : AtiyahHitchinData) (R : ℝ) : Nonempty (CptData AH R) := by
  obtain ⟨t, -, hcov⟩ := (AHEndAux.sublevel_compact AH R).elim_nhds_subcover
    (fun y ↦ atlasχ AH y '' Metric.ball (atlasC AH y) (atlasρ AH y)) (fun y _ ↦ atlas_cover_open AH y)
  obtain ⟨ρ0, hρ0, hle⟩ : ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∀ i ∈ t, ρ0 ≤ atlasρ AH i := by
    by_cases ht : t.Nonempty
    · obtain ⟨i0, hi0, hmin⟩ := t.exists_min_image (atlasρ AH) ht
      exact ⟨atlasρ AH i0, atlasρ_pos AH i0, hmin⟩
    · exact ⟨1, one_pos, fun i hi ↦ (ht ⟨i, hi⟩).elim⟩
  refine ⟨⟨t, ρ0, hρ0, hle, fun y hy ↦ ?_⟩⟩
  have h := hcov hy
  simp only [Set.mem_iUnion] at h
  obtain ⟨i, hi, a, ha, rfl⟩ := h
  exact ⟨i, hi, a, ha, rfl⟩

/-! ### The two chart families -/

/-- Scale of the end charts in `z`: `δ = s / (4 g_s |z₀|)` (so `δ ≤ |z₀|/4` when `s ≤ g_s|z₀|²`). -/
noncomputable def endδ (P : Params) (s : ℝ) (z₀ : C2) : ℝ := s / (4 * P.gs * Real.sqrt (sqNorm z₀))

/-- **End chart** centred at `(n₀, endMap z₀)`, scale `s`:
`v ↦ (nMul n₀ (s Λ⁻¹ tProj v), endMap (z₀ + δ w4C (wProj v)))`. -/
noncomputable def endChart (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (z₀ : C2) (s : ℝ) :
    E7 → E3 × AH.Y :=
  rawChart AH n₀ (chartT P n₀ s) (affF AH.endMap z₀ (endδ P s z₀ • w4C))

/-- **Compact-part chart** centred at `(n₀, χ_i a)`, scale `s` (`κ = Y`-dilation `≍ s/g_s`):
`v ↦ (nMul n₀ (s Λ⁻¹ tProj v), χ_i (a + κ wProj v))`. -/
noncomputable def cptChart (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (i : AH.Y) (a : E4)
    (κ s : ℝ) : E7 → E3 × AH.Y :=
  rawChart AH n₀ (chartT P n₀ s) (affF (atlasχ AH i) a (κ • ContinuousLinearMap.id ℝ E4))

/-! ### The unwrapped (Gibbons–Hawking) end chart

The affine end chart `endChart` is NOT a bounded-geometry chart for `s ≫ g_s` (the Taub–NUT circle has length `≍ g_s`,
the affine `z`-ball has circle extent `s/|z₀|²`: scaled metric `1/(V|z₀|⁴)` in that direction). The end reference chart unwraps the circle: `z = e^{iψ/4}·hopf(x)` with the
north/south Hopf section (as `AtlasFamilyDefs.hopfN/hopfS/endUp`, same formulas; `θ(∂_ψ z) = 1`, `xh(hopf x) = x`), and
`x = x₀ + κ(w¹,w²,w³)`, `ψ = ψ₀ + κw⁰`, `κ = s/(8g_s)`. No twist of the `N`-point is needed: `θ`, `xh`, `g_TN`, `W^TN` are invariant
under `z ↦ e^{iα}z`. -/

/-- The `x`-part `(w¹, w², w³)` of `w ∈ ℝ⁴` (`w⁰` is the circle direction). -/
noncomputable def ghX3 : E4 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 ![w.ofLp 1, w.ofLp 2, w.ofLp 3]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> first | rfl | simp
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp [prc_E4_smul] }

/-- The north (`true`; Dirac string `{x³ = −|x|}`) or south (`false`; string `{x³ = |x|}`) Hopf section. -/
noncomputable def ghHopf (north : Bool) (x : E3) : C2 :=
  if north then
    ((Real.sqrt ((‖x‖ + x 2) / 2) : ℂ), (⟨x 0, x 1⟩ : ℂ) / (2 * (Real.sqrt ((‖x‖ + x 2) / 2) : ℂ)))
  else
    ((⟨x 0, -x 1⟩ : ℂ) / (2 * (Real.sqrt ((‖x‖ - x 2) / 2) : ℂ)), (Real.sqrt ((‖x‖ - x 2) / 2) : ℂ))

/-- The unwrapped Taub–NUT coordinates: `(x, ψ) ↦ e^{iψ/4}·hopf(x)` (`θ`-speed `1` in `ψ`). -/
noncomputable def ghZ (north : Bool) (x : E3) (ψ : ℝ) : C2 :=
  Complex.exp (Complex.I * ((ψ / 4 : ℝ) : ℂ)) • ghHopf north x

/-- The dilation `κ = s/(8g_s)` of the end chart in `(x, ψ)`. -/
noncomputable def ghκ (P : Params) (s : ℝ) : ℝ := s / (8 * P.gs)

/-- The `ℂ²`-part of the end chart: `w ↦ ghZ (x₀ + κ ghX3 w) (ψ₀ + κ w⁰)`. -/
noncomputable def ghF (P : Params) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (w : E4) : C2 :=
  ghZ north (x₀ + ghκ P s • ghX3 w) (ψ₀ + ghκ P s * w.ofLp 0)

/-- **The unwrapped end chart** at `(n₀, endMap(ghZ x₀ ψ₀))`, scale `s`:
`v ↦ (nMul n₀ (sΛ⁻¹ tProj v), endMap (ghF … (wProj v)))`. -/
noncomputable def endChartU (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) :
    E7 → E3 × AH.Y :=
  rawChart AH n₀ (chartT P n₀ s) (fun w ↦ AH.endMap (ghF P north x₀ ψ₀ s w))

/-- The region of the end chart centres with upper radius `hi`: `2R₁ < |x₀|`, `s ≤ g_s|x₀| ≤ hi`, and the section chosen
away from its Dirac string (`north ↔ x₀³ ≥ 0`). -/
def GHPt (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (s hi : ℝ) : Prop :=
  0 < s ∧ 2 * AH.R₁ < ‖x₀‖ ∧ s ≤ P.gs * ‖x₀‖ ∧ P.gs * ‖x₀‖ ≤ hi ∧ (if north then 0 ≤ x₀ 2 else x₀ 2 ≤ 0)


/-- `x(z)` as a vector of `E3`. -/
noncomputable def ghX0 (z : C2) : E3 := WithLp.toLp 2 ![xh z 0, xh z 1, xh z 2]

/-- The section used at `z`: north iff `x³(z) ≥ 0`. -/
noncomputable def ghN0 (z : C2) : Bool := decide (0 ≤ xh z 2)

/-- The angle of `z` in the section `ghN0 z` (junk `0` if none; `ghZ_centre` shows one exists). -/
noncomputable def ghψ0 (z : C2) : ℝ :=
  open Classical in if h : ∃ ψ : ℝ, ghZ (ghN0 z) (ghX0 z) ψ = z then h.choose else 0


theorem ghN0_spec (z : C2) : if ghN0 z then 0 ≤ ghX0 z 2 else ghX0 z 2 ≤ 0 := by
  unfold ghN0 ghX0
  by_cases h : 0 ≤ xh z 2
  · simp [h]
  · simp [h]; linarith [not_le.1 h]

theorem endMap_contMDiffAt' (AH : AtiyahHitchinData) {z : C2} (hz : AH.R₁ < sqNorm z) :
    ContMDiffAt 𝓘(ℝ, C2) 𝓘₄ ∞ AH.endMap z :=
  AH.endMap_smooth.contMDiffAt ((isOpen_lt continuous_const AHEndAux.sqNorm_cont).mem_nhds hz)

theorem endMap_injDeriv (AH : AtiyahHitchinData) {z : C2} (hz : AH.R₁ < sqNorm z) :
    Function.Injective (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z) := by
  obtain ⟨e, he⟩ := (AH.endMap_localDiffeo ⟨z, hz⟩).isInvertible_mfderiv (by simp)
  rw [← he]; exact e.injective

end Approx
end EinsteinSmallDiameter
