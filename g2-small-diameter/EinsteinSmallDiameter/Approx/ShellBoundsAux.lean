import EinsteinSmallDiameter.Approx.ShellBoundsDefs
import EinsteinSmallDiameter.Approx.AtlasPartsAux7

/-!
# Generic estimates for the band difference of the bulk torsion (`bt_band_diff`)

Unit-ball bound `sba_unit` for `T₁(bulkMap^*φ_app) − T₁(φ_add)` read in a chart, from the band data `TubeData`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion

namespace ShellBoundsAux

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `C²` norm (exponent `0`) from bounds on the first three derivatives. -/
theorem sba_holder2_of_enorm {s : Set E7} (g : E7 → W) {M : ℝ≥0∞}
    (h : ∀ j ≤ 2, ∀ x ∈ s, ‖iteratedFDeriv ℝ j g x‖ₑ ≤ M) :
    holderENormOn 2 0 s g ≤ 5 * M := by
  have hS : ∀ j ≤ 2, (⨆ x ∈ s, ‖iteratedFDeriv ℝ j g x‖ₑ) ≤ M :=
    fun j hj => iSup₂_le fun x hx => h j hj x hx
  have hH : eHolderNorm 0 (s.domRestrict (iteratedFDeriv ℝ 2 g)) ≤ 2 * M := by
    refine holder_domRestrict_le fun x hx y hy => ?_
    simp only [NNReal.coe_zero, ENNReal.rpow_zero, mul_one]
    calc edist (iteratedFDeriv ℝ 2 g x) (iteratedFDeriv ℝ 2 g y)
        ≤ ‖iteratedFDeriv ℝ 2 g x‖ₑ + ‖iteratedFDeriv ℝ 2 g y‖ₑ := by
          rw [edist_eq_enorm_sub]; exact enorm_sub_le
      _ ≤ M + M := add_le_add (h 2 le_rfl x hx) (h 2 le_rfl y hy)
      _ = 2 * M := by rw [two_mul]
  unfold holderENormOn
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  calc _ ≤ M + M + M + 2 * M := by
        gcongr
        · exact hS 0 (by norm_num)
        · exact hS 1 (by norm_num)
        · exact hS 2 (by norm_num)
    _ = 5 * M := by ring

/-- Generic bound: the alternatisation is bounded by `n + 1` (generic instances; the instance for
the norm of the outer operator does not synthesise for `E7`). -/
theorem sba_alt_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (n : ℕ) (w : E →L[ℝ] E [⋀^Fin n]→L[ℝ] F) :
    ‖ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F w‖ ≤ ((n : ℝ) + 1) * ‖w‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ContinuousAlternatingMap.norm_alternatizeUncurryFinCLM_le (norm_nonneg w))

/-- Generic bound on iterated derivatives of a composite with the alternatisation. -/
theorem sba_it_alt {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ)
    {g : D → (E →L[ℝ] E [⋀^Fin n]→L[ℝ] F)} {x : D} {m : ℕ} (hg : ContDiffAt ℝ m g x) {i : ℕ} (hi : i ≤ m) :
    ‖iteratedFDeriv ℝ i (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F ∘ g) x‖ ≤
      ((n : ℝ) + 1) * ‖iteratedFDeriv ℝ i g x‖ := by
  have h1 := (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := n) ℝ E F).norm_iteratedFDeriv_comp_left hg
    (n := i) (by exact_mod_cast hi)
  refine h1.trans ?_
  exact mul_le_mul_of_nonneg_right ContinuousAlternatingMap.norm_alternatizeUncurryFinCLM_le
    (norm_nonneg (iteratedFDeriv ℝ i g x))

/-- The alternatisation `Hom(ℝ⁷, Λᵏ) → Λᵏ⁺¹` as a continuous linear map. -/
noncomputable def Lalt (k : ℕ) : (E7 →L[ℝ] Alt k) →L[ℝ] Alt (k + 1) :=
  ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ

/-- `‖Lalt k w‖ ≤ (k+1)‖w‖`. -/
theorem Lalt_bound (k : ℕ) (w : E7 →L[ℝ] Alt k) : ‖Lalt k w‖ ≤ ((k : ℝ) + 1) * ‖w‖ :=
  sba_alt_bound (E := E7) (F := ℝ) k w

/-- **The exterior derivative costs one derivative**: `‖d f‖_{C²(s)} ≤ 5c‖f‖_{C³(s)}`. -/
theorem sba_holder_extDeriv {k : ℕ} {s : Set E7} (hs : IsOpen s) (f : E7 → Alt k)
    (hf : ContDiffOn ℝ 3 f s) {c : ℝ} (hc : 0 ≤ c) (hL : (k : ℝ) + 1 ≤ c) :
    holderENormOn 2 0 s (fun x => extDeriv f x) ≤
      (5 * ENNReal.ofReal c) * holderENormOn 3 0 s f := by
  have e : (fun x => extDeriv f x) = fun x => Lalt k (fderiv ℝ f x) := rfl
  rw [e, mul_assoc]
  refine sba_holder2_of_enorm _ ?_
  intro j hj x hx
  have hcd : ContDiffAt ℝ 3 f x := hf.contDiffAt (hs.mem_nhds hx)
  have hcd' : ContDiffAt ℝ (2 : ℕ) (fderiv ℝ f) x := hcd.fderiv_right (by norm_num)
  have h1 : ‖iteratedFDeriv ℝ j (Lalt k ∘ fderiv ℝ f) x‖ ≤ c * ‖iteratedFDeriv ℝ (j + 1) f x‖ := by
    rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (x := x) (n := j)]
    have hj' : j ≤ 2 := hj
    exact (sba_it_alt (D := E7) (E := E7) (F := ℝ) k (g := fderiv ℝ f) (x := x) (m := 2) hcd' hj').trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have h2 := Existence.AtlasPartsAux4.apa4_it_le 3 0 f (s := s) (j := j + 1) (by omega) hx
  calc ‖iteratedFDeriv ℝ j (fun x => Lalt k (fderiv ℝ f x)) x‖ₑ
      = ENNReal.ofReal ‖iteratedFDeriv ℝ j (Lalt k ∘ fderiv ℝ f) x‖ := (ofReal_norm_eq_enorm _).symm
    _ ≤ ENNReal.ofReal (c * ‖iteratedFDeriv ℝ (j + 1) f x‖) := ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal c * ‖iteratedFDeriv ℝ (j + 1) f x‖ₑ := by
        rw [ENNReal.ofReal_mul hc, ofReal_norm_eq_enorm]
    _ ≤ _ := by gcongr

/-- Triangle inequality for `holderENormOn` on an open set, for `C^k` functions. -/
theorem sba_holder_triangle {k : ℕ} (α : ℝ≥0) {s : Set E7} (hs : IsOpen s) {f₁ f₂ D : E7 → W}
    (h1 : ContDiffOn ℝ k f₁ s) (hD : ContDiffOn ℝ k D s) (he : ∀ p ∈ s, f₂ p = f₁ p - D p) :
    holderENormOn k α s f₁ ≤ holderENormOn k α s f₂ + holderENormOn k α s D := by
  have h2 : ContDiffOn ℝ k f₂ s := (h1.sub hD).congr he
  have hc : holderENormOn k α s f₁ = holderENormOn k α s (f₂ + D) :=
    apa_holder_congr k α hs (fun p hp => by simp [he p hp])
  rw [hc]
  refine holderENormOn_add_le_of k α s f₂ D (fun i hi x hx => ?_)
  exact iteratedFDeriv_add_apply ((h2.contDiffAt (hs.mem_nhds hx)).of_le (by exact_mod_cast hi))
    ((hD.contDiffAt (hs.mem_nhds hx)).of_le (by exact_mod_cast hi))



local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Readings of smooth forms in smooth charts are smooth. -/
theorem sba_reading_cd {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] [IsManifold 𝓘₇ ∞ N]
    (Φ : E7 → N) (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) {k : ℕ}
    (u : TauCeti.RoughForm 𝓘₇ N ℝ k) (hu : TauCeti.IsSmoothForm 𝓘₇ ∞ u) :
    ContDiff ℝ ∞ (chartReading Φ u) := by
  have hpull : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mpullback 𝓘₇ 𝓘₇ Φ u) := hu.mpullback hΦ
  have hmp : TauCeti.mpullback 𝓘₇ 𝓘₇ Φ u = chartReading Φ u := by
    funext q; ext v; exact TauCeti.mpullback_apply _ _ q v
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have h := hpull.contDiffWithinAt_inChartAt_self z
  rw [hmp] at h
  have : TauCeti.RoughForm.inChartAt (I := 𝓘₇) (M := E7) (F := ℝ) (k := k)
      (chartReading Φ u) z = chartReading Φ u := by
    funext w; exact model_inChartAt_k (chartReading Φ u) z w
  rw [this] at h
  simp at h
  exact contDiffWithinAt_univ.1 h

/-- The torsion read in a chart: `d` of the reading minus `τ₀Θ` of the pointwise form read through `DΦ`. -/
theorem sba_torsion_reading {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] [IsManifold 𝓘₇ ∞ N]
    (Φ : E7 → N) (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) (τ₀ : ℝ) (om : TauCeti.RoughForm 𝓘₇ N ℝ 3)
    (hom : TauCeti.IsSmoothForm 𝓘₇ ∞ om) (p : E7) :
    chartReading Φ (torsionOf τ₀ om) p = extDeriv (chartReading Φ om) p -
      τ₀ • pullAlt (mfderiv 𝓘₇ 𝓘₇ Φ p) (Theta (atPoint om (Φ p))) := by
  have h1 := chartReading_mextDeriv Φ (hΦ.of_le (by simp)) om (hom.of_le (by simp)) p
  unfold chartReading at h1 ⊢
  rw [← h1]
  ext v
  rfl


/-- Additivity of the Hölder norm of a sum of `C^k` functions on an open set. -/
theorem sba_holder_add {k : ℕ} (α : ℝ≥0) {s : Set E7} (hs : IsOpen s) {f g : E7 → W}
    (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g s) :
    holderENormOn k α s (fun p => f p + g p) ≤ holderENormOn k α s f + holderENormOn k α s g :=
  holderENormOn_add_le_of k α s f g (fun i hi x hx =>
    iteratedFDeriv_add_apply ((hf.contDiffAt (hs.mem_nhds hx)).of_le (by exact_mod_cast hi))
      ((hg.contDiffAt (hs.mem_nhds hx)).of_le (by exact_mod_cast hi)))

/-- `x ↦ d f x` is smooth for smooth `f`. -/
theorem sba_extDeriv_cd {k : ℕ} {f : E7 → Alt k} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun x => extDeriv f x) := by
  have e : (fun x => extDeriv f x) = fun x => Lalt k (fderiv ℝ f x) := rfl
  rw [e]
  exact (Lalt k).contDiff.comp (hf.fderiv_right (m := ∞) le_rfl)

/-- The reading identity: `φ_add = P + dG + E` read in a chart, from the band data. -/
theorem sba_reading_id (I : ConstructionInput) {φP : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3}
    (G : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 2) (E : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3)
    (hG : TauCeti.IsSmoothForm 𝓘₇ ∞ G) (Φ : E7 → BulkCover I.D) (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) (p : E7)
    (h1 : atPoint (k := 3) φP (Φ p) = atPoint (k := 3) (phiAdd I) (Φ p) -
      atPoint (k := 3) (TauCeti.mextDeriv G) (Φ p) - atPoint (k := 3) E (Φ p)) :
    chartReading Φ (phiAdd I) p =
      chartReading Φ φP p + extDeriv (chartReading Φ G) p + chartReading Φ E p := by
  have h2 := chartReading_mextDeriv Φ (hΦ.of_le (by simp)) G (hG.of_le (by simp)) p
  have h3 : atPoint (k := 3) (phiAdd I) (Φ p) = atPoint (k := 3) φP (Φ p) +
      atPoint (k := 3) (TauCeti.mextDeriv G) (Φ p) + atPoint (k := 3) E (Φ p) := by rw [h1]; abel
  have h5 : pullAlt (mfderiv 𝓘₇ 𝓘₇ Φ p) (atPoint (k := 3) (phiAdd I) (Φ p)) =
      pullAlt (mfderiv 𝓘₇ 𝓘₇ Φ p) (atPoint (k := 3) φP (Φ p)) +
      pullAlt (mfderiv 𝓘₇ 𝓘₇ Φ p) (atPoint (k := 3) (TauCeti.mextDeriv G) (Φ p)) +
      pullAlt (mfderiv 𝓘₇ 𝓘₇ Φ p) (atPoint (k := 3) E (Φ p)) := by
    rw [h3]
    ext v
    rfl
  rw [← h2]
  exact h5

theorem sba_P_pos (I : ConstructionInput) {K : ℝ → ℝ} (S : ApproxSolution I (l4Inputs I) K) (q : BulkCover I.D) :
    IsPositive (atPoint (k := 3) (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) S.φ) q) := by
  obtain ⟨B0, hB⟩ := (bulkMap_localDiffeo I).isInvertible_mfderiv (by simp) q
  let B : E7 ≃L[ℝ] E7 := B0
  have e : atPoint (k := 3) (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) S.φ) q =
      pullAlt (B : E7 →L[ℝ] E7) (atPoint (k := 3) S.φ (bulkMap I q)) := by
    ext v
    show S.φ (bulkMap I q) (fun i => mfderiv 𝓘₇ 𝓘₇ (bulkMap I) q (v i)) = _
    rw [← hB]; rfl
  rw [e]
  exact csAux_isPositive_pullAlt (S.positive _) B

/-- **The unit-ball bound of the band difference** (core of `bt_band_diff`; chart `Φ`, scale `s`). -/
theorem sba_unit (I : ConstructionInput) {K : ℝ → ℝ} (S : ApproxSolution I (l4Inputs I) K)
    (hadd : TauCeti.IsSmoothForm 𝓘₇ ∞ (phiAdd I)) {Kt : ℝ → ℝ}
    (hT : TubeData I (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) S.φ) S.err Kt)
    (Φ : E7 → BulkCover I.D) (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) {s A : ℝ} (hs : 0 < s)
    (hR : ∀ p ∈ ball (0 : E7) 1, Scales.rc I.P ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (Φ p)) ∧
      s ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (Φ p)))
    (hH : holderENormOn 3 0 (ball 0 1) (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiAdd I) p) ≤ ENNReal.ofReal A)
    (hm : ∀ p ∈ ball (0 : E7) 1, ∀ v : E7,
      A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ (phiAdd I) p) v‖ ^ 2)
    (hpos : ∀ p ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ (phiAdd I) p))
    (hφpos : ∀ p ∈ ball (0 : E7) 1, IsPositive (atPoint (phiAdd I) (Φ p)))
    (hinv : ∀ p ∈ ball (0 : E7) 1, (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible)
    {Cadm B Cθ : ℝ}
    (hθ : ∀ {s' : Set E7}, IsOpen s' → ∀ {a b : E7 → Alt 3}, ContDiffOn ℝ 2 a s' → ContDiffOn ℝ 2 b s' →
      (∀ y ∈ s', a y ∈ Existence.AtlasPartsAux5.apa5Adm Cadm) →
      (∀ y ∈ s', b y ∈ Existence.AtlasPartsAux5.apa5Adm Cadm) →
      (∀ y ∈ s', ‖iteratedFDeriv ℝ 1 a y‖ₑ ≤ ENNReal.ofReal B ∧ ‖iteratedFDeriv ℝ 2 a y‖ₑ ≤ ENNReal.ofReal B) →
      (∀ y ∈ s', ‖iteratedFDeriv ℝ 1 b y‖ₑ ≤ ENNReal.ofReal B ∧ ‖iteratedFDeriv ℝ 2 b y‖ₑ ≤ ENNReal.ofReal B) →
      holderENormOn 2 0 s' (fun x => Theta (a x) - Theta (b x)) ≤
        ENNReal.ofReal Cθ * holderENormOn 2 0 s' (fun x => a x - b x))
    (hCθ : 0 ≤ Cθ)
    (haadm : ∀ p ∈ ball (0 : E7) 1, s⁻¹ ^ 3 • chartReading Φ (phiAdd I) p ∈
      Existence.AtlasPartsAux5.apa5Adm Cadm)
    (hBa : ∀ y ∈ ball (0 : E7) 1,
      ‖iteratedFDeriv ℝ 1 (fun p => s⁻¹ ^ 3 • chartReading Φ (phiAdd I) p) y‖ₑ ≤ ENNReal.ofReal B ∧
      ‖iteratedFDeriv ℝ 2 (fun p => s⁻¹ ^ 3 • chartReading Φ (phiAdd I) p) y‖ₑ ≤ ENNReal.ofReal B)
    (hbadm : ∀ p ∈ ball (0 : E7) 1,
      s⁻¹ ^ 3 • chartReading Φ (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) S.φ) p ∈
        Existence.AtlasPartsAux5.apa5Adm Cadm)
    (hBb : ∀ y ∈ ball (0 : E7) 1,
      ‖iteratedFDeriv ℝ 1 (fun p => s⁻¹ ^ 3 • chartReading Φ (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) S.φ) p) y‖ₑ ≤
        ENNReal.ofReal B ∧
      ‖iteratedFDeriv ℝ 2 (fun p => s⁻¹ ^ 3 • chartReading Φ (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) S.φ) p) y‖ₑ ≤
        ENNReal.ofReal B)
    {c2 c3 : ℝ} (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hL2 : ((2 : ℕ) : ℝ) + 1 ≤ c2) (hL3 : ((3 : ℕ) : ℝ) + 1 ≤ c3)
    (hsrc : Scales.rc I.P ≤ 2 * s) (hτ : |Scales.τ₀ I.P| * Scales.rc I.P ≤ 1) :
    ∃ δ' : E7 → Alt 4, ContDiffOn ℝ 2 δ' (ball 0 1) ∧
      (∀ p ∈ ball (0 : E7) 1, s⁻¹ ^ 4 • (chartReading Φ (torsionOf (Scales.τ₀ I.P)
          (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) S.φ)) p -
        chartReading Φ (torsionOf (Scales.τ₀ I.P) (phiAdd I)) p) = δ' p) ∧
      holderENormOn 2 0 (ball 0 1) δ' ≤ ENNReal.ofReal (|Kt A| *
        (2 * (5 * c3) + Cθ * (2 * (5 * c2) + 3)) * |Scales.τ₀ I.P| * |S.err|) := by
  set P := TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) S.φ with hPdef
  have hPs : TauCeti.IsSmoothForm 𝓘₇ ∞ P := S.smooth.mpullback (bulkMap_smooth I)
  obtain ⟨G, E, hG, hE, heq, hGs, hEs⟩ := hT
  have hg := hGs Φ s A hs hΦ hR hH hm hpos
  have he := hEs Φ s A hs hΦ hR hH hm hpos
  have hgc : ContDiff ℝ ∞ (chartReading Φ G) := sba_reading_cd Φ hΦ G hG
  have hec : ContDiff ℝ ∞ (chartReading Φ E) := sba_reading_cd Φ hΦ E hE
  have hPc : ContDiff ℝ ∞ (chartReading Φ P) := sba_reading_cd Φ hΦ P hPs
  have hAc : ContDiff ℝ ∞ (chartReading Φ (phiAdd I)) := sba_reading_cd Φ hΦ _ hadd
  set τ := Scales.τ₀ I.P with hτdef
  set gT : E7 → Alt 2 := fun p => s⁻¹ ^ 2 • chartReading Φ G p with hgT
  set eT : E7 → Alt 3 := fun p => s⁻¹ ^ 3 • chartReading Φ E p with heT
  set a : E7 → Alt 3 := fun p => s⁻¹ ^ 3 • chartReading Φ (phiAdd I) p with ha
  set b : E7 → Alt 3 := fun p => s⁻¹ ^ 3 • chartReading Φ P p with hb
  have hgTc : ContDiff ℝ ∞ gT := hgc.const_smul _
  have heTc : ContDiff ℝ ∞ eT := hec.const_smul _
  have hac : ContDiff ℝ ∞ a := hAc.const_smul _
  have hbc : ContDiff ℝ ∞ b := hPc.const_smul _
  have hdgT : ContDiff ℝ ∞ (fun x => extDeriv gT x) := sba_extDeriv_cd hgTc
  have hdeT : ContDiff ℝ ∞ (fun x => extDeriv eT x) := sba_extDeriv_cd heTc
  have hdg : ContDiff ℝ ∞ (fun x => extDeriv (chartReading Φ G) x) := sba_extDeriv_cd hgc
  have hdE : ContDiff ℝ ∞ (fun x => extDeriv (chartReading Φ E) x) := sba_extDeriv_cd hec
  -- the reading identity
  have hrd : ∀ p ∈ ball (0 : E7) 1, chartReading Φ (phiAdd I) p =
      chartReading Φ P p + extDeriv (chartReading Φ G) p + chartReading Φ E p :=
    fun p hp => sba_reading_id I G E hG Φ hΦ p (heq (Φ p) (hR p hp).1)
  -- `d` of the identity
  have hdE_id : ∀ p ∈ ball (0 : E7) 1, extDeriv (chartReading Φ (phiAdd I)) p =
      extDeriv (chartReading Φ P) p + extDeriv (chartReading Φ E) p := by
    intro p hp
    have hev : chartReading Φ (phiAdd I) =ᶠ[nhds p]
        fun q => (chartReading Φ P q + extDeriv (chartReading Φ G) q) + chartReading Φ E q :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hp) (fun q hq => hrd q hq)
    rw [hev.extDeriv_eq]
    have d1 : DifferentiableAt ℝ (fun q => chartReading Φ P q + extDeriv (chartReading Φ G) q) p :=
      (hPc.add hdg).differentiable (by simp) p
    have d2 : DifferentiableAt ℝ (chartReading Φ E) p := hec.differentiable (by simp) p
    rw [extDeriv_fun_add d1 d2]
    have d3 : DifferentiableAt ℝ (chartReading Φ P) p := hPc.differentiable (by simp) p
    have d4 : DifferentiableAt ℝ (fun x => extDeriv (chartReading Φ G) x) p := hdg.differentiable (by simp) p
    rw [extDeriv_fun_add d3 d4]
    have h0 : extDeriv (fun x => extDeriv (chartReading Φ G) x) p = 0 := by
      have := extDeriv_extDeriv (r := ∞) hgc (by simp)
      exact congrFun this p
    rw [h0, add_zero]
  -- the formula for `δ'`
  set δ' : E7 → Alt 4 := fun p => (-s⁻¹) • extDeriv eT p + (-τ) • (Theta (b p) - Theta (a p)) with hδ'

  have hP3 : ∀ p ∈ ball (0 : E7) 1, IsPositive (atPoint (k := 3) P (Φ p)) := fun p _ => sba_P_pos I S (Φ p)
  have h2le : ((2 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by simp
  have hb2 : ContDiffOn ℝ 2 (fun p => Theta (b p)) (ball 0 1) :=
    (contDiffOn_Theta.of_le (by simp)).comp (hbc.of_le h2le).contDiffOn (fun p hp => (hbadm p hp).1)
  have ha2 : ContDiffOn ℝ 2 (fun p => Theta (a p)) (ball 0 1) :=
    (contDiffOn_Theta.of_le (by simp)).comp (hac.of_le h2le).contDiffOn (fun p hp => (haadm p hp).1)
  have hX2 : ContDiffOn ℝ 2 (fun p => (-s⁻¹) • extDeriv eT p) (ball 0 1) :=
    ((hdeT.of_le h2le).contDiffOn).const_smul _
  have hY2 : ContDiffOn ℝ 2 (fun p => (-τ) • (Theta (b p) - Theta (a p))) (ball 0 1) :=
    (hb2.sub ha2).const_smul _
  have hδ2 : ContDiffOn ℝ 2 δ' (ball 0 1) := hX2.add hY2
  -- the identity `b - a`
  have hba : ∀ p ∈ ball (0 : E7) 1, b p - a p = (-s⁻¹) • extDeriv gT p + (-1 : ℝ) • eT p := by
    intro p hp
    have h1 := hrd p hp
    have h2 : extDeriv gT p = s⁻¹ ^ 2 • extDeriv (chartReading Φ G) p := by
      show extDeriv (s⁻¹ ^ 2 • chartReading Φ G) p = _
      exact extDeriv_fun_smul _ _
    simp only [hb, ha, heT, h2, h1, smul_add, smul_smul]
    have e3 : (-s⁻¹) * s⁻¹ ^ 2 = -(s⁻¹ ^ 3) := by ring
    rw [e3]
    module
  refine ⟨δ', hδ2, ?_, ?_⟩
  · intro p hp
    have hD := hinv p hp
    rw [sba_torsion_reading Φ hΦ τ P hPs p, sba_torsion_reading Φ hΦ τ (phiAdd I) hadd p, hdE_id p hp]
    have hread := Existence.AtlasPartsAux7b.apa7_read_id' (mfderiv 𝓘₇ 𝓘₇ Φ p) hD
      (w1 := atPoint (k := 3) P (Φ p)) (w2 := atPoint (k := 3) (phiAdd I) (Φ p)) (hP3 p hp) (hφpos p hp) τ hs
      (X := b p) (Y := a p) rfl rfl
    have hread' : s⁻¹ ^ 4 • (τ • pullAlt (mfderiv 𝓘₇ 𝓘₇ Φ p) (Theta (atPoint (k := 3) P (Φ p))) -
        τ • pullAlt (mfderiv 𝓘₇ 𝓘₇ Φ p) (Theta (atPoint (k := 3) (phiAdd I) (Φ p)))) =
        τ • (Theta (b p) - Theta (a p)) := by
      rw [← hread]
      congr 1
    have hed : extDeriv eT p = s⁻¹ ^ 3 • extDeriv (chartReading Φ E) p := by
      show extDeriv (s⁻¹ ^ 3 • chartReading Φ E) p = _
      exact extDeriv_fun_smul _ _
    show _ = (-s⁻¹) • extDeriv eT p + (-τ) • (Theta (b p) - Theta (a p))
    rw [hed, neg_smul τ (Theta (b p) - Theta (a p)), ← hread']
    module
  · have hs1 : 0 < s⁻¹ := inv_pos.2 hs
    have hτ0 : 0 ≤ |τ| := abs_nonneg _
    have h3le : ((3 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by simp
    have heT3 : ContDiffOn ℝ 3 eT (ball 0 1) := (heTc.of_le h3le).contDiffOn
    have hgT3 : ContDiffOn ℝ 3 gT (ball 0 1) := (hgTc.of_le h3le).contDiffOn
    set eg : ℝ := |Kt A| * (Scales.rc I.P * |S.err|) with hegdef
    set ee : ℝ := |Kt A| * (|τ| * Scales.rc I.P * |S.err|) with heedef
    have hrc0 : 0 ≤ Scales.rc I.P := by
      have := I.P.LT_pos
      unfold Scales.rc; positivity
    have hg_le : holderENormOn 3 0 (ball 0 1) gT ≤ ENNReal.ofReal eg := by
      refine hg.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hegdef]
      calc Kt A * (Scales.rc I.P * S.err) ≤ |Kt A * (Scales.rc I.P * S.err)| := le_abs_self _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hrc0]
    have he_le : holderENormOn 3 0 (ball 0 1) eT ≤ ENNReal.ofReal ee := by
      refine he.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [heedef]
      calc Kt A * (|τ| * Scales.rc I.P * S.err) ≤ |Kt A * (|τ| * Scales.rc I.P * S.err)| := le_abs_self _
        _ = _ := by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hrc0, abs_abs]
    -- the term `X`
    have hX : holderENormOn 2 0 (ball 0 1) (fun p => (-s⁻¹) • extDeriv eT p) ≤
        ENNReal.ofReal (s⁻¹ * (5 * c3 * ee)) := by
      refine (Existence.AtlasPartsAux7.apa7_holder_smul_abs 2 0 _ _ _).trans ?_
      have h1 := sba_holder_extDeriv (isOpen_ball (x := (0 : E7)) (ε := 1)) eT heT3 hc3 hL3
      rw [abs_neg, abs_of_pos hs1]
      calc ENNReal.ofReal s⁻¹ * holderENormOn 2 0 (ball 0 1) (fun x => extDeriv eT x)
          ≤ ENNReal.ofReal s⁻¹ * ((5 * ENNReal.ofReal c3) * ENNReal.ofReal ee) := by
            gcongr
            exact h1.trans (by gcongr)
        _ = ENNReal.ofReal (s⁻¹ * (5 * c3 * ee)) := by
            have h5 : (5 : ℝ≥0∞) = ENNReal.ofReal 5 := by simp
            rw [h5, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hc3),
              ← ENNReal.ofReal_mul hs1.le]
    -- the term `b - a`
    have hdg_term : holderENormOn 2 0 (ball 0 1) (fun p => (-s⁻¹) • extDeriv gT p) ≤
        ENNReal.ofReal (s⁻¹ * (5 * c2 * eg)) := by
      refine (Existence.AtlasPartsAux7.apa7_holder_smul_abs 2 0 _ _ _).trans ?_
      have h1 := sba_holder_extDeriv (isOpen_ball (x := (0 : E7)) (ε := 1)) gT hgT3 hc2 hL2
      rw [abs_neg, abs_of_pos hs1]
      calc ENNReal.ofReal s⁻¹ * holderENormOn 2 0 (ball 0 1) (fun x => extDeriv gT x)
          ≤ ENNReal.ofReal s⁻¹ * ((5 * ENNReal.ofReal c2) * ENNReal.ofReal eg) := by
            gcongr
            exact h1.trans (by gcongr)
        _ = ENNReal.ofReal (s⁻¹ * (5 * c2 * eg)) := by
            have h5 : (5 : ℝ≥0∞) = ENNReal.ofReal 5 := by simp
            rw [h5, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hc2),
              ← ENNReal.ofReal_mul hs1.le]
    have he_term : holderENormOn 2 0 (ball 0 1) (fun p => (-1 : ℝ) • eT p) ≤ ENNReal.ofReal (3 * ee) := by
      refine (Existence.AtlasPartsAux7.apa7_holder_smul_abs 2 0 _ _ _).trans ?_
      rw [abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
      refine (Existence.AtlasPartsAux7.apa7_holder23 _ _).trans ?_
      have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
      calc (3 : ℝ≥0∞) * holderENormOn 3 0 (ball 0 1) eT ≤ 3 * ENNReal.ofReal ee := by gcongr
        _ = ENNReal.ofReal (3 * ee) := by rw [h3, ← ENNReal.ofReal_mul (by norm_num)]
    have hbma : holderENormOn 2 0 (ball 0 1) (fun x => b x - a x) ≤
        ENNReal.ofReal (s⁻¹ * (5 * c2 * eg) + 3 * ee) := by
      have hc := apa_holder_congr 2 0 (isOpen_ball (x := (0 : E7)) (ε := 1))
        (f := fun x => b x - a x) (g := fun p => (-s⁻¹) • extDeriv gT p + (-1 : ℝ) • eT p) hba
      rw [hc]
      have hd1 : ContDiffOn ℝ 2 (fun p => (-s⁻¹) • extDeriv gT p) (ball 0 1) :=
        ((hdgT.of_le h2le).contDiffOn).const_smul _
      have hd2 : ContDiffOn ℝ 2 (fun p => (-1 : ℝ) • eT p) (ball 0 1) :=
        ((heTc.of_le h2le).contDiffOn).const_smul _
      refine (sba_holder_add 0 isOpen_ball hd1 hd2).trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add hdg_term he_term
    -- the term `Y`
    have hba2 : ContDiffOn ℝ 2 b (ball 0 1) := (hbc.of_le h2le).contDiffOn
    have haa2 : ContDiffOn ℝ 2 a (ball 0 1) := (hac.of_le h2le).contDiffOn
    have hΘ := hθ (isOpen_ball (x := (0 : E7)) (ε := 1)) hba2 haa2 hbadm haadm hBb hBa
    have hY : holderENormOn 2 0 (ball 0 1) (fun p => (-τ) • (Theta (b p) - Theta (a p))) ≤
        ENNReal.ofReal (|τ| * (Cθ * (s⁻¹ * (5 * c2 * eg) + 3 * ee))) := by
      refine (Existence.AtlasPartsAux7.apa7_holder_smul_abs 2 0 _ _ _).trans ?_
      rw [abs_neg]
      calc ENNReal.ofReal |τ| * holderENormOn 2 0 (ball 0 1) (fun p => Theta (b p) - Theta (a p))
          ≤ ENNReal.ofReal |τ| * (ENNReal.ofReal Cθ * ENNReal.ofReal (s⁻¹ * (5 * c2 * eg) + 3 * ee)) := by
            gcongr
            exact hΘ.trans (by gcongr)
        _ = _ := by
            rw [← ENNReal.ofReal_mul hCθ, ← ENNReal.ofReal_mul hτ0]
    refine (sba_holder_add 0 isOpen_ball hX2 hY2).trans ?_
    refine (add_le_add hX hY).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    -- real arithmetic
    have hsr : s⁻¹ * Scales.rc I.P ≤ 2 := by
      calc s⁻¹ * Scales.rc I.P ≤ s⁻¹ * (2 * s) := by gcongr
        _ = 2 := by field_simp
    have hKt : 0 ≤ |Kt A| := abs_nonneg _
    have herr : 0 ≤ |S.err| := abs_nonneg _
    have c2' : 0 ≤ 5 * c2 := by positivity
    have c3' : 0 ≤ 5 * c3 := by positivity
    have e1 : s⁻¹ * (5 * c3 * ee) = (5 * c3) * (|Kt A| * |τ| * |S.err|) * (s⁻¹ * Scales.rc I.P) := by
      rw [heedef]; ring
    have e2 : s⁻¹ * (5 * c2 * eg) = (5 * c2) * (|Kt A| * |S.err|) * (s⁻¹ * Scales.rc I.P) := by
      rw [hegdef]; ring
    have e3 : ee = (|Kt A| * |S.err|) * (|τ| * Scales.rc I.P) := by rw [heedef]; ring
    have b1 : s⁻¹ * (5 * c3 * ee) ≤ (5 * c3) * (|Kt A| * |τ| * |S.err|) * 2 := by
      rw [e1]; gcongr
    have b2 : s⁻¹ * (5 * c2 * eg) ≤ (5 * c2) * (|Kt A| * |S.err|) * 2 := by
      rw [e2]; gcongr
    have b3 : ee ≤ |Kt A| * |S.err| := by
      rw [e3]
      calc (|Kt A| * |S.err|) * (|τ| * Scales.rc I.P) ≤ (|Kt A| * |S.err|) * 1 := by gcongr
        _ = _ := mul_one _
    have hCθ' := hCθ
    calc s⁻¹ * (5 * c3 * ee) + |τ| * (Cθ * (s⁻¹ * (5 * c2 * eg) + 3 * ee))
        ≤ (5 * c3) * (|Kt A| * |τ| * |S.err|) * 2 +
          |τ| * (Cθ * ((5 * c2) * (|Kt A| * |S.err|) * 2 + 3 * (|Kt A| * |S.err|))) := by
          gcongr
      _ = |Kt A| * (2 * (5 * c3) + Cθ * (2 * (5 * c2) + 3)) * |τ| * |S.err| := by ring


/-- Dilation of the unit-ball bound to the chart ball (end of the proof of `bt_band_diff`). -/
theorem sba_dil {c₀ t Y : ℝ} (hc0 : 0 < c₀) (ht : 0 < t) {δ : E7 → W}
    (hcd : ContDiffOn ℝ 2 δ (ball 0 1)) (hY : holderENormOn 2 0 (ball 0 1) δ ≤ ENNReal.ofReal Y) :
    holderENormOn 1 α₀ (ball 0 c₀) (fun p => t⁻¹ ^ 4 • δ (c₀⁻¹ • p)) ≤
      ENNReal.ofReal (t⁻¹ ^ 4 * (max 1 (c₀⁻¹ ^ ((1 : ℝ) + (α₀ : ℝ))) * (2 * Y))) := by
  have hα : α₀ ≤ 1 := by unfold α₀; norm_num
  have hc1' := apa_holder_smul 1 α₀ (ball (0 : E7) c₀) (fun p => δ (c₀⁻¹ • p)) (c := t⁻¹ ^ 4) (by positivity)
  have hcs := holderENormOn_comp_smul 1 α₀ (lam := c₀⁻¹) (c := c₀) (inv_pos.2 hc0) δ
  rw [inv_mul_cancel₀ hc0.ne'] at hcs
  have hc21 := Existence.AtlasPartsAux.apa_c2_c1 (α := α₀) hα (c := (0 : E7)) (r := 1) le_rfl hcd
  have hMcast : (((1 : ℕ) : ℝ) + ((α₀ : ℝ≥0) : ℝ)) = 1 + (α₀ : ℝ) := by simp
  rw [hMcast] at hcs
  have hMnn : 0 ≤ max 1 (c₀⁻¹ ^ ((1 : ℝ) + (α₀ : ℝ))) := le_trans zero_le_one (le_max_left _ _)
  calc _ ≤ ENNReal.ofReal (t⁻¹ ^ 4) * holderENormOn 1 α₀ (ball 0 c₀) (fun p => δ (c₀⁻¹ • p)) := hc1'
    _ ≤ ENNReal.ofReal (t⁻¹ ^ 4) * (ENNReal.ofReal (max 1 (c₀⁻¹ ^ ((1 : ℝ) + (α₀ : ℝ)))) *
          (2 * ENNReal.ofReal Y)) := by
        gcongr
        refine hcs.trans ?_
        gcongr
        exact hc21.trans (by gcongr)
    _ = _ := by
        symm
        rw [ENNReal.ofReal_mul (p := t⁻¹ ^ 4) (pow_nonneg (inv_nonneg.2 ht.le) 4),
          ENNReal.ofReal_mul (p := max 1 (c₀⁻¹ ^ ((1 : ℝ) + (α₀ : ℝ)))) hMnn,
          ENNReal.ofReal_mul (p := 2) (by norm_num)]
        simp

end ShellBoundsAux
end Approx
end EinsteinSmallDiameter
