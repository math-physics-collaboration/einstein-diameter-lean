import EinsteinSmallDiameter.Approx.ShellParts
import EinsteinSmallDiameter.Approx.CoreCorrectionParts
import EinsteinSmallDiameter.Approx.ShellSplitAux
import EinsteinSmallDiameter.Approx.VerifyAux
import EinsteinSmallDiameter.Approx.ShellSplitAux2
import EinsteinSmallDiameter.Approx.ShellSplitAux4
import EinsteinSmallDiameter.Approx.ACoreSmoothAux

/-!
# Split of `exists_shellData` (radial gauge lemma, splitting,
external-part lemma, matching lemma, core-structure lemma, potentials lemma (iii))

**Shape of the split.** On the shell `{r_c ≤ g_s r_Y ≤ 2r_c}` of the core cover of the family `F`,
`ω := ν^*φ_add` (well defined: two local lifts of `ν` differ by an element of `Π̂`, and `φ_add` is
`Π̂`-invariant) and
`ω − φ_core − dΓ = (ω − φ_core^TN − dΓ) + (φ_prod^TN − φ_prod)`,
where `φ_prod^TN = λ¹²³ + Σλⁱ∧g_s²Wᵢ^TN` uses the Taub–NUT triple `W^TN` of AH4 descended to the end of `Y`
(`IsTNTriple`) and `φ_core^TN = φ_prod^TN + m̃φ₁ + a_Fλ¹²³`. The second bracket is the `Y`-side of
the matching lemma (exponentially small, `matching_triple`); the first is the bundle side (the radial gauge lemma, the splitting,
the external-part lemma, the `O(m̃)` cancellation by `γ_A` and the radial homotopy), the lemma `exists_extGamma`. Then
`Γ := ` that lemma's form, `D := ψ·(ω − φ_core − dΓ)` with a cut-off `ψ(g_s r_Y)` equal to `0` below `r_c/2` and
`1` above `3r_c/4`, so `split` is a tautology on `{g_s r_Y ≥ r_c}` and `D_small` is the sum of the two bounds.

**A missing hypothesis.** All constants of `ShellData` must be uniform in `N`, but
nothing in `FamilyScales`/`HasPaperCurvature` ties `(Is N).AH` together, and the matching error depends on the
AH4 constants (`C k`, `c`, `R₁`) of `(Is N).AH`. The lemmas below assume `hY : ∀ N, (Is N).AH = (Is 0).AH`
(available at the top: `fam_L2Hyps2` has `∀ N, (Is N).AH = Yc.ah`; `exists_family` builds the family from one
`AH`). `exists_shellData` (`ShellParts`), `exists_coverForms(')`, `exists_approxSolution` and
`exists_solFamily` should receive the same hypothesis; `exists_shellData'` below is `exists_shellData` + `hY`.

Scale conventions (for `CoreChartSmall`, a scaled reading `s^{−k}Φ^*ω` measures `|ω|_g`):
`|τ₀|r_c = πε/20` (from `g_s = 5m̃L_T²/π`, `r_c = L_T/8`), so `D_small`'s `|τ₀|r_c err` is `≍ m̃r_c·ε log(1/ε)`,
the bound `|D_ext| ≤ Crm̃ε log(1/ε)`; `Γ` (a 2-form, `|Γ|_g ≲ r·err`) is bounded by `r_c·err`.
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel

variable (I : ConstructionInput)

/-- `ω` is `ν_F^*φ_add` on `{lo ≤ g_s r_Y}`, read through local lifts of `ν_F` (as in `ShellData.split`). -/
def LiftsPhiAdd (F : Fam) (lo : ℝ) (om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3) : Prop :=
  ∀ (q : CoreCover I.P I.AH) (p : BulkCover I.D), lo ≤ I.P.gs * I.AH.r q.1.2 →
    I.N.ν F q = Quotient.mk _ p →
    ∃ U : Set (CoreCover I.P I.AH), IsOpen U ∧ q ∈ U ∧ ∃ ℓ : CoreCover I.P I.AH → BulkCover I.D,
      ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ U ∧ ℓ q = p ∧ (∀ q' ∈ U, I.N.ν F q' = Quotient.mk _ (ℓ q')) ∧
      ∀ q' ∈ U, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ (phiAdd I)) q' = atPoint om q'

/-- `WT` is a smooth triple on `Y` which equals the Taub–NUT triple `W^TN` of AH4 (`AHEndModel.WTN`) in the end
coordinates beyond `|z|² = 2R₁`. -/
def IsTNTriple (AH : AtiyahHitchinData) (WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 2) : Prop :=
  (∀ i, TauCeti.IsSmoothForm 𝓘(ℝ, E4) ∞ (WT i)) ∧
  ∀ i z, 2 * AH.R₁ < sqNorm z → ∀ a b : Fin 4,
    WT i (AH.endMap z) ![mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis a),
      mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis b)] = WTN i z (basis a) (basis b)

/-- `φ_prod^TN = λ¹²³ + Σᵢλⁱ∧g_s²Wᵢ^TN` on the core cover. -/
noncomputable def phiProdTN (P : Params) (AH : AtiyahHitchinData)
    (WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 2) :
    TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3 := fun q ↦
  (w12 (lam P AH 0 q) (w11 (lam P AH 1 q) (lam P AH 2 q)) +
    ∑ i : Fin 3, w12 (lam P AH i q) (P.gs ^ 2 • yForm AH P (WT i) q) : Alt 3)

/-- `φ_core^TN = φ_prod^TN + m̃φ₁ + a_Fλ¹²³` (with the concrete `φ₁ = phi1`). -/
noncomputable def phiCoreTN (WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) I.AH.Y ℝ 2) (F : Fam) :
    TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3 := fun q ↦
  (atPoint (phiProdTN I.P I.AH WT) q + Scales.mt I.P • atPoint (phi1 I.AH I.P) q +
    aCore I F q • w12 (lam I.P I.AH 0 q) (w11 (lam I.P I.AH 1 q) (lam I.P I.AH 2 q)) : Alt 3)

/-- **Proved (helpers in `ShellSplitAux2.lean`; uses the lemma `bt_hF_smooth` for the smoothness of `φ_add`).** For every family `F` there is a smooth
`coreGroup`-invariant 3-form `ω` on the core cover equal to `ν_F^*φ_add` on `{g_s r_Y ≥ r_c/2}`.
Proof plan: on `{R < g_s r_Y}` local lifts exist (`NearPlaneData'.nu_lift`: `ν F (n, endMap z) = [lift F (n, z)]`,
with a local inverse of `endMap`, `endMap_localDiffeo`); two lifts at a point differ by a deck element of `Π̂`
(`NearPlaneData.ν_injective`-type field; locally constant), and `φ_add` is `Π̂`-invariant (`hF_invariant`,
`kTh_invariant`/`kE_invariant`), so the pull-backs agree; multiply by a cut-off in `g_s r_Y` equal to `1` on
`[r_c/2, ∞)` and `0` near `R` to get a global smooth form; invariance from `ν_invariant`.
Stated for members of a family: `Π̂`-invariance of `φ_add` needs
`L₂ = L₃` (`hF_invariant`, `hI.L2_eq_L3`) and its smoothness the family's radii (`FamilyScales`). -/
theorem exists_phiAddCore {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hF : ∀ N, HasPaperCurvature (Is N)) (N : ℕ) (F : Fam) :
    ∃ om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover (Is N).P (Is N).AH) ℝ 3,
      TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ om ∧
      (∀ (g : coreGroup) (q : CoreCover (Is N).P (Is N).AH),
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q') om) q =
          atPoint om q) ∧
      LiftsPhiAdd (Is N) F (Scales.rc (Is N).P / 2) om := by
  set I := Is N with hIdef
  have h23 : I.P.L2 = I.P.L3 := hI.L2_eq_L3 N
  have hφinv := phiAdd_pihat_inv I h23
  have hφs : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiAdd I) := phiAdd_smooth hI N
  have hR1 : I.P.gs * I.AH.R₁ < I.P.R := I.hR
  have hRrc : I.P.R < Scales.rc I.P / 2 := by
    have := I.P.R_lt_LT; unfold Scales.rc; linarith
  set a : ℝ := I.P.R + (Scales.rc I.P / 2 - I.P.R) / 3 with ha
  set b : ℝ := I.P.R + 2 * (Scales.rc I.P / 2 - I.P.R) / 3 with hb
  have hab : a < b := by rw [ha, hb]; linarith
  have haR : I.P.gs * I.AH.R₁ < a := by rw [ha]; linarith
  have hbrc : b < Scales.rc I.P / 2 := by rw [hb]; linarith
  have hRa : I.P.R < a := by rw [ha]; linarith
  have hψ := cutPsi_smooth I.P I.AH hab haR
  have hpi : Continuous (fun q : CoreCover I.P I.AH ↦ I.AH.r q.1.2) :=
    I.AH.r_continuous.comp (continuous_snd.comp continuous_subtypeVal)
  set lv : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3 :=
    fun y ↦ liftVal I F (phiAdd I) y with hlv
  set om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3 :=
    fun q ↦ cutPsi I.P I.AH a b q • lv q with hom
  refine ⟨om, ?_, ?_, ?_⟩
  · -- smoothness
    rw [TauCeti.isSmoothForm_def]
    intro q
    by_cases hq : I.P.R < I.P.gs * I.AH.r q.1.2
    · obtain ⟨p, hp⟩ := Quotient.exists_rep (I.N.ν F q)
      obtain ⟨ℓ, hgl, hℓq⟩ := lift_exists I F q hq p hp.symm
      obtain ⟨U, hU, hqU, hsub, hl, hν'⟩ := hgl
      have hℓc : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ q := hl.contMDiffAt (hU.mem_nhds hqU)
      have hsec : ContMDiffAt 𝓘(ℝ, E7) (𝓘(ℝ, E7).prod 𝓘(ℝ, E7 [⋀^Fin 3]→L[ℝ] ℝ)) ∞
          (fun y ↦ Bundle.TotalSpace.mk' (E7 [⋀^Fin 3]→L[ℝ] ℝ) y
            (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ (phiAdd I) y)) q :=
        ContMDiffAt.mpullback_form ((TauCeti.isSmoothForm_def ∞ _).mp hφs (ℓ q)) hℓc (by simp)
      have hsec2 : ContMDiffAt 𝓘(ℝ, E7) (𝓘(ℝ, E7).prod 𝓘(ℝ, E7 [⋀^Fin 3]→L[ℝ] ℝ)) ∞
          (fun y ↦ Bundle.TotalSpace.mk' (E7 [⋀^Fin 3]→L[ℝ] ℝ) y (lv y)) q := by
        refine hsec.congr_of_eventuallyEq ?_
        filter_upwards [hU.mem_nhds hqU] with y hy
        exact congrArg (Bundle.TotalSpace.mk' (E7 [⋀^Fin 3]→L[ℝ] ℝ) y)
          (liftVal_eq I F hφinv ⟨U, hU, hy, hsub, hl, hν'⟩)
      exact (hψ q).smul_section hsec2
    · have hz := (TauCeti.isSmoothForm_def ∞ _).mp (TauCeti.IsSmoothForm.zero (I := 𝓘(ℝ, E7))
        (M := CoreCover I.P I.AH) (F := ℝ) (k := 3) ∞) q
      refine hz.congr_of_eventuallyEq ?_
      have hopen : IsOpen {q' : CoreCover I.P I.AH | I.P.gs * I.AH.r q'.1.2 < a} :=
        isOpen_lt (continuous_const.mul hpi) continuous_const
      have hq' : q ∈ {q' : CoreCover I.P I.AH | I.P.gs * I.AH.r q'.1.2 < a} := by
        show I.P.gs * I.AH.r q.1.2 < a
        linarith [not_lt.mp hq]
      filter_upwards [hopen.mem_nhds hq'] with y hy
      have h0 : om y = 0 := by
        rw [hom]
        show cutPsi I.P I.AH a b y • lv y = 0
        rw [cutPsi_zero hab (le_of_lt hy), zero_smul]
      exact congrArg (Bundle.TotalSpace.mk' (E7 [⋀^Fin 3]→L[ℝ] ℝ) y) h0
  · -- invariance
    intro g q
    have hT : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun q' : CoreCover I.P I.AH ↦ g • q') :=
      contMDiff_const_smul (I := 𝓘(ℝ, E7)) (n := ∞) g
    have hrT : ∀ y : CoreCover I.P I.AH, I.AH.r (g • y).1.2 = I.AH.r y.1.2 := by
      intro y; rw [coe_smul_coreCover]; simp only; exact I.AH.r_rot _ _
    have key : ∀ x : CoreCover I.P I.AH,
        TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q')
          lv x = liftVal I F (phiAdd I) x := by
      intro x
      by_cases hx : I.P.R < I.P.gs * I.AH.r x.1.2
      · have hTx : I.P.R < I.P.gs * I.AH.r (g • x).1.2 := by rw [hrT]; exact hx
        obtain ⟨p, hp⟩ := Quotient.exists_rep (I.N.ν F (g • x))
        obtain ⟨ℓ', hgl', hℓ'q⟩ := lift_exists I F (g • x) hTx p hp.symm
        obtain ⟨U, hU, hqU, hsub, hl, hν'⟩ := hgl'
        have hgl : GoodLift I F x (fun y ↦ ℓ' (g • y)) :=
          ⟨(fun q' : CoreCover I.P I.AH ↦ g • q') ⁻¹' U, hU.preimage hT.continuous, hqU,
            fun y hy ↦ by have := hsub hy; simp only [Set.mem_setOf_eq] at this ⊢; rwa [hrT] at this,
            hl.comp hT.contMDiffOn (fun y hy ↦ hy),
            fun y hy ↦ by rw [← I.N.ν_invariant F g y]; exact hν' _ hy⟩
        have e1 := liftVal_eq I F hφinv hgl
        have e2 := liftVal_eq I F hφinv ⟨U, hU, hqU, hsub, hl, hν'⟩
        have hd1 : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') x :=
          hT.mdifferentiable (by simp) x
        have hd2 : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ' (g • x) :=
          (hl.contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
        exact (TauCeti.mpullback_apply_congr e2).trans
          ((TauCeti.mpullback_comp_at hd1 hd2 _).symm.trans e1.symm)
      · have h0 : liftVal I F (phiAdd I) x = 0 := dif_neg hx
        have h0' : liftVal I F (phiAdd I) (g • x) = 0 := dif_neg (by rw [hrT]; exact hx)
        have : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') lv x =
            TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q')
              (0 : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3) x :=
          TauCeti.mpullback_apply_congr h0'
        rw [this, TauCeti.mpullback_zero]
        exact h0.symm
    show TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') om q = om q
    rw [hom, TauCeti.mpullback_fun_smul]
    show cutPsi I.P I.AH a b (g • q) • TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') lv q =
      cutPsi I.P I.AH a b q • liftVal I F (phiAdd I) q
    rw [cutPsi_inv, key q]
    rfl
  · -- lifts
    intro q p hq hν
    have hqR : I.P.R < I.P.gs * I.AH.r q.1.2 := by linarith
    obtain ⟨ℓ, hgl, hℓq⟩ := lift_exists I F q hqR p hν
    obtain ⟨U, hU, hqU, hsub, hl, hν'⟩ := hgl
    have hVopen : IsOpen {q' : CoreCover I.P I.AH | b < I.P.gs * I.AH.r q'.1.2} :=
      isOpen_lt continuous_const (continuous_const.mul hpi)
    have hqV : q ∈ {q' : CoreCover I.P I.AH | b < I.P.gs * I.AH.r q'.1.2} := by
      show b < I.P.gs * I.AH.r q.1.2
      linarith
    refine ⟨U ∩ {q' : CoreCover I.P I.AH | b < I.P.gs * I.AH.r q'.1.2}, hU.inter hVopen, ⟨hqU, hqV⟩, ℓ,
      hl.mono Set.inter_subset_left, hℓq, fun q' hq' ↦ hν' q' hq'.1, fun q' hq' ↦ ?_⟩
    show TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ (phiAdd I) q' =
      cutPsi I.P I.AH a b q' • lv q'
    show TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ (phiAdd I) q' =
      cutPsi I.P I.AH a b q' • liftVal I F (phiAdd I) q'
    rw [cutPsi_one hab (le_of_lt hq'.2), one_smul,
      liftVal_eq I F hφinv ⟨U, hU, hq'.1, hsub, hl, hν'⟩]


/-- **Lemma (descent of the Taub–NUT triple).** A triple with `IsTNTriple` exists. Proof: `W^TN` is
invariant under `Q₈ = ⟨i, J⟩` (`theta`, `xh` are `i`-invariant; `J` reverses both `θ` and `x`, see the docstring of
`AHEndModel.Jq`), `endMap` is a local diffeomorphism whose fibres are the `Q₈`-orbits (`endMap_eq_iff`), so
`W^TN` descends to a smooth form on `{r_Y > R₁}`; multiply by a smooth cut-off of `r_Y` (smooth on the end:
`r_endMap`) equal to `1` on `{r_Y ≥ 2R₁}` and `0` on `{r_Y ≤ 3R₁/2}`. -/
theorem exists_WTNY (AH : AtiyahHitchinData) :
    ∃ WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 2, IsTNTriple AH WT := by
  obtain ⟨WT, h1, h2⟩ := ShellWT.exists_WTNY' AH
  exact ⟨WT, h1, h2⟩

/-- The conclusion of `matching_triple`. -/
def MatchingSpec (Is : ℕ → ConstructionInput) : Prop :=
  ∃ (N₀ : ℝ) (K : ℝ → ℝ), ∀ N : ℕ, N₀ ≤ N →
      ∀ WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) (Is N).AH.Y ℝ 2, IsTNTriple (Is N).AH WT →
      CoreChartSmall (Is N) K (Scales.rc (Is N).P / 2) (2 * Scales.rc (Is N).P)
        (fun q ↦ (atPoint (phiProd (Is N).P (Is N).AH) q - atPoint (phiProdTN (Is N).P (Is N).AH WT) q : Alt 3))
        3 (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * Scales.ε (Is N).P)

/-- The conclusion of `exists_extGamma` (`Γ` with three scaled derivatives, plus `dΓ` with
three; a four-derivative bound of the 2-form `Γ` is false chart-universally, see `ShellData.dΓ_small`). -/
def ExtGammaSpec (Is : ℕ → ConstructionInput) : Prop :=
  ∃ (C N₀ : ℝ) (K : ℝ → ℝ), ∀ N : ℕ, N₀ ≤ N →
      ∀ WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) (Is N).AH.Y ℝ 2, IsTNTriple (Is N).AH WT →
      ∀ (F : Fam) (om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover (Is N).P (Is N).AH) ℝ 3),
      LiftsPhiAdd (Is N) F (Scales.rc (Is N).P / 2) om →
      ∃ Γ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover (Is N).P (Is N).AH) ℝ 2,
        TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ Γ ∧
        (∀ (g : coreGroup) (q : CoreCover (Is N).P (Is N).AH),
          atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7)
            (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q') Γ) q = atPoint Γ q) ∧
        CoreChartSmall (Is N) K (Scales.rc (Is N).P / 2) (2 * Scales.rc (Is N).P) Γ 3
          (Scales.rc (Is N).P * (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))) ∧
        CoreChartSmall (Is N) K (Scales.rc (Is N).P / 2) (2 * Scales.rc (Is N).P)
          (fun q ↦ atPoint (k := 3) (TauCeti.mextDeriv Γ) q) 3
          (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) ∧
        CoreChartSmall (Is N) K (Scales.rc (Is N).P / 2) (2 * Scales.rc (Is N).P)
          (fun q ↦ (atPoint om q - atPoint (phiCoreTN (Is N) WT F) q -
            atPoint (k := 3) (TauCeti.mextDeriv Γ) q : Alt 3)) 3
          (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P *
            (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)))

/-- The conclusion of `phi1_small`. -/
def Phi1SmallSpec (Is : ℕ → ConstructionInput) : Prop :=
  ∃ (C : ℝ) (K : ℝ → ℝ), ∀ N : ℕ,
      CoreChartSmall (Is N) K 0 (2 * Scales.rc (Is N).P)
        (fun q ↦ (Scales.mt (Is N).P • atPoint (phi1 (Is N).AH (Is N).P) q : Alt 3)) 3
        (C * Scales.ε (Is N).P)

/-- The conclusion of `aCore_small`. -/
def ACoreSmallSpec (Is : ℕ → ConstructionInput) : Prop :=
  ∃ (C : ℝ) (K : ℝ → ℝ), ∀ N : ℕ, ∀ F : Fam,
      CoreChartSmall (Is N) K 0 (2 * Scales.rc (Is N).P)
        (fun q ↦ (aCore (Is N) F q • w12 (lam (Is N).P (Is N).AH 0 q)
          (w11 (lam (Is N).P (Is N).AH 1 q) (lam (Is N).P (Is N).AH 2 q)) : Alt 3)) 3
        (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))

/-- `φ_prod` as a combination of wedges of rough forms (`LamC`, `YFC`). -/
theorem phiProd_eq_rough (P : Params) (AH : AtiyahHitchinData) :
    phiProd P AH = (TauCeti.RoughForm.wedge (LamC P AH 0) (TauCeti.RoughForm.wedge (LamC P AH 1) (LamC P AH 2)) :
        TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3) +
      ∑ i : Fin 3, (P.gs ^ 2) • (TauCeti.RoughForm.wedge (LamC P AH i) (YFC P AH (AH.W i).val) :
        TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3) := by
  funext q
  simp only [phiProd, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Wc, w12]
  exact ContinuousAlternatingMap.wedge_smul_right _ _ _

/-- `φ_prod` is a smooth form (`lamN` smooth, the projections smooth, `AH.W` smooth; wedges and
sums of smooth forms). -/
theorem phiProd_smooth (P : Params) (AH : AtiyahHitchinData) :
    TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiProd P AH) := by
  rw [phiProd_eq_rough]
  refine ((cc_lamC_smooth P AH 0).wedge ((cc_lamC_smooth P AH 1).wedge (cc_lamC_smooth P AH 2))).add ?_
  exact TauCeti.IsSmoothForm.sum _ _ (fun i _ ↦
    ((cc_lamC_smooth P AH i).wedge (cc_yfc_smooth P AH (AH.W i).isSmoothForm)).smul _)

/-- `q ↦ g • q` is differentiable. -/
theorem coreGroup_mdiff (P : Params) (AH : AtiyahHitchinData) (g : coreGroup) :
    MDifferentiable 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover P AH ↦ g • q') :=
  ((contMDiff_const_smul (I := 𝓘(ℝ, E7)) (n := ∞) g :
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun q' : CoreCover P AH ↦ g • q'))).mdifferentiable (by simp)

/-- `g^*λⁱ = hᵢᵢλⁱ` as rough forms (from `lam_coreGroup`). -/
theorem lamC_pull (P : Params) (AH : AtiyahHitchinData) (g : coreGroup) (i : Fin 3) :
    TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover P AH ↦ g • q') (LamC P AH i) =
      rhoMat g.1 i i • LamC P AH i := by
  funext q
  exact lam_coreGroup AH P g i q

/-- `g^*(Wᵢ pulled back to the core cover) = hᵢᵢ·(same)` (from `W_rot`, `rho g` diagonal). -/
theorem yfcW_pull (P : Params) (AH : AtiyahHitchinData) (g : coreGroup) (i : Fin 3) :
    TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover P AH ↦ g • q') (YFC P AH (AH.W i).val) =
      rhoMat g.1 i i • YFC P AH (AH.W i).val := by
  have h2 := (cc_contMDiff_pi2 P AH).mdifferentiable (by simp)
  have hr := (AH.rot_smooth (rho g)).mdifferentiable (by simp)
  unfold YFC
  rw [← TauCeti.mpullback_comp (coreGroup_mdiff P AH g) h2]
  have : (fun q : CoreCover P AH ↦ q.1.2) ∘ (fun q' : CoreCover P AH ↦ g • q') =
      (AH.rot (rho g)) ∘ (fun q : CoreCover P AH ↦ q.1.2) := rfl
  rw [this, TauCeti.mpullback_comp h2 hr]
  have hW := congrArg Subtype.val (AH.W_rot (rho g) i)
  rw [TauCeti.SmoothForm.coe_mpullback] at hW
  rw [hW]
  have hs : (∑ l, ((rho g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) i l • AH.W l) =
      rhoMat g.1 i i • AH.W i := by
    rw [Finset.sum_eq_single i]
    · rfl
    · intro l _ hl
      have : ((rho g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) i l = 0 :=
        Matrix.diagonal_apply_ne _ (Ne.symm hl)
      rw [this, zero_smul]
    · simp
  rw [hs, SetLike.val_smul, TauCeti.mpullback_smul]

/-- The signs `hᵢᵢ` of `rho g` square to `1` and have product `1`. -/
theorem rhoMat_signs (g : coreGroup) :
    (∀ i, rhoMat g.1 i i * rhoMat g.1 i i = 1) ∧
      rhoMat g.1 0 0 * rhoMat g.1 1 1 * rhoMat g.1 2 2 = 1 := by
  rcases Pi_signs g.2.1 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
  · refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [rhoMat, a, b, c]
    · simp [rhoMat, a, b, c]

/-- **Proved (uses the lemma `lam_coreGroup`).** `φ_prod` is `coreGroup`-invariant: `lam_coreGroup` (`g^*λⁱ = hᵢᵢλⁱ`), `AH.W_rot`
(`(rot h)^*Wᵢ = hᵢᵢWᵢ` for the diagonal `h = rho g`), `h₀₀h₁₁h₂₂ = 1`. -/
theorem phiProd_inv (P : Params) (AH : AtiyahHitchinData) (g : coreGroup) (q : CoreCover P AH) :
    atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover P AH ↦ g • q') (phiProd P AH)) q =
      atPoint (phiProd P AH) q := by
  obtain ⟨hsq, hpr⟩ := rhoMat_signs g
  have key : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover P AH ↦ g • q') (phiProd P AH) =
      phiProd P AH := by
    rw [phiProd_eq_rough, TauCeti.mpullback_add, TauCeti.mpullback_sum, TauCeti.mpullback_wedge,
      TauCeti.mpullback_wedge, lamC_pull, lamC_pull, lamC_pull]
    simp only [TauCeti.mpullback_smul, TauCeti.mpullback_wedge, lamC_pull, yfcW_pull,
      TauCeti.RoughForm.wedge_smul_left, TauCeti.RoughForm.wedge_smul_right, smul_smul]
    congr 1
    · rw [show rhoMat g.1 2 2 * rhoMat g.1 1 1 * rhoMat g.1 0 0 = (1:ℝ) by linear_combination hpr, one_smul]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show rhoMat g.1 i i * rhoMat g.1 i i = (1:ℝ) from hsq i, mul_one]
  exact congrFun key q

/-- **Lemma (the potentials lemma, smoothness at the plane of `F`).** For members of a family, `a_F` is a
smooth function of `n`, including on the base plane of `F` (it is `Σ_{F' ≠ F} h_{F'}` there, and the planes of the
other families stay at distance `≳ L_T`; `bt_hF_smooth` only covers points off all planes). -/
theorem aCore_smooth {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (N : ℕ) (F : Fam) :
    ContDiff ℝ ∞ (fun n : E3 ↦ cF (Is N).P F (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩)) :=
  -- `BulkTorsion.cF_base_smooth` (`ACoreSmoothAux`).
  BulkTorsion.cF_base_smooth (Is N).P (hI.L2_eq_L3 N) F

/-- `Φ_F` conjugates `Π̂` into itself (direction `Φ g Φ⁻¹`; `fa_conj_mem` is the other). -/
theorem phiConj_mem (F : Fam) {g : Equiv.Perm H} (hg : g ∈ Pihat) : Phi F * g * (Phi F)⁻¹ ∈ Pihat := by
  cases F with
  | F0 => simpa [Phi] using hg
  | F3 => exact ((Phi3_normalises).2.2 g hg).1
  | F1 => exact ((Phi1_normalises).2.2 g hg).1
  | F2 => exact ((Phi2_normalises).2.2 g hg).1

/-- `c_F` is `Π̂`-invariant (`hF_invariant`, needs `L₂ = L₃`). -/
theorem cF_invariant (P : Params) (h23 : P.L2 = P.L3) (F : Fam) {g : Equiv.Perm H} (hg : g ∈ Pihat) (y : H) :
    cF P F (g y) = cF P F y := by
  unfold cF
  rw [Finset.sum_congr rfl fun F' _ ↦ hF_invariant P h23 F' hg y]

/-- `a_F` is `coreGroup`-invariant: `g` maps the base point `Φ_F(n, 0)` to `Φ_F(coreN g n, 0)`
up to an element of `Π̂` (`nPoint_apply`, conjugation by `Φ_F`), and `c_F` is `Π̂`-invariant (`hF_invariant`,
needs `L₂ = L₃`). (`λ¹²³` is invariant by `lam_coreGroup`, `h₀₀h₁₁h₂₂ = 1`.) -/
theorem aCore_inv {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (N : ℕ) (F : Fam) (g : coreGroup)
    (q : CoreCover (Is N).P (Is N).AH) : aCore (Is N) F (g • q) = aCore (Is N) F q := by
  have hn : ∀ n : E3, (⟨n 0, n 1, n 2, 0, 0, 0⟩ : H) = nPoint n := by
    intro n; simp [nPoint, prodChart]
  unfold aCore
  rw [coe_smul_coreCover]
  simp only
  rw [hn, hn, ← nPoint_apply g.2]
  have hg : g.1 ∈ Pihat := Pi_le_Pihat g.2.1
  have := cF_invariant (Is N).P (hI.L2_eq_L3 N) F (phiConj_mem F hg) (Phi F (nPoint q.1.1))
  simpa [Equiv.Perm.mul_apply] using this

/-! ### Helpers of `shellData_of_pieces` (cut-off `ψ(g_s r_Y)`, `ε` thresholds, smoothness and invariance of `φ_core`, `D`) -/

theorem ss_cutoff_contDiff : ContDiff ℝ ∞ cutoff := by
  unfold cutoff
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

/-- The cut-off `ψ(g_s r_Y)` of the shell data. -/
noncomputable def shellPsi (P : Params) (AH : AtiyahHitchinData) (q : CoreCover P AH) : ℝ :=
  1 - cutoff (4 * (P.gs * AH.r q.1.2) / Scales.rc P - 1)

theorem shellPsi_smooth (P : Params) (AH : AtiyahHitchinData) (hrc : 0 < Scales.rc P)
    (hR : P.gs * AH.R₁ < Scales.rc P / 2) :
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ (shellPsi P AH) := by
  have hpi : Continuous (fun q : CoreCover P AH ↦ AH.r q.1.2) :=
    AH.r_continuous.comp (continuous_snd.comp continuous_subtypeVal)
  intro q
  by_cases h : AH.R₁ < AH.r q.1.2
  · have hr : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ (fun q : CoreCover P AH ↦ AH.r q.1.2) q := by
      have h1 : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) ∞ AH.r (q.1.2) :=
        (AHEndFacts.r_smooth_of_end AH).contMDiffAt
          (IsOpen.mem_nhds (isOpen_lt continuous_const AH.r_continuous) h)
      exact h1.comp q ((cc_contMDiff_pi2 P AH) q)
    have hg : ContDiff ℝ ∞ (fun t : ℝ ↦ 1 - cutoff (4 * (P.gs * t) / Scales.rc P - 1)) := by
      refine contDiff_const.sub (ss_cutoff_contDiff.comp ?_)
      exact (((contDiff_const.mul (contDiff_const.mul contDiff_id)).div_const _).sub contDiff_const)
    exact (hg.contMDiff.contMDiffAt).comp q hr
  · push Not at h
    have hev : ∀ᶠ q' in nhds q, shellPsi P AH q' = 0 := by
      have hopen : IsOpen {q' : CoreCover P AH | P.gs * AH.r q'.1.2 < Scales.rc P / 2} :=
        isOpen_lt (continuous_const.mul hpi) continuous_const
      have hq : q ∈ {q' : CoreCover P AH | P.gs * AH.r q'.1.2 < Scales.rc P / 2} := by
        show P.gs * AH.r q.1.2 < Scales.rc P / 2
        have : 0 < P.gs := P.gs_pos
        nlinarith
      filter_upwards [hopen.mem_nhds hq] with q' hq'
      unfold shellPsi
      have hc : cutoff (4 * (P.gs * AH.r q'.1.2) / Scales.rc P - 1) = 1 := by
        refine (fcC_cutoff_props.2.1 _ ?_)
        have : P.gs * AH.r q'.1.2 < Scales.rc P / 2 := hq'
        rw [sub_le_iff_le_add, div_le_iff₀ hrc]
        linarith
      rw [hc]; ring
    exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev

/-- `ε ≤ 1/3` and `ε ≤ δ` for large members of the family. -/
theorem ss_eps_le {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → 0 < Scales.ε (Is N).P ∧ Scales.ε (Is N).P ≤ 1 / 3 ∧ Scales.ε (Is N).P ≤ δ := by
  obtain ⟨N₁, h⟩ := famV_rel hI
  set η : ℝ := min (1 / 3) δ with hη
  have hηpos : 0 < η := by positivity
  have hpi := Real.pi_pos
  refine ⟨3 / (2 * Real.pi * η) + 1, fun N hN ↦ ?_⟩
  obtain ⟨hK, -, hsq, hgs, -⟩ := h N
  have hKr : (0 : ℝ) < ((N + N₁ : ℕ) : ℝ) := by exact_mod_cast hK
  have hNK : (N : ℝ) ≤ ((N + N₁ : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg N₁ : (0 : ℝ) ≤ N₁)]
  have he : Scales.ε (Is N).P = 3 / (2 * Real.pi * ((N + N₁ : ℕ) : ℝ)) := by
    unfold Scales.ε
    rw [hgs, hsq]
    field_simp
  have hεpos : 0 < Scales.ε (Is N).P := by rw [he]; positivity
  have hεlt : Scales.ε (Is N).P < η := by
    rw [he, div_lt_iff₀ (by positivity)]
    have h1 : 3 / (2 * Real.pi * η) < ((N + N₁ : ℕ) : ℝ) := by linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    nlinarith
  exact ⟨hεpos, (hεlt.trans_le (min_le_left _ _)).le, (hεlt.trans_le (min_le_right _ _)).le⟩

/-- `log(1/ε) ≥ 1` for `0 < ε ≤ 1/3`. -/
theorem ss_log_ge_one {e : ℝ} (h0 : 0 < e) (h3 : e ≤ 1 / 3) : 1 ≤ Real.log (1 / e) := by
  have h1 : (3 : ℝ) ≤ 1 / e := by
    rw [le_div_iff₀ h0]; linarith
  have h2 : Real.log 3 ≤ Real.log (1 / e) := Real.log_le_log (by norm_num) h1
  have h3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  linarith

theorem ss_one {x t c u E : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (huE : u ≤ E) (hc : |c| ≤ C) :
    max (x * (t * (c * u))) 0 ≤ |x| * (t * (C * E)) := by
  have hC : 0 ≤ C := (abs_nonneg c).trans hc
  have hE : 0 ≤ E := hu.trans huE
  refine max_le ?_ (by positivity)
  calc x * (t * (c * u)) ≤ |x * (t * (c * u))| := le_abs_self _
    _ = |x| * (t * (|c| * u)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg hu]
    _ ≤ |x| * (t * (C * E)) := by gcongr

theorem ss_comb2 {x₁ x₂ c₁ c₂ C K t u₁ u₂ E : ℝ} (ht : 0 ≤ t) (hu₁ : 0 ≤ u₁) (hu₁E : u₁ ≤ E)
    (hu₂ : 0 ≤ u₂) (hu₂E : u₂ ≤ E) (hc₁ : |c₁| ≤ C) (hc₂ : |c₂| ≤ C) (hx : |x₁| + |x₂| ≤ K) :
    max (x₁ * (t * (c₁ * u₁))) 0 + max (x₂ * (t * (c₂ * u₂))) 0 ≤ K * (t * (C * E)) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans hc₁
  have hE : 0 ≤ E := hu₁.trans hu₁E
  have a1 := ss_one (x := x₁) ht hu₁ hu₁E hc₁
  have a2 := ss_one (x := x₂) ht hu₂ hu₂E hc₂
  have : 0 ≤ t * (C * E) := by positivity
  nlinarith

/-- `ψ(g_s r_Y)` is invariant under `coreGroup`. -/
theorem shellPsi_inv {P : Params} {AH : AtiyahHitchinData} (g : coreGroup) (q : CoreCover P AH) :
    shellPsi P AH (g • q) = shellPsi P AH q := by
  unfold shellPsi
  rw [coe_smul_coreCover]
  simp only
  rw [AH.r_rot]


/-- `λ¹²³` on the core cover. -/
noncomputable def lam123 (P : Params) (AH : AtiyahHitchinData) : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3 :=
  TauCeti.RoughForm.wedge (LamC P AH 0) (TauCeti.RoughForm.wedge (LamC P AH 1) (LamC P AH 2))

theorem lam123_smooth (P : Params) (AH : AtiyahHitchinData) : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (lam123 P AH) :=
  (cc_lamC_smooth P AH 0).wedge ((cc_lamC_smooth P AH 1).wedge (cc_lamC_smooth P AH 2))

theorem lam123_pull (P : Params) (AH : AtiyahHitchinData) (g : coreGroup) :
    TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover P AH ↦ g • q') (lam123 P AH) = lam123 P AH := by
  obtain ⟨-, hpr⟩ := rhoMat_signs g
  unfold lam123
  rw [TauCeti.mpullback_wedge, TauCeti.mpullback_wedge, lamC_pull, lamC_pull, lamC_pull]
  simp only [TauCeti.RoughForm.wedge_smul_left, TauCeti.RoughForm.wedge_smul_right, smul_smul]
  rw [show rhoMat g.1 2 2 * rhoMat g.1 1 1 * rhoMat g.1 0 0 = (1:ℝ) by linear_combination hpr, one_smul]

theorem phiCore_eq (I : ConstructionInput) (φ₁ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3) (F : Fam) :
    phiCore I φ₁ F = phiProd I.P I.AH + Scales.mt I.P • φ₁ + (fun q ↦ aCore I F q • lam123 I.P I.AH q) := rfl

theorem aCore_smooth_mfd (I : ConstructionInput) (F : Fam)
    (h9 : ContDiff ℝ ∞ (fun n : E3 ↦ cF I.P F (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩))) :
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ (aCore I F) := by
  have h1 : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun n : E3 ↦ cF I.P F (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩)) :=
    h9.contMDiff
  have h2 := h1.comp (cc_contMDiff_pi1 I.P I.AH)
  exact h2.sub contMDiff_const

theorem phiCore_smooth (I : ConstructionInput) (F : Fam)
    (φ₁ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3) (h1 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φ₁)
    (h7 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiProd I.P I.AH))
    (h9 : ContDiff ℝ ∞ (fun n : E3 ↦ cF I.P F (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩))) :
    TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiCore I φ₁ F) := by
  rw [phiCore_eq]
  exact (h7.add (h1.smul _)).add ((lam123_smooth I.P I.AH).fun_smul (aCore_smooth_mfd I F h9))

theorem phiCore_inv (I : ConstructionInput) (F : Fam)
    (φ₁ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3)
    (h1 : ∀ (g : coreGroup) (q : CoreCover I.P I.AH),
      atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') φ₁) q = atPoint φ₁ q)
    (h8 : ∀ (g : coreGroup) (q : CoreCover I.P I.AH),
      atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') (phiProd I.P I.AH)) q =
        atPoint (phiProd I.P I.AH) q)
    (h10 : ∀ (g : coreGroup) (q : CoreCover I.P I.AH), aCore I F (g • q) = aCore I F q) (g : coreGroup) :
    TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') (phiCore I φ₁ F) = phiCore I φ₁ F := by
  rw [phiCore_eq, TauCeti.mpullback_add, TauCeti.mpullback_add, TauCeti.mpullback_smul,
    TauCeti.mpullback_fun_smul, lam123_pull]
  funext q
  have a := h8 g q
  have b := h1 g q
  have c := h10 g q
  simp only [Pi.add_apply, Pi.smul_apply]
  have a' : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') (phiProd I.P I.AH) q =
    phiProd I.P I.AH q := a
  have b' : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') φ₁ q = φ₁ q := b
  rw [a', b', c]


/-- `X = ω − φ_core − dΓ`. -/
noncomputable def shellX (I : ConstructionInput) (φ₁ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3) (F : Fam)
    (om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3)
    (Γ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 2) :
    TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3 :=
  om - phiCore I φ₁ F - TauCeti.mextDeriv Γ

/-- `D = ψ(g_s r_Y)·X`. -/
noncomputable def shellD (I : ConstructionInput) (φ₁ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3) (F : Fam)
    (om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3)
    (Γ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 2) :
    TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3 :=
  fun q ↦ shellPsi I.P I.AH q • shellX I φ₁ F om Γ q

theorem shellX_smooth (I : ConstructionInput) (φ₁ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3) (F : Fam)
    (om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3)
    (Γ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 2)
    (hom : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ om) (hc : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiCore I φ₁ F))
    (hΓ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ Γ) :
    TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (shellX I φ₁ F om Γ) := by
  unfold shellX
  have hd : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (TauCeti.mextDeriv Γ) :=
    TauCeti.isSmoothForm_mextDeriv (p := ∞) hΓ (by simp)
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact (hom.add hc.neg).add hd.neg

theorem shellD_smooth (I : ConstructionInput) (φ₁ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3) (F : Fam)
    (om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3)
    (Γ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 2)
    (hψ : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ (shellPsi I.P I.AH))
    (hX : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (shellX I φ₁ F om Γ)) :
    TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (shellD I φ₁ F om Γ) :=
  hX.fun_smul hψ

theorem shellD_inv (I : ConstructionInput) (φ₁ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3) (F : Fam)
    (om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3)
    (Γ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 2) (g : coreGroup)
    (hΓs : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ Γ)
    (hom : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') om = om)
    (hc : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') (phiCore I φ₁ F) = phiCore I φ₁ F)
    (hΓ : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') Γ = Γ) :
    TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') (shellD I φ₁ F om Γ) =
      shellD I φ₁ F om Γ := by
  have hT : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun q' : CoreCover I.P I.AH ↦ g • q') :=
    contMDiff_const_smul (I := 𝓘(ℝ, E7)) (n := ∞) g
  have hdΓ : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') (TauCeti.mextDeriv Γ) =
      TauCeti.mextDeriv Γ := by
    rw [TauCeti.mpullback_mextDeriv (hT.of_le (by simp))
      ((TauCeti.isSmoothBundleForm_def 1 Γ).mpr (hΓs.of_le (by simp)).contMDiff), hΓ]
  have hX : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') (shellX I φ₁ F om Γ) =
      shellX I φ₁ F om Γ := by
    unfold shellX
    rw [TauCeti.mpullback_sub, TauCeti.mpullback_sub, hom, hc, hdΓ]
  unfold shellD
  rw [TauCeti.mpullback_fun_smul, hX]
  funext q
  rw [shellPsi_inv]


theorem phiProdTN_eq_rough (P : Params) (AH : AtiyahHitchinData)
    (WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 2) :
    phiProdTN P AH WT = lam123 P AH +
      ∑ i : Fin 3, (P.gs ^ 2) • (TauCeti.RoughForm.wedge (LamC P AH i) (YFC P AH (WT i)) :
        TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3) := by
  funext q
  simp only [phiProdTN, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [w12]
  exact ContinuousAlternatingMap.wedge_smul_right _ _ _

theorem phiProdTN_smooth (P : Params) (AH : AtiyahHitchinData)
    (WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 2) (hWT : ∀ i, TauCeti.IsSmoothForm 𝓘(ℝ, E4) ∞ (WT i)) :
    TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiProdTN P AH WT) := by
  rw [phiProdTN_eq_rough]
  refine (lam123_smooth P AH).add ?_
  exact TauCeti.IsSmoothForm.sum _ _ (fun i _ ↦
    ((cc_lamC_smooth P AH i).wedge (cc_yfc_smooth P AH (hWT i))).smul _)

theorem phiCoreTN_eq (I : ConstructionInput) (WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) I.AH.Y ℝ 2) (F : Fam) :
    phiCoreTN I WT F = phiProdTN I.P I.AH WT + Scales.mt I.P • phi1 I.AH I.P +
      (fun q ↦ aCore I F q • lam123 I.P I.AH q) := rfl

theorem phiCoreTN_smooth (I : ConstructionInput) (WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) I.AH.Y ℝ 2)
    (hWT : ∀ i, TauCeti.IsSmoothForm 𝓘(ℝ, E4) ∞ (WT i)) (F : Fam)
    (h1 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phi1 I.AH I.P))
    (h9 : ContDiff ℝ ∞ (fun n : E3 ↦ cF I.P F (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩))) :
    TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiCoreTN I WT F) := by
  rw [phiCoreTN_eq]
  exact ((phiProdTN_smooth I.P I.AH WT hWT).add (h1.smul _)).add
    ((lam123_smooth I.P I.AH).fun_smul (aCore_smooth_mfd I F h9))

theorem ss_comb2' {x₁ x₂ c₁ c₂ C K t u₁ u₂ E e₁ e₂ e₃ : ℝ} (ht : 0 ≤ t) (hu₁ : 0 ≤ u₁) (hu₁E : u₁ ≤ E)
    (hu₂ : 0 ≤ u₂) (hu₂E : u₂ ≤ E) (hc₁ : |c₁| ≤ C) (hc₂ : |c₂| ≤ C) (hx : |x₁| + |x₂| ≤ K)
    (h₁ : e₁ = t * (c₁ * u₁)) (h₂ : e₂ = t * (c₂ * u₂)) (h₃ : e₃ = t * (C * E)) :
    max (x₁ * e₁) 0 + max (x₂ * e₂) 0 ≤ K * e₃ := by
  subst h₁ h₂ h₃
  exact ss_comb2 ht hu₁ hu₁E hu₂ hu₂E hc₁ hc₂ hx

theorem ss_one' {x c C t u E e₁ e₃ : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (huE : u ≤ E) (hc : |c| ≤ C)
    (hx : |x| ≤ K) (h₁ : e₁ = t * (c * u)) (h₃ : e₃ = t * (C * E)) : x * e₁ ≤ K * e₃ := by
  subst h₁ h₃
  have := ss_one (x := x) ht hu huE hc
  have hC : 0 ≤ C := (abs_nonneg c).trans hc
  have hE : 0 ≤ E := hu.trans huE
  calc x * (t * (c * u)) ≤ max (x * (t * (c * u))) 0 := le_max_left _ _
    _ ≤ |x| * (t * (C * E)) := this
    _ ≤ K * (t * (C * E)) := by gcongr


/-- The pieces (hypotheses = conclusions of the lemmas above) give `ShellData`. Proof plan: `φ₁ := phi1` with
`exists_coreCorrection_inv` (smooth, `φ₁_inv`, `φ₁_eq`); `Γ` from `exists_extGamma` applied to `ω` of
`exists_phiAddCore` and `WT` of `exists_WTNY`; `D := ψ(g_s r_Y)·(ω − phiCore φ₁ F − dΓ)`,
`ψ = 1 − cutoff(4g_s r_Y/r_c − 1)` (`0` on `{g_s r_Y ≤ r_c/2}`, `1` on `{g_s r_Y ≥ 3r_c/4}`); `split` on
`{g_s r_Y ≥ r_c}`: `ψ = 1` and `ω = ν^*φ_add` (`LiftsPhiAdd`); `D_small`: on the shell `D = (ω − φ_core^TN − dΓ) +
(φ_prod^TN − φ_prod)`, `matching_triple` + `exists_extGamma` (`ε ≤ ε log(1/ε)` for `ε ≤ 1/e`);
`core_small` = `phi1_small` + `aCore_small` (`CoreChartSmall` is additive, `K := K₁ + K₂`, using the smoothness `h7`, `h9`); `D_inv` from `h8`, `h10`, `phi1_inv` and the invariance of `ω`, `Γ`; `Γ_small` from
`exists_extGamma` (region `[r_c, 2r_c] ⊆ [r_c/2, 2r_c]`); `err := C'ε log(1/ε)` with `C'` the maximum of the
constants (each bound is monotone in `err` once `ε log(1/ε) ≥ 0`). -/
theorem shellData_of_pieces {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hF : ∀ N, HasPaperCurvature (Is N)) (hY : ∀ N, (Is N).AH = (Is 0).AH)
    (h1 : ∀ N F, ∃ om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover (Is N).P (Is N).AH) ℝ 3,
      TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ om ∧
      (∀ (g : coreGroup) (q : CoreCover (Is N).P (Is N).AH),
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q') om) q =
          atPoint om q) ∧
      LiftsPhiAdd (Is N) F (Scales.rc (Is N).P / 2) om)
    (h2 : ∀ N, ∃ WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) (Is N).AH.Y ℝ 2, IsTNTriple (Is N).AH WT)
    (h3 : MatchingSpec Is) (h4 : ExtGammaSpec Is) (h5 : Phi1SmallSpec Is) (h6 : ACoreSmallSpec Is)
    (h7 : ∀ N, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiProd (Is N).P (Is N).AH))
    (h8 : ∀ N (g : coreGroup) (q : CoreCover (Is N).P (Is N).AH),
      atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q')
        (phiProd (Is N).P (Is N).AH)) q = atPoint (phiProd (Is N).P (Is N).AH) q)
    (h9 : ∀ N F, ContDiff ℝ ∞ (fun n : E3 ↦ cF (Is N).P F (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩)))
    (h10 : ∀ N F (g : coreGroup) (q : CoreCover (Is N).P (Is N).AH), aCore (Is N) F (g • q) = aCore (Is N) F q) :
    ∃ (C N₀ : ℝ) (K : ℝ → ℝ), ∀ N : ℕ, N₀ ≤ N → ∃ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) := by
  obtain ⟨Nm, K3, h3'⟩ := h3
  obtain ⟨C4, N4, K4, h4'⟩ := h4
  obtain ⟨C5, K5, h5'⟩ := h5
  obtain ⟨C6, K6, h6'⟩ := h6
  obtain ⟨Nε, hNε⟩ := ss_eps_le hI (1 / (16 * (|(Is 0).AH.R₁| + 1))) (by positivity)
  refine ⟨1 + |C4| + |C5| + |C6|, max (max Nm N4) Nε, fun A ↦ |K3 A| + |K4 A| + |K5 A| + |K6 A|,
    fun N hN ↦ ?_⟩
  have hNm : Nm ≤ N := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hN
  have hN4 : N4 ≤ N := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hN
  have hNε' : Nε ≤ N := (le_max_right _ _).trans hN
  obtain ⟨he0, he3, heδ⟩ := hNε N hNε'
  have hL := ss_log_ge_one he0 he3
  set P := (Is N).P with hP
  set AH := (Is N).AH with hAH
  set ε := Scales.ε P with hε
  set L := Real.log (1 / ε) with hLdef
  set Cs : ℝ := 1 + |C4| + |C5| + |C6| with hCs
  have hrc : 0 < Scales.rc P := by unfold Scales.rc; exact div_pos P.LT_pos (by norm_num)
  have hgs : P.gs = ε * P.LT := by
    rw [hε]; unfold Scales.ε; field_simp [P.LT_pos.ne']
  have hR1 : AH.R₁ = (Is 0).AH.R₁ := congrArg AtiyahHitchinData.R₁ (hY N)
  have hR : P.gs * AH.R₁ < Scales.rc P / 2 := by
    rw [hR1, hgs]
    unfold Scales.rc
    have hLT := P.LT_pos
    have h1' : ε * (|(Is 0).AH.R₁| + 1) ≤ 1 / 16 := by
      have := mul_le_mul_of_nonneg_right heδ (by positivity : (0:ℝ) ≤ 16 * (|(Is 0).AH.R₁| + 1))
      rw [one_div, inv_mul_cancel₀ (by positivity)] at this
      nlinarith
    have h2' : ε * (Is 0).AH.R₁ ≤ ε * |(Is 0).AH.R₁| := mul_le_mul_of_nonneg_left (le_abs_self _) he0.le
    have h3' : ε * (Is 0).AH.R₁ < 1 / 16 := by nlinarith
    nlinarith
  have hψ := shellPsi_smooth P AH hrc hR
  obtain ⟨Cφ, hCφ⟩ := exists_coreCorrection_inv AH
  obtain ⟨hφs, hφi, hφe, -⟩ := hCφ P
  choose om homs hominv homl using h1 N
  obtain ⟨WT, hWT⟩ := h2 N
  have hΓex := fun F ↦ h4' N hN4 WT hWT F (om F) (homl F)
  choose Γ hΓs hΓi hΓ1 hΓd hΓ2 using hΓex
  have hmatch := h3' N hNm WT hWT
  have hτ : 0 ≤ |Scales.τ₀ P| * Scales.rc P := by positivity
  have hE0 : 0 ≤ ε * L := by positivity
  have hεE : ε ≤ ε * L := by nlinarith
  have hC4 : |C4| ≤ Cs := by rw [hCs]; linarith [abs_nonneg C5, abs_nonneg C6]
  have hC5 : |C5| ≤ Cs := by rw [hCs]; linarith [abs_nonneg C4, abs_nonneg C6]
  have hC6 : |C6| ≤ Cs := by rw [hCs]; linarith [abs_nonneg C5, abs_nonneg C4]
  have hC1 : |(1:ℝ)| ≤ Cs := by rw [abs_one, hCs]; linarith [abs_nonneg C5, abs_nonneg C4, abs_nonneg C6]
  have hKabs : ∀ A, 0 ≤ |K3 A| ∧ 0 ≤ |K4 A| ∧ 0 ≤ |K5 A| ∧ 0 ≤ |K6 A| :=
    fun A ↦ ⟨abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _⟩
  refine ⟨{ φ₁ := phi1 AH P
            φ₁_smooth := hφs
            φ₁_inv := hφi
            φ₁_eq := hφe
            Γ := Γ
            D := fun F ↦ shellD (Is N) (phi1 AH P) F (om F) (Γ F)
            Γ_smooth := hΓs
            D_smooth := fun F ↦ shellD_smooth (Is N) _ F (om F) (Γ F) hψ
              (shellX_smooth (Is N) _ F (om F) (Γ F) (homs F)
                (phiCore_smooth (Is N) F _ hφs (h7 N) (h9 N F)) (hΓs F))
            Γ_inv := hΓi
            D_inv := fun F g q ↦ ?_
            split := fun F q p hq hν ↦ ?_
            err := Cs * ε * L
            core_small := fun F ↦ ?_
            Γ_small := fun F ↦ ?_
            dΓ_small := fun F ↦ ?_
            D_small := fun F ↦ ?_ }, rfl⟩
  · -- D_inv
    have := shellD_inv (Is N) (phi1 AH P) F (om F) (Γ F) g (hΓs F)
      (funext fun q ↦ hominv F g q)
      (phiCore_inv (Is N) F _ hφi (h8 N) (h10 N F) g) (funext fun q ↦ hΓi F g q)
    exact congrFun this q
  · -- split
    obtain ⟨U, hU, hqU, ℓ, hℓ, hℓq, hν', hpb⟩ := homl F q p (by linarith) hν
    have hpi : Continuous (fun q' : CoreCover P AH ↦ AH.r q'.1.2) :=
      AH.r_continuous.comp (continuous_snd.comp continuous_subtypeVal)
    have hVopen : IsOpen {q' : CoreCover P AH | 3 * Scales.rc P / 4 < P.gs * AH.r q'.1.2} :=
      isOpen_lt continuous_const (continuous_const.mul hpi)
    have hqV : q ∈ {q' : CoreCover P AH | 3 * Scales.rc P / 4 < P.gs * AH.r q'.1.2} := by
      show 3 * Scales.rc P / 4 < P.gs * AH.r q.1.2
      linarith
    refine ⟨U ∩ {q' : CoreCover P AH | 3 * Scales.rc P / 4 < P.gs * AH.r q'.1.2}, hU.inter hVopen,
      ⟨hqU, hqV⟩, ℓ, hℓ.mono Set.inter_subset_left, hℓq, fun q' hq' ↦ hν' q' hq'.1, fun q' hq' ↦ ?_⟩
    rw [hpb q' hq'.1]
    have e : shellD (Is N) (phi1 AH P) F (om F) (Γ F) q' = shellX (Is N) (phi1 AH P) F (om F) (Γ F) q' := by
      have hc : cutoff (4 * (P.gs * AH.r q'.1.2) / Scales.rc P - 1) = 0 := by
        refine fcC_cutoff_props.2.2 _ ?_
        have : 3 * Scales.rc P / 4 < P.gs * AH.r q'.1.2 := hq'.2
        rw [le_sub_iff_add_le, le_div_iff₀ hrc]
        linarith
      unfold shellD shellPsi
      rw [hc]; simp
    show om F q' = phiCore (Is N) (phi1 AH P) F q' + TauCeti.mextDeriv (Γ F) q' +
      shellD (Is N) (phi1 AH P) F (om F) (Γ F) q'
    rw [e]
    unfold shellX
    simp only [Pi.sub_apply]
    abel
  · -- core_small
    refine ccs_add (h5' N) (h6' N F) (hφs.smul _) ((lam123_smooth P AH).fun_smul (aCore_smooth_mfd (Is N) F (h9 N F)))
      (fun q ↦ ?_) (fun A ↦ ?_)
    · have key : ∀ a b c : Alt 3, a + b + c - a = b + c := fun a b c ↦ by abel
      exact key _ _ _
    · exact ss_comb2' (t := 1) (u₁ := ε) (u₂ := ε * L) (E := ε * L) zero_le_one he0.le hεE hE0 le_rfl hC5 hC6
        (by linarith [(hKabs A).1, (hKabs A).2.1, abs_nonneg (K5 A), abs_nonneg (K6 A)]) (by ring) (by ring) (by ring)
  · -- Γ_small
    refine ccs_mono (hΓ1 F) (by linarith) le_rfl (fun A ↦ ?_)
    exact ss_one' (t := Scales.rc P) (u := ε * L) (E := ε * L) hrc.le hE0 le_rfl hC4
      (by linarith [(hKabs A).1, (hKabs A).2.2.1, (hKabs A).2.2.2]) (by ring) (by ring)
  · -- dΓ_small
    refine ccs_mono (hΓd F) (by linarith) le_rfl (fun A ↦ ?_)
    exact ss_one' (t := 1) (u := ε * L) (E := ε * L) zero_le_one hE0 le_rfl hC4
      (by linarith [(hKabs A).1, (hKabs A).2.2.1, (hKabs A).2.2.2]) (by ring) (by ring)
  · -- D_small
    have A1 := ccs_mono (hΓ2 F) (lo' := Scales.rc P) (hi' := 2 * Scales.rc P) (K' := K4)
      (e' := |Scales.τ₀ P| * Scales.rc P * (C4 * ε * L)) (by linarith) le_rfl (fun A ↦ le_rfl)
    have A2 := ccs_mono (ccs_neg hmatch
      (om' := fun q ↦ (atPoint (phiProdTN P AH WT) q - atPoint (phiProd P AH) q : Alt 3))
      (fun q ↦ by
        have key : ∀ a b : Alt 3, a - b = -(b - a) := fun a b ↦ by abel
        exact key _ _))
      (lo' := Scales.rc P) (hi' := 2 * Scales.rc P) (K' := K3)
      (e' := |Scales.τ₀ P| * Scales.rc P * ε) (by linarith) le_rfl (fun A ↦ le_rfl)
    have s1 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (om F - phiCoreTN (Is N) WT F - TauCeti.mextDeriv (Γ F)) := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact ((homs F).add (phiCoreTN_smooth (Is N) WT (fun i ↦ (hWT.1 i)) F hφs (h9 N F)).neg).add
        (TauCeti.isSmoothForm_mextDeriv (p := ∞) (hΓs F) (by simp)).neg
    have s2 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiProdTN P AH WT - phiProd P AH) := by
      rw [sub_eq_add_neg]
      exact (phiProdTN_smooth P AH WT hWT.1).add (h7 N).neg
    have A3 := ccs_add (om₃ := shellX (Is N) (phi1 AH P) F (om F) (Γ F)) A1 A2 s1 s2
      (fun q ↦ by
        unfold shellX
        simp only [phiCore_eq, phiCoreTN_eq, Pi.add_apply, Pi.sub_apply, atPoint]
        have key : ∀ o p t m a d : Alt 3, o - (p + m + a) - d = o - (t + m + a) - d + (t - p) := by
          intro o p t m a d; abel
        exact key _ _ _ _ _ _)
      (K₃ := fun A ↦ |K3 A| + |K4 A| + |K5 A| + |K6 A|) (e₃ := |Scales.τ₀ P| * Scales.rc P * (Cs * ε * L))
      (fun A ↦ ss_comb2' (t := |Scales.τ₀ P| * Scales.rc P) (u₁ := ε * L) (u₂ := ε) (E := ε * L)
        hτ hE0 le_rfl he0.le hεE hC4 hC1
        (by linarith [(hKabs A).1, (hKabs A).2.2.1, (hKabs A).2.2.2, abs_nonneg (K4 A), abs_nonneg (K3 A)])
        (by ring) (by ring) (by ring))
    refine ccs_congr A3 (fun q hq ↦ ?_)
    have hc : cutoff (4 * (P.gs * AH.r q.1.2) / Scales.rc P - 1) = 0 := by
      refine fcC_cutoff_props.2.2 _ ?_
      rw [le_sub_iff_add_le, le_div_iff₀ hrc]
      linarith
    show shellD (Is N) (phi1 AH P) F (om F) (Γ F) q = shellX (Is N) (phi1 AH P) F (om F) (Γ F) q
    unfold shellD shellPsi
    rw [hc]; simp

/- The lemmas `matching_triple`, `exists_extGamma`, `phi1_small`, `aCore_small`,
`isometry_transfer` and the assemblies `exists_shellData'`, `exists_coverForms'` are in `Approx/ShellReduce.lean` (as reductions to
lemmas with the conclusions `MatchingSpec`, `ExtGammaSpec`, `Phi1SmallSpec`, `ACoreSmallSpec`). -/

end Approx
end EinsteinSmallDiameter
