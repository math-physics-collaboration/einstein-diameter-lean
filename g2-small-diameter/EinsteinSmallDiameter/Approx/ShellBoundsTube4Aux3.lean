import EinsteinSmallDiameter.Approx.ShellBoundsTube4Aux2
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTubeAux6

/-!
# Aux3 of `ShellBoundsTube4`: the near case for `dG_M`

`st4_om_part_gen`: the `om` part of a reference reading for an arbitrary core datum `h` (copy of `sbluC_om_part` without
the cut-off structure). `st4_near`: at every bulk point `p₀` with `r_c ≤ r ≤ 3r_c/2` and every scale `0 < s ≤ r`, the
chart `ΨB` of `sbluA_bulk_ref` is a reference chart for `(φ_add, bulkMap^*dG_M)` (bound `Ke·err`, constant independent of the
chart) and for `(φ_add, bulkMap^*E_M)`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models BulkTorsion ShellReduceAux ShellReduceAux7 ShellReduceAux5 ShellBoundsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem st4_om_part_gen {I : ConstructionInput} {k : ℕ} (F : Fam)
    (h : TauCeti.RoughForm 𝓘₇ (CoreCover I.P I.AH) ℝ k)
    (GM : TauCeti.RoughForm 𝓘₇ I.sevenManifold.M ℝ k)
    (hcore : ∀ q, atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap I F) GM) q = atPoint h q)
    (Ψc : E7 → CoreCover I.P I.AH) (ΨB : E7 → BulkCover I.D) (s b0 : ℝ) (hs : 0 < s) (hb0 : 0 ≤ b0)
    (hΨc : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Ψc (ball 0 1)) (hΨB : ContMDiffOn 𝓘₇ 𝓘₇ ∞ ΨB (ball 0 1))
    (hcomm : ∀ v ∈ ball (0 : E7) 1, bulkMap I (ΨB v) = coreMap I F (Ψc v))
    (hcd : ContDiffOn ℝ 3 (fun p ↦ (7 * s / 8)⁻¹ ^ k • chartReading Ψc h p) (ball 0 1))
    (hh : holderENormOn 3 0 (ball 0 1) (fun p ↦ (7 * s / 8)⁻¹ ^ k • chartReading Ψc h p) ≤ ENNReal.ofReal b0) :
    ContDiffOn ℝ 3 (fun y ↦ s⁻¹ ^ k • chartReading ΨB
      (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) GM) y) (ball 0 1) ∧
    holderENormOn 3 0 (ball 0 1) (fun y ↦ s⁻¹ ^ k • chartReading ΨB
      (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) GM) y) ≤
      ENNReal.ofReal ((3 + 3) * (|((7 : ℝ) / 8) ^ k| * b0)) := by
  have e : ∀ y ∈ ball (0 : E7) 1, s⁻¹ ^ k • chartReading ΨB (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) GM) y =
      ((7 : ℝ) / 8) ^ k • ((7 * s / 8)⁻¹ ^ k • chartReading Ψc h y) := by
    intro y hy
    rw [sbluC_reading_eq (bulkMap I) (coreMap I F) (bulkMap_smooth I) (coreMap_smooth I F) ΨB Ψc hΨB hΨc
      hcomm GM y hy]
    have : chartReading Ψc (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap I F) GM) y = chartReading Ψc h y := by
      unfold chartReading
      congr 1
      exact hcore (Ψc y)
    rw [this, smul_smul, ← mul_pow]
    congr 1
    field_simp
  refine ⟨((hcd.const_smul (((7 : ℝ) / 8) ^ k))).congr fun y hy ↦ e y hy, ?_⟩
  rw [holderENormOn_congr_open 3 0 isOpen_ball e]
  exact sbluC_holder_smul hb0 hcd hh _


/-- The core datum of `dG_M`: `coreMap^*(dG_M) = d(shellG)`. -/
theorem st4_core_dG {I : ConstructionInput} {K : ℝ → ℝ} (S : ShellData I K) (F : Fam)
    (GM : TauCeti.RoughForm 𝓘₇ I.sevenManifold.M ℝ 2) (hGs : TauCeti.IsSmoothForm 𝓘₇ ∞ GM)
    (hc : ∀ q, atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap I F) GM) q = atPoint (shellG S F) q) (q : CoreCover I.P I.AH) :
    atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap I F) (TauCeti.mextDeriv GM)) q =
      atPoint (TauCeti.mextDeriv (shellG S F)) q := by
  have h1 := TauCeti.mpullback_mextDeriv_at (I := 𝓘₇) (I' := 𝓘₇) (((coreMap_smooth I F).of_le (by simp)).contMDiffAt (x := q))
    ((TauCeti.isSmoothForm_def 1 GM).mp (hGs.of_le (by simp)) (coreMap I F q))
  have h2 : TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap I F) GM = shellG S F := funext fun q ↦ hc q
  show TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap I F) (TauCeti.mextDeriv GM) q = _
  rw [h1, h2]
  rfl


/-- **The near case for `dG_M` and `E_M`.** -/
theorem st4_near {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (A' Ke N₀ : ℝ), 0 < A' ∧ 0 ≤ Ke ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S →
      ∀ (GM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 2)
        (EM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 3),
      TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ GM → TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ EM →
      (∀ F q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) GM) q = atPoint (shellG S F) q ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) EM) q = atPoint (shellE S F) q) →
      ∀ (p₀ : BulkCover (Is N).D) (s : ℝ),
      Scales.rc (Is N).P ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p₀) →
      rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p₀) ≤ 3 * Scales.rc (Is N).P / 2 →
      0 < s → s ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p₀) →
      ∃ ΨB : E7 → BulkCover (Is N).D,
      ContMDiffOn 𝓘₇ 𝓘₇ ∞ ΨB (ball 0 1) ∧ ΨB 0 = p₀ ∧ (mfderiv 𝓘₇ 𝓘₇ ΨB 0).IsInvertible ∧
      RefReading (phiAdd (Is N)) (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap (Is N)) (TauCeti.mextDeriv GM)) ΨB s A'
        (Ke * S.err) 3 ∧
      RefReading (phiAdd (Is N)) (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap (Is N)) EM) ΨB s A'
        (Ke * (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err)) 3 := by
  obtain ⟨Aref, N₁, hbulk⟩ := sbluA_bulk_ref hI hY
  obtain ⟨Kχ, N₂, hKχ0, hχ⟩ := sblc_chi_chart hI hY
  obtain ⟨KE, hKE0, hKE⟩ := sbluC_E_small hI K C hC
  obtain ⟨ε', hε', C', hC'0, hth⟩ := AtlasCpt25.adm_thicken (max Aref (Aref ^ 4))
  have hC0 : 0 < C := by linarith
  obtain ⟨N₃, hN₃⟩ := bt_eps_small hI (ε' / ((|KE Aref| + 1) * C)) (by positivity)
  set cχ : ℝ := max 1 (2 * Kχ Aref) with hcχ
  set CstE : ℝ := (3 + 3) * (|((7 : ℝ) / 8) ^ 3| * ((3 + 3) * (2 ^ 3 * (1 + cχ)))) with hCstE
  set CstD : ℝ := (3 + 3) * (|((7 : ℝ) / 8) ^ 3| * ((3 + 3) * ((3 + 3) * (2 ^ 3 * (‖(1 : ℝ)‖ + cχ) * |K Aref|) +
    (3 + 3) * (st4cB * Kχ Aref * |K Aref|)))) with hCstD
  set Hc : ℝ := (3 + 3) * (|((7 : ℝ) / 8) ^ 3| * ((3 + 3) * (max Aref 0 + ε'))) with hHc
  have hcχ1 : 1 ≤ cχ := le_max_left _ _
  have hCstE0 : 0 ≤ CstE := by positivity
  have hCstD0 : 0 ≤ CstD := by
    have := st4cB_nonneg
    have := hKχ0 Aref
    positivity
  refine ⟨max Hc (2 * C'), max CstD (CstE * |K Aref|), max N₁ (max N₂ N₃),
    lt_of_lt_of_le (by positivity) (le_max_right _ _), by positivity, ?_⟩
  intro N hN S herr hL GM EM hGs hEs hc p₀ s hlo hhi hs hsle
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN₂ : N₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN₃' : N₃ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hε := fam_epsLog_nonneg hI N
  have herr0 : 0 ≤ S.err := by
    rw [herr, mul_assoc]; exact mul_nonneg (by linarith) hε
  have hrc := sr_rc_pos (Is N)
  have hτ0 : 0 ≤ |Scales.τ₀ (Is N).P| := abs_nonneg _
  have e1 : 0 ≤ Scales.rc (Is N).P * S.err := mul_nonneg hrc.le herr0
  have e2 : 0 ≤ |Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err := mul_nonneg (mul_nonneg hτ0 hrc.le) herr0
  have hφs := phiAdd_smooth hI N
  have hbε : |KE Aref| * S.err ≤ ε' := by
    obtain ⟨-, -, hεδ⟩ := hN₃ N hN₃'
    have hS' : S.err = C * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) := by rw [herr]; ring
    have h1 : S.err ≤ C * (ε' / ((|KE Aref| + 1) * C)) := by
      rw [hS']; exact mul_le_mul_of_nonneg_left hεδ hC0.le
    have h2 : C * (ε' / ((|KE Aref| + 1) * C)) = ε' / (|KE Aref| + 1) := by field_simp
    rw [h2] at h1
    calc |KE Aref| * S.err ≤ |KE Aref| * (ε' / (|KE Aref| + 1)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ ε' := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg (KE Aref)]
  obtain ⟨F, Ψc, ΨB, hadm, hΨB, hΨB0, hinv, hcomm⟩ := hbulk N hN₁ p₀ s hlo (by linarith) hs hsle
  refine ⟨ΨB, hΨB, hΨB0, hinv, ?_⟩
  have hΨc := hadm.2.1
  have ht2 : 7 * s / 8 ≤ 2 * Scales.rc (Is N).P := by linarith
  have hadm0 : CoreAdmB (Is N) 0 (2 * Scales.rc (Is N).P) Ψc (7 * s / 8) Aref :=
    sbluC_admB_mono hadm (by linarith)
  have hadm1 : CoreAdmB (Is N) (3 * Scales.rc (Is N).P / 4) (2 * Scales.rc (Is N).P) Ψc (7 * s / 8) Aref :=
    sbluC_admB_mono hadm (by linarith)
  -- the cut-off jets
  have hχall := hχ N hN₂ Ψc (7 * s / 8) Aref hadm0
  have hχ0 : ∀ p ∈ ball (0 : E7) 1, ‖shellChi (Is N) (Ψc p)‖ ≤ 1 := fun p hp ↦ (hχall p hp).1
  have hχs := sblc_chi_smooth (Is N) (sblc_gsR1_lt (Is N))
  have hχJ : JB 3 (ball (0 : E7) 1) (fun v ↦ shellChi (Is N) (Ψc v)) cχ := by
    have := sbluC_chi_JB (shellChi (Is N)) hχs Ψc hΨc hχ0
      (B := Kχ Aref * ((7 * s / 8) / Scales.rc (Is N).P)) (fun p hp m h1 h4 ↦ (hχall p hp).2 m h1 h4)
    refine this.mono le_rfl (max_le_max le_rfl ?_)
    have : (7 * s / 8) / Scales.rc (Is N).P ≤ 2 := by
      rw [div_le_iff₀ hrc]; linarith
    nlinarith [hKχ0 Aref]
  -- jets of the derivative of `χ ∘ Ψc`, scaled by `t⁻¹`
  have hχ1 : JB 3 (ball (0 : E7) 1) (fun y ↦ (7 * s / 8)⁻¹ • fderiv ℝ (fun v ↦ shellChi (Is N) (Ψc v)) y)
      (Kχ Aref / Scales.rc (Is N).P) := by
    have ht : 0 < 7 * s / 8 := by linarith
    have hcd4 : ContDiffOn ℝ 4 (fun v ↦ shellChi (Is N) (Ψc v)) (ball 0 1) :=
      ((contMDiffOn_iff_contDiffOn.1 (hχs.comp_contMDiffOn hΨc))).of_le (by simp)
    have hbd : JB 3 (ball (0 : E7) 1) (fderiv ℝ (fun v ↦ shellChi (Is N) (Ψc v)))
        (Kχ Aref * ((7 * s / 8) / Scales.rc (Is N).P)) := by
      refine ⟨hcd4.fderiv_of_isOpen (m := 3) isOpen_ball (by norm_num), fun i hi y hy ↦ ?_⟩
      rw [norm_iteratedFDeriv_fderiv]
      exact (hχall y hy).2 (i + 1) (by omega) (by omega)
    have := hbd.smul_const isOpen_ball (7 * s / 8)⁻¹
    refine ⟨this.1, fun i hi y hy ↦ (this.2 i hi y hy).trans (le_of_eq ?_)⟩
    rw [abs_of_pos (inv_pos.2 ht)]
    field_simp
  have hgΓ := hL.Γ_small F
  have hdΓ := hL.dΓ_small F
  have hbd : ∀ {x e0 : ℝ}, 0 ≤ e0 → x ≤ |x| → ENNReal.ofReal (x * e0) ≤ ENNReal.ofReal (|x| * e0) :=
    fun he hx ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hx he)
  have hRΓ : holderENormOn 3 0 (ball 0 1) (fun p ↦ (7 * s / 8)⁻¹ ^ 2 • chartReading Ψc (S.Γ F) p) ≤
      ENNReal.ofReal (|K Aref| * (Scales.rc (Is N).P * S.err)) :=
    (sblo_ccs_ball (Is N) hgΓ Ψc (7 * s / 8) Aref hadm1).trans (hbd e1 (le_abs_self _))
  have hdRΓ : holderENormOn 3 0 (ball 0 1) (fun p ↦ (7 * s / 8)⁻¹ ^ 3 •
      chartReading Ψc (TauCeti.mextDeriv (S.Γ F)) p) ≤ ENNReal.ofReal (|K Aref| * S.err) :=
    (sblo_ccs_ball (Is N) hdΓ Ψc (7 * s / 8) Aref hadm1).trans (hbd herr0 (le_abs_self _))
  obtain ⟨hdcd, hdhold⟩ := st4_dcut_reading (S.Γ F) (S.Γ_smooth F) (shellChi (Is N)) hχs Ψc hΨc
    (t := 7 * s / 8) (cχ := cχ) (c1 := Kχ Aref / Scales.rc (Is N).P) (b0 := |K Aref| * (Scales.rc (Is N).P * S.err))
    (b1 := |K Aref| * S.err) (by linarith) (by linarith) (by have := hKχ0 Aref; positivity)
    (by positivity) (by positivity) hχJ hχ1 hRΓ hdRΓ
  have omD := st4_om_part_gen (I := Is N) F (TauCeti.mextDeriv (shellG S F)) (TauCeti.mextDeriv GM)
    (fun q ↦ st4_core_dG S F GM hGs (fun q' ↦ (hc F q').1) q) Ψc ΨB s
    ((3 + 3) * ((3 + 3) * (2 ^ 3 * (‖(1 : ℝ)‖ + cχ) * (|K Aref| * S.err)) +
      (3 + 3) * (st4cB * (Kχ Aref / Scales.rc (Is N).P) * (|K Aref| * (Scales.rc (Is N).P * S.err)))))
    hs (by have := hKχ0 Aref; have := st4cB_nonneg; positivity) hΨc hΨB hcomm hdcd hdhold
  have hCD : (3 + 3) * ((3 + 3) * (2 ^ 3 * (‖(1 : ℝ)‖ + cχ) * (|K Aref| * S.err)) +
      (3 + 3) * (st4cB * (Kχ Aref / Scales.rc (Is N).P) * (|K Aref| * (Scales.rc (Is N).P * S.err)))) =
      ((3 + 3) * ((3 + 3) * (2 ^ 3 * (‖(1 : ℝ)‖ + cχ) * |K Aref|) + (3 + 3) * (st4cB * Kχ Aref * |K Aref|))) *
        S.err := by
    field_simp
  -- the `E` part
  have hEcut := sbluC_om_part (I := Is N) F (S.D F) (S.D_smooth F) (shellChi (Is N)) EM
    (fun q ↦ (hc F q).2) Ψc ΨB s cχ (|K Aref| * (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err)) hs
    (by linarith) (by positivity) hΨc hΨB hcomm hχJ
    ((sblo_ccs_ball (Is N) (hL.D_small F) Ψc (7 * s / 8) Aref hadm1).trans (hbd e2 (le_abs_self _)))
  -- the `φ_add` part
  have hEb := (sblo_ccs_ball (Is N) (hKE N S herr hL F) Ψc (7 * s / 8) Aref hadm1).trans
    (hbd herr0 (le_abs_self _))
  obtain ⟨ph1, ph2, ph3⟩ := sbluC_near_phi S hL F Ψc ΨB s Aref (|KE Aref| * S.err) ε' C' hs hadm hΨB hcomm hφs
    (sbluC_E_smooth hI N S F) hEb (by positivity) hbε hth hC'0
  have hH : ENNReal.ofReal Hc ≤ ENNReal.ofReal (max Hc (2 * C')) :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hmetric : ∀ y ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading ΨB (phiAdd (Is N)) y) ∧
      ∀ v : E7, (max Hc (2 * C'))⁻¹ * ‖v‖ ^ 2 ≤
        ‖frame (s⁻¹ ^ 3 • chartReading ΨB (phiAdd (Is N)) y) v‖ ^ 2 := by
    intro y hy
    obtain ⟨hp1, hp2⟩ := ph3 y hy
    refine ⟨hp1, fun v ↦ le_trans ?_ (hp2 v)⟩
    refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) (by positivity)
    exact le_max_right _ _
  constructor
  · refine ⟨ph1, omD.1, ph2.trans hH, hmetric, omD.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [hCD]
    have h5 : CstD * S.err ≤ max CstD (CstE * |K Aref|) * S.err :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) herr0
    refine le_trans (le_of_eq ?_) h5
    rw [hCstD]; ring
  · have hbE : ENNReal.ofReal ((3 + 3) * (|((7 : ℝ) / 8) ^ 3| * ((3 + 3) * (2 ^ 3 * (1 + cχ) *
        (|K Aref| * (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err)))))) ≤
        ENNReal.ofReal (max CstD (CstE * |K Aref|) * (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have : (3 + 3) * (|((7 : ℝ) / 8) ^ 3| * ((3 + 3) * (2 ^ 3 * (1 + cχ) *
          (|K Aref| * (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err))))) =
          (CstE * |K Aref|) * (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err) := by
        rw [hCstE]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) e2
    exact ⟨ph1, hEcut.1, ph2.trans hH, hmetric, hEcut.2.trans hbE⟩

end Approx
end EinsteinSmallDiameter
