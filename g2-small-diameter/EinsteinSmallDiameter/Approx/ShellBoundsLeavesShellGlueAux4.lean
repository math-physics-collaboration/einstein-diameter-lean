import EinsteinSmallDiameter.Approx.ShellBoundsLeavesShellGlueAux3

/-!
# `sbla_torsionB` and `sbla_tube_identity`
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

theorem sblsga_bulk_open (I : ConstructionInput) (c : ℝ) :
    IsOpen {y : BulkCover I.D | c < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D y)} := by
  have h : Continuous (fun y : BulkCover I.D ↦ I.rM (bulkMap I y)) :=
    I.rM.continuous.comp (bulkMap_smooth I).continuous
  have h2 : (fun y : BulkCover I.D ↦ I.rM (bulkMap I y)) =
      fun y ↦ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D y) := funext fun y ↦ bulkMap_radius I y
  rw [h2] at h
  exact isOpen_lt continuous_const h

theorem sblsga_core_open (I : ConstructionInput) (c : ℝ) :
    IsOpen {q : CoreCover I.P I.AH | c < I.P.gs * I.AH.r q.1.2} :=
  isOpen_lt continuous_const (continuous_const.mul
    (I.AH.r_continuous.comp (continuous_snd.comp continuous_subtypeVal)))

/-- A bulk point of radius `< r₁` comes from a core point (same radius, `ν_F q = [p]`). -/
theorem sblsga_core_point (I : ConstructionInput) (p : BulkCover I.D)
    (hp : rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) < I.P.r1) :
    ∃ (F : Fam) (q : CoreCover I.P I.AH), I.P.R < I.P.gs * I.AH.r q.1.2 ∧
      I.P.gs * I.AH.r q.1.2 = rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) ∧ I.N.ν F q = Quotient.mk _ p := by
  have hx : I.rM (bulkMap I p) < I.P.r1 := by rw [bulkMap_radius]; exact hp
  obtain ⟨F, q, hq⟩ := coreMap_onto I (bulkMap I p) hx
  obtain ⟨h1, h2⟩ := sblg_coreMap_eq_bulkMap I hq
  refine ⟨F, q, h1, ?_, h2⟩
  rw [← coreMap_radius, hq, bulkMap_radius]

theorem sblsga_pullAlt_inj {a b : Alt 3} (B : E7 ≃L[ℝ] E7)
    (h : pullAlt (B : E7 →L[ℝ] E7) a = pullAlt (B : E7 →L[ℝ] E7) b) : a = b := by
  have e : ∀ w : Alt 3, pullAlt (B.symm : E7 →L[ℝ] E7) (pullAlt (B : E7 →L[ℝ] E7) w) = w := by
    intro w
    rw [← pullAlt_comp]
    have : (B : E7 →L[ℝ] E7).comp (B.symm : E7 →L[ℝ] E7) = ContinuousLinearMap.id ℝ E7 := by ext v; simp
    rw [this, pullAlt_id]
  rw [← e a, ← e b, h]

theorem sblsga_pullAlt_sub {k : ℕ} (B : E7 →L[ℝ] E7) (a b : Alt k) :
    pullAlt B (a - b) = pullAlt B a - pullAlt B b := by
  ext v; rfl

theorem sblsga_pullAlt_smul {k : ℕ} (B : E7 →L[ℝ] E7) (c : ℝ) (a : Alt k) :
    pullAlt B (c • a) = c • pullAlt B a := by
  ext v; rfl

theorem sblsga_eps_log_nonneg (I : ConstructionInput) (h23 : I.P.L2 = I.P.L3)
    (hgs : I.P.gs = 5 * Scales.mt I.P * I.P.LT ^ 2 / Real.pi) :
    0 ≤ Scales.ε I.P * Real.log (1 / Scales.ε I.P) := by
  obtain ⟨h1, -⟩ := BulkTorsion.eps_log_facts I.P h23 hgs
  have h2 : 0 < Scales.ε I.P := div_pos I.P.gs_pos I.P.LT_pos
  exact mul_nonneg h2.le (le_trans (Real.log_pos (by norm_num)).le h1)

theorem sblsga_torsionB {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (X N₀ : ℝ), 0 ≤ X ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S →
      ∀ φM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 3, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φM →
      (∀ p : BulkCover (Is N).D, 3 * Scales.rc (Is N).P / 2 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
          (bulkProj (Is N).D p) →
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) φM) p = atPoint (phiAdd (Is N)) p) →
      (∀ F q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) φM) q = atPoint (phiC S F) q) →
      ∀ p : BulkCover (Is N).D,
        Scales.rc (Is N).P ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) →
        rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) ≤ 2 * Scales.rc (Is N).P →
        formNorm (atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) φM) p)
          (torsionOf (Scales.τ₀ (Is N).P) (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) φM) p) ≤
          |Scales.τ₀ (Is N).P| * (X * S.err) := by
  obtain ⟨X₁, N₁, hX₁, hpt⟩ := sblk_pointwise hI hF hY K C hC
  obtain ⟨Cb, N₂, hbt⟩ := BulkTorsion.bulk_torsion_pointwise' hI hF
  refine ⟨max X₁ |Cb|, max N₁ N₂, le_trans hX₁ (le_max_left _ _), fun N hN S hS hL φM hφs hB hCo p hp1 hp2 ↦ ?_⟩
  obtain ⟨hrc, ha, ha1, hr1⟩ := sblsga_scales (Is N) (hI.r1_eq N)
  have hεl := sblsga_eps_log_nonneg (Is N) (hI.L2_eq_L3 N) (hI.gs_eq N)
  have hτ : 0 ≤ |Scales.τ₀ (Is N).P| := abs_nonneg _
  have hXmono : X₁ * S.err ≤ max X₁ |Cb| * S.err := by
    have : 0 ≤ S.err := by rw [hS]; nlinarith
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  set om := TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) φM with hom
  have homs : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ om := sblsga_pull_smooth (bulkMap_smooth (Is N)) hφs
  by_cases hA : 3 * Scales.rc (Is N).P / 2 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p)
  · -- far from the cores: `om = φ_add` near `p`
    have hev : ∀ᶠ y in nhds p, om y = phiAdd (Is N) y := by
      filter_upwards [(sblsga_bulk_open (Is N) _).mem_nhds hA] with y hy
      exact hB y hy
    have e1 : atPoint om p = atPoint (phiAdd (Is N)) p := hev.self_of_nhds
    have e2 : torsionOf (Scales.τ₀ (Is N).P) om p = torsionOf (Scales.τ₀ (Is N).P) (phiAdd (Is N)) p := by
      have h4 : atPoint (k := 4) (TauCeti.mextDeriv om) p =
          atPoint (k := 4) (TauCeti.mextDeriv (phiAdd (Is N))) p :=
        TauCeti.mextDeriv_congr_of_eventuallyEq hev
      unfold torsionOf
      rw [e1, h4]
    rw [e1, e2]
    refine (hbt N (le_trans (le_max_right _ _) hN) p hp1).2.trans ?_
    rw [hS]
    refine mul_le_mul_of_nonneg_left ?_ hτ
    have hb : Cb * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) ≤
        max X₁ |Cb| * (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) := by
      have h1 : Cb ≤ |Cb| := le_abs_self _
      have h2 : |Cb| ≤ max X₁ |Cb| := le_max_right _ _
      have h3 : 0 ≤ max X₁ |Cb| := le_trans hX₁ (le_max_left _ _)
      calc Cb * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))
          ≤ max X₁ |Cb| * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) :=
            mul_le_mul_of_nonneg_right (h1.trans h2) hεl
        _ ≤ max X₁ |Cb| * (C * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))) := by
            apply mul_le_mul_of_nonneg_left _ h3
            nlinarith
        _ = _ := by ring
    calc Cb * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)
        = Cb * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) := by ring
      _ ≤ _ := hb
  · push_neg at hA
    obtain ⟨F, q, hRq, hrq, hν⟩ := sblsga_core_point (Is N) p (by linarith)
    obtain ⟨U, hU, hqU, ℓ, hℓ, hlq, hνU, hcp⟩ := sblg_compat_of_M (Is N) φM F q p hRq hν
    obtain ⟨W, hW, hqW, hWU, hWl, hinv⟩ := sblsga_lift_props (Is N) F q p hU hqU ℓ hℓ hlq hνU hRq
    obtain ⟨B1, hB1⟩ := hinv
    let B0 : E7 ≃L[ℝ] E7 := B1
    have hB0 : (B0 : E7 →L[ℝ] E7) = mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ q := hB1
    have hℓq : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ q := (hWl q hqW).1
    have hpt' := hpt N (le_trans (le_max_left _ _) hN) S hS hL F q
    -- value of `ℓ^*om` and its derivative at `q`
    have hcp' : ∀ y ∈ U, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ om) y = atPoint (phiC S F) y :=
      fun y hy ↦ (hcp y hy).trans (hCo F y)
    have hev : ∀ᶠ y in nhds q, TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ om y = phiC S F y := by
      filter_upwards [hU.mem_nhds hqU] with y hy using hcp' y hy
    have c1 : atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ om) q = pullAlt (B0 : E7 →L[ℝ] E7) (atPoint om p) := by
      rw [← hlq]; exact sblsga_pull_apply ℓ om q B0 hB0
    have c2 : atPoint (k := 4) (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ (TauCeti.mextDeriv om)) q =
        pullAlt (B0 : E7 →L[ℝ] E7) (atPoint (k := 4) (TauCeti.mextDeriv om) p) := by
      rw [← hlq]; exact sblsga_pull_apply ℓ (TauCeti.mextDeriv om) q B0 hB0
    have c3 : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ (TauCeti.mextDeriv om) q =
        TauCeti.mextDeriv (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ om) q := by
      refine TauCeti.mpullback_mextDeriv_at (hℓq.of_le (by simp)) ?_
      rw [hlq]
      exact ((TauCeti.isSmoothForm_def 1 om).mp (homs.of_le (by simp))) p
    have c4 : TauCeti.mextDeriv (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ om) q = TauCeti.mextDeriv (phiC S F) q :=
      TauCeti.mextDeriv_congr_of_eventuallyEq hev
    have hpos0 : IsPositive (atPoint (phiC S F) q) := hpt'.2.1
    have hpos : IsPositive (atPoint om p) := by
      refine sblsga_pos_descent B0 ?_
      rw [← c1, hcp' q hqU]; exact hpos0
    have c5 : atPoint (phiC S F) q = pullAlt (B0 : E7 →L[ℝ] E7) (atPoint om p) := by
      rw [← hcp' q hqU]; exact c1
    have c6 : torsionOf (Scales.τ₀ (Is N).P) (phiC S F) q =
        pullAlt (B0 : E7 →L[ℝ] E7) (torsionOf (Scales.τ₀ (Is N).P) om p) := by
      unfold torsionOf
      rw [sblsga_pullAlt_sub, sblsga_pullAlt_smul, ← Theta_pullAlt hpos B0, ← c5, ← c2]
      have c7 : atPoint (k := 4) (TauCeti.mextDeriv (phiC S F)) q =
          atPoint (k := 4) (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ (TauCeti.mextDeriv om)) q :=
        (c3.trans c4).symm
      rw [c7]
    have hfn := bfA_formNorm_natural hpos B0 (torsionOf (Scales.τ₀ (Is N).P) om p)
    rw [← c6, ← c5] at hfn
    rw [← hfn]
    refine (hpt'.2.2 (by rw [hrq]; exact hp1)).trans ?_
    exact mul_le_mul_of_nonneg_left hXmono hτ

end Approx
end EinsteinSmallDiameter
