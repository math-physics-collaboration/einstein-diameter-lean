import EinsteinSmallDiameter.Approx.ShellBoundsTube4Aux3
import EinsteinSmallDiameter.Approx.BulkTorsionReduce
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCoreAux6
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesLocAux4

/-!
# Aux4 of `ShellBoundsTube4`: `PointRef` for `dG_M`, the chart bound and the pointwise clause

* `st4_pointRef`: `PointRef (φ_add) (bulkMap^*dG_M) Φ s (A₀ A) (Ke·err) 3` (near case `st4_near`, far case `sbluC_far`);
* `st4_bcs`: `BulkChartSmall K₄ r_c (d(bulkMap^*G_M)) 3 err` (`ccs_of_pointRef`);
* `st4_point`: `|dG + E|_{φ_add} ≤ Cp·err` at EVERY bulk point with `r ≥ r_c`: far points (`r > 3r_c/2`) have `dG = E = 0`;
  at the others the chart `ΨB` of `sbluA_bulk_ref` at scale `r_c` is centred at the point, and the reference reading
  gives the bound at the centre (`sblkx_formNorm_reading`, `sblo_formNorm_le`).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models BulkTorsion ShellReduceAux ShellReduceAux7 ShellReduceAux5 ShellBoundsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem st4_RefReading_mono {X : Type} [TopologicalSpace X] [ChartedSpace E7 X] {k j : ℕ}
    {φr : TauCeti.RoughForm 𝓘₇ X ℝ 3} {om : TauCeti.RoughForm 𝓘₇ X ℝ k} {Ψ : E7 → X} {s A A' e : ℝ}
    (h : RefReading φr om Ψ s A e j) (hA : 0 < A) (hAA : A ≤ A') : RefReading φr om Ψ s A' e j := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3.trans (ENNReal.ofReal_le_ofReal hAA), fun y hy ↦ ⟨(h4 y hy).1, fun v ↦ le_trans ?_ ((h4 y hy).2 v)⟩, h5⟩
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hA hAA) (by positivity)

/-- `d` commutes with the pull-back by the (smooth) covering map `bulkMap`. -/
theorem st4_pull_d (I : ConstructionInput) (GM : TauCeti.RoughForm 𝓘₇ I.sevenManifold.M ℝ 2)
    (hGs : TauCeti.IsSmoothForm 𝓘₇ ∞ GM) :
    TauCeti.mextDeriv (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) GM) =
      TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) (TauCeti.mextDeriv GM) := by
  funext x
  exact (TauCeti.mpullback_mextDeriv_at (I := 𝓘₇) (I' := 𝓘₇) (((bulkMap_smooth I).of_le (by simp)).contMDiffAt (x := x))
    ((TauCeti.isSmoothForm_def 1 GM).mp (hGs.of_le (by simp)) (bulkMap I x))).symm

/-- `dG_M` vanishes where `G_M` pulls back to `0` on an open set. -/
theorem st4_far_d (I : ConstructionInput) (GM : TauCeti.RoughForm 𝓘₇ I.sevenManifold.M ℝ 2)
    (hGs : TauCeti.IsSmoothForm 𝓘₇ ∞ GM) (Q : BulkCover I.D → Prop) (hQ : IsOpen {x | Q x})
    (hz : ∀ x, Q x → atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) GM) x = 0) (x : BulkCover I.D) (hx : Q x) :
    atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) (TauCeti.mextDeriv GM)) x = 0 := by
  rw [← st4_pull_d I GM hGs]
  show TauCeti.mextDeriv (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) GM) x = 0
  have : TauCeti.mextDeriv (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) GM) x =
      TauCeti.mextDeriv (0 : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 2) x := by
    refine TauCeti.mextDeriv_congr_of_eventuallyEq ?_
    filter_upwards [hQ.mem_nhds hx] with y hy
    exact hz y hy
  rw [this, TauCeti.mextDeriv_zero]
  rfl


theorem st4_formNorm_zero {k : ℕ} (w : Alt 3) : formNorm w (0 : Alt k) = 0 := by
  unfold formNorm
  have : pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (0 : Alt k) = 0 := by ext v; rfl
  rw [this, norm_zero]

/-- **`PointRef` for `bulkMap^*(dG_M)`.** -/
theorem st4_pointRef {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (A₀ : ℝ → ℝ) (Ke N₀ : ℝ), 0 ≤ Ke ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S →
      ∀ (GM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 2)
        (EM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 3),
      TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ GM → TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ EM →
      (∀ p : BulkCover (Is N).D, 3 * Scales.rc (Is N).P / 2 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
          (bulkProj (Is N).D p) →
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) GM) p = 0 ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) EM) p = 0) →
      (∀ F q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) GM) q = atPoint (shellG S F) q ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) EM) q = atPoint (shellE S F) q) →
      ∀ (Φ : E7 → BulkCover (Is N).D) (s A : ℝ), 0 < s → ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ →
      (∀ p ∈ ball (0 : E7) 1, Scales.rc (Is N).P ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D (Φ p)) ∧
        s ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D (Φ p))) →
      holderENormOn 3 0 (ball 0 1) (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) p) ≤ ENNReal.ofReal A →
      (∀ p ∈ ball (0 : E7) 1, ∀ v : E7,
        A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) p) v‖ ^ 2) →
      (∀ p ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) p)) →
      PointRef (phiAdd (Is N)) (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) (TauCeti.mextDeriv GM)) Φ s
        (A₀ A) (Ke * S.err) 3 := by
  obtain ⟨A', Ke, N₀, hA'0, hKe0, hnear⟩ := st4_near hI hF hY K C hC
  refine ⟨fun A ↦ max A A', Ke, N₀, hKe0, ?_⟩
  intro N hN S herr hL GM EM hGs hEs hz hc Φ s A hs hΦ hr hA1 hA2 hA3
  have hε := fam_epsLog_nonneg hI N
  have herr0 : 0 ≤ S.err := by
    rw [herr, mul_assoc]; exact mul_nonneg (by linarith) hε
  have hφs := phiAdd_smooth hI N
  have hreading : ContDiffOn ℝ 3 (fun y ↦ s⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) y) (ball 0 1) :=
    ((sbluB_reading_contDiffOn _ hφs Φ hΦ.contMDiffOn).of_le (by simp)).const_smul _
  have hQ : IsOpen {x : BulkCover (Is N).D | 3 * Scales.rc (Is N).P / 2 <
      rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D x)} :=
    isOpen_lt continuous_const ((continuous_rmin (Is N).P.L2_pos (Is N).P.L3_pos (Is N).P.LT_pos).comp
      (bt_bulkProj_smooth (Is N).D).continuous)
  intro p hp
  by_cases hfar : 3 * Scales.rc (Is N).P / 2 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D (Φ p))
  · exact sbluC_far _ _ Φ s A _ _ 3 hΦ _ hQ
      (fun x hx ↦ st4_far_d (Is N) GM hGs _ hQ (fun y hy ↦ (hz y hy).1) x hx) p hp hfar
      (mul_nonneg hKe0 herr0) (le_max_left _ _) hreading hA1 hA2 hA3
  · obtain ⟨hrcp, hsr⟩ := hr p hp
    obtain ⟨ΨB, hΨB, hΨB0, hinv, hRG, -⟩ := hnear N hN S herr hL GM EM hGs hEs hc (Φ p) s hrcp
      (not_lt.mp hfar) hs hsr
    exact sbluB_pointRef_pt _ _ Φ s _ _ 3 hΦ p hp ΨB hΨB hΨB0 hinv
      (st4_RefReading_mono hRG hA'0 (le_max_right _ _))

/-- **The chart bound of `dG`.** -/
theorem st4_bcs {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (K4 : ℝ → ℝ) (N₀ : ℝ), (∀ A, 0 ≤ K4 A) ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S →
      ∀ (GM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 2)
        (EM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 3),
      TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ GM → TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ EM →
      (∀ p : BulkCover (Is N).D, 3 * Scales.rc (Is N).P / 2 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
          (bulkProj (Is N).D p) →
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) GM) p = 0 ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) EM) p = 0) →
      (∀ F q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) GM) q = atPoint (shellG S F) q ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) EM) q = atPoint (shellE S F) q) →
      BulkChartSmall (Is N) K4 (Scales.rc (Is N).P)
        (TauCeti.mextDeriv (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) GM)) 3 S.err := by
  obtain ⟨A₀, Ke, N₀, hKe, hP⟩ := st4_pointRef hI hF hY K C hC
  choose KG hKG0 hKG using fun A ↦ ccs_of_pointRef A (A₀ A) 3 3 le_rfl
  refine ⟨fun A ↦ KG A * Ke, N₀, fun A ↦ mul_nonneg (hKG0 A) hKe, fun N hN S herr hL GM EM hGs hEs hz hc ↦ ?_⟩
  have hε := fam_epsLog_nonneg hI N
  have herr0 : 0 ≤ S.err := by
    rw [herr, mul_assoc]; exact mul_nonneg (by linarith) hε
  intro Φ s A hs hΦ hr hA1 hA2 hP'
  have hPG := hP N hN S herr hL GM EM hGs hEs hz hc Φ s A hs hΦ hr hA1 hA2 hP'
  rw [st4_pull_d (Is N) GM hGs]
  refine (hKG A (BulkCover (Is N).D) (phiAdd (Is N)) _ Φ s _ hs (mul_nonneg hKe herr0) hA1 hA2 hP' hPG).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  ring


/-- **The pointwise clause.** At every bulk point with `r ≥ r_c`. -/
theorem st4_point {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (Cp N₀ : ℝ), 0 ≤ Cp ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S →
      ∀ (GM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 2)
        (EM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 3),
      TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ GM → TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ EM →
      (∀ p : BulkCover (Is N).D, 3 * Scales.rc (Is N).P / 2 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
          (bulkProj (Is N).D p) →
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) GM) p = 0 ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) EM) p = 0) →
      (∀ F q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) GM) q = atPoint (shellG S F) q ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) EM) q = atPoint (shellE S F) q) →
      ∀ p : BulkCover (Is N).D, Scales.rc (Is N).P ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) →
      formNorm (atPoint (phiAdd (Is N)) p)
        (atPoint (k := 3) (TauCeti.mextDeriv (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) GM)) p +
          atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) EM) p) ≤ Cp * S.err := by
  obtain ⟨A', Ke, N₁, hA'0, hKe0, hnear⟩ := st4_near hI hF hY K C hC
  obtain ⟨Cb, Nb, hbt⟩ := bulk_torsion_pointwise' hI hF
  set cc : ℝ := (max 1 (Real.sqrt A')) ^ 7 with hcc
  have hcc0 : 0 ≤ cc := by positivity
  refine ⟨cc * (Ke + Ke), max N₁ Nb, by positivity, ?_⟩
  intro N hN S herr hL GM EM hGs hEs hz hc p hp
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hNb : Nb ≤ N := (le_max_right _ _).trans hN
  have hε := fam_epsLog_nonneg hI N
  have herr0 : 0 ≤ S.err := by
    rw [herr, mul_assoc]; exact mul_nonneg (by linarith) hε
  have hrc := sr_rc_pos (Is N)
  have hQ : IsOpen {x : BulkCover (Is N).D | 3 * Scales.rc (Is N).P / 2 <
      rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D x)} :=
    isOpen_lt continuous_const ((continuous_rmin (Is N).P.L2_pos (Is N).P.L3_pos (Is N).P.LT_pos).comp
      (bt_bulkProj_smooth (Is N).D).continuous)
  rw [st4_pull_d (Is N) GM hGs]
  by_cases hfar : 3 * Scales.rc (Is N).P / 2 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p)
  · have h1 := st4_far_d (Is N) GM hGs _ hQ (fun y hy ↦ (hz y hy).1) p hfar
    have h2 := (hz p hfar).2
    rw [show atPoint (k := 3) (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap (Is N)) (TauCeti.mextDeriv GM)) p +
        atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap (Is N)) EM) p = (0 : Alt 3) by rw [h1, h2]; simp,
      st4_formNorm_zero]
    exact mul_nonneg (by positivity) herr0
  · obtain ⟨ΨB, hΨB, hΨB0, hinv, hRG, hRE⟩ := hnear N hN₁ S herr hL GM EM hGs hEs hc p
      (Scales.rc (Is N).P) hp (not_lt.mp hfar) hrc hp
    have hpos := (hbt N hNb p hp).1
    subst hΨB0
    have h0 : (0 : E7) ∈ ball (0 : E7) 1 := mem_ball_self one_pos
    obtain ⟨-, c2, -, c4, c5⟩ := hRG
    obtain ⟨-, d2, -, -, d5⟩ := hRE
    have hτ := sbluC_tau_rc_le hI N
    have hKerr : 0 ≤ Ke * S.err := mul_nonneg hKe0 herr0
    have hKerr' : 0 ≤ Ke * (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err) :=
      mul_nonneg hKe0 (mul_nonneg (mul_nonneg (abs_nonneg _) hrc.le) herr0)
    have ha : ‖(Scales.rc (Is N).P)⁻¹ ^ 3 • chartReading ΨB
        (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap (Is N)) (TauCeti.mextDeriv GM)) 0‖ ≤ Ke * S.err :=
      (jb_of_holder_gen hKerr c2 c5).norm0 h0
    have hb : ‖(Scales.rc (Is N).P)⁻¹ ^ 3 • chartReading ΨB
        (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap (Is N)) EM) 0‖ ≤ Ke * S.err := by
      refine ((jb_of_holder_gen hKerr' d2 d5).norm0 h0).trans ?_
      have : |Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err ≤ S.err := by
        nlinarith [mul_le_mul_of_nonneg_right hτ herr0]
      exact mul_le_mul_of_nonneg_left this hKe0
    have hkey := sblkx_formNorm_reading (T := mfderiv 𝓘₇ 𝓘₇ ΨB 0) hinv hpos
      (atPoint (k := 3) (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap (Is N)) (TauCeti.mextDeriv GM)) (ΨB 0) +
        atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap (Is N)) EM) (ΨB 0)) hrc
    rw [← hkey]
    have e2 : (Scales.rc (Is N).P)⁻¹ ^ 3 • pullAlt (mfderiv 𝓘₇ 𝓘₇ ΨB 0)
        (atPoint (k := 3) (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap (Is N)) (TauCeti.mextDeriv GM)) (ΨB 0) +
          atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap (Is N)) EM) (ΨB 0)) =
        (Scales.rc (Is N).P)⁻¹ ^ 3 • chartReading ΨB
          (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap (Is N)) (TauCeti.mextDeriv GM)) 0 +
        (Scales.rc (Is N).P)⁻¹ ^ 3 • chartReading ΨB (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap (Is N)) EM) 0 := by
      rw [← smul_add]
      congr 1
    rw [e2]
    have hm := (c4 0 h0).2
    refine (sblo_formNorm_le hA'0 hm _).trans ?_
    have hn := norm_add_le ((Scales.rc (Is N).P)⁻¹ ^ 3 • chartReading ΨB
        (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap (Is N)) (TauCeti.mextDeriv GM)) 0)
      ((Scales.rc (Is N).P)⁻¹ ^ 3 • chartReading ΨB (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap (Is N)) EM) 0)
    calc cc * ‖_‖ ≤ cc * (Ke * S.err + Ke * S.err) := mul_le_mul_of_nonneg_left (hn.trans (add_le_add ha hb)) hcc0
      _ = cc * (Ke + Ke) * S.err := by ring

end Approx
end EinsteinSmallDiameter
