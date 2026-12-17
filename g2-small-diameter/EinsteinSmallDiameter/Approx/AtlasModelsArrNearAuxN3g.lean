import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN3f
import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN3c
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxC4
import EinsteinSmallDiameter.Approx.BulkTorsionAssembly
import EinsteinSmallDiameter.Approx.AtlasCptAux1

/-!
# Near-plane coframe, file g: (S) `N3Src` from the content of `arrN_theta` (`N3Theta`) — assembly of file f

`n3_src (hθ : N3Theta …) : N3Src …`.  `N3Theta` is the conclusion of the lemma `arrN_theta` (`ArrNear2`), written out (this
file cannot import `ArrNear2`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear
namespace N3

open Construction Existence Nil Models BulkTorsion ShellReduceAux

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- The conclusion of `arrN_theta`, written out. -/
def N3Theta (hI : FamilyScales Is) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) : Prop :=
  ∃ (N₁ : ℕ) (Kθ : ℝ), 0 ≤ Kθ ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm,
        ContDiffOn ℝ 4 (traErr (Is (k + Sf.N₀)) (traPhi (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v) (hiS hI Sf k p₀))
          (ball 0 (13 / 10 * (arrM hI Sf k p₀ fr).rad v)) ∧
        ∀ y ∈ ball (0 : E7) (13 / 10 * (arrM hI Sf k p₀ fr).rad v), ∀ j ≤ 3,
          ‖iteratedFDeriv ℝ j (traErr (Is (k + Sf.N₀)) (traPhi (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v)
            (hiS hI Sf k p₀)) y‖ ≤
            Kθ * (hiErr Sf k + (Is (k + Sf.N₀)).P.gs /
              (hiS hI Sf k p₀ * (arrM hI Sf k p₀ fr).rad v ^ (j + 1)))

/-- `hiErr ≤ 1`. -/
theorem n3_hiErr_le_one (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) : hiErr Sf k ≤ 1 := by
  unfold hiErr famRatio
  have hL := (Is (k + Sf.N₀)).P.LT_pos
  have h4 := whn_4LT hI (k + Sf.N₀)
  have hLb : 0 < Scales.Lb (Is (k + Sf.N₀)).P := by linarith
  refine Real.rpow_le_one (div_nonneg hL.le hLb.le) ?_ (by norm_num)
  rw [div_le_one hLb]; linarith

/-- The cofr map of a chart is unchanged by a translation of the source. -/
theorem n3_cofrMap_shift (I : ConstructionInput) (Ψ Φ : E7 → BulkCover I.D) (v q : E7)
    (hev : Ψ =ᶠ[nhds q] fun q' => Φ (q' - v)) (hΦ : MDifferentiableAt 𝓘₇ 𝓘₇ Φ (q - v)) :
    cofrMap I Ψ q = cofrMap I Φ (q - v) := by
  have hτ : HasFDerivAt (fun q' : E7 => q' - v) (ContinuousLinearMap.id ℝ E7) q := (hasFDerivAt_id q).sub_const v
  have hpt : Ψ q = Φ (q - v) := hev.self_of_nhds
  have hmd : (mfderiv 𝓘₇ 𝓘₇ Ψ q : E7 →L[ℝ] E7) = (mfderiv 𝓘₇ 𝓘₇ Φ (q - v) : E7 →L[ℝ] E7) := by
    rw [hev.mfderiv_eq]
    have := mfderiv_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := 𝓘₇) q (g := Φ) (f := fun q' : E7 => q' - v) hΦ
      hτ.differentiableAt.mdifferentiableAt
    rw [show (fun q' : E7 => Φ (q' - v)) = Φ ∘ (fun q' : E7 => q' - v) from rfl, this, mfderiv_eq_fderiv, hτ.fderiv]
    rfl
  have key : ∀ (a b : BulkCover I.D) (A B : E7 →L[ℝ] E7), a = b → A = B → (cofr I a).comp A = (cofr I b).comp B := by
    rintro a b A B rfl rfl; rfl
  exact key _ _ _ _ hpt hmd


set_option maxHeartbeats 1600000 in
/-- **(S) from the content of `arrN_theta`.** -/
theorem n3_src (hI : FamilyScales Is) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) (hθ : N3Theta hI C K Kt Cp) :
    N3Src hI C K Kt Cp := by
  obtain ⟨N₁θ, Kθ, hKθ, hth⟩ := hθ
  obtain ⟨N₁g, Cg, hCg, hgch⟩ := arrG_chart hI C K Kt Cp
  obtain ⟨R₁f, hR₁f, hRe⟩ := hI.R_eq
  set G : ℝ := 1 / (25 * R₁f) with hG
  set Kb : ℝ := Kθ * (1 + G) with hKb
  have hG0 : 0 ≤ G := by positivity
  have hKb0 : 0 ≤ Kb := by positivity
  set K₂ : ℝ := 26 / 5 * (12 * (Kb + 1)) with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  obtain ⟨N₁n, hnum⟩ := hiC_num hI K₂ hK₂0.le
  obtain ⟨Ne, hε⟩ := bt_eps_small hI 1 one_pos
  refine ⟨max (max N₁θ N₁g) (max N₁n ⌈Ne⌉₊), 4 * (Kb + 13), by linarith, fun Sf hT k p₀ fr Rm hA v hv => ?_⟩
  have hN : max (max N₁θ N₁g) (max N₁n ⌈Ne⌉₊) ≤ Sf.N₀ := hT.2.2.2
  have hTθ : TailHyp C K Kt Cp N₁θ Sf := ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (by omega) hN⟩
  have hTg : TailHyp C K Kt Cp N₁g Sf := ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (by omega) hN⟩
  have hNn : N₁n ≤ Sf.N₀ := le_trans (by omega) hN
  have hNe : Ne ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
    have h1 : ⌈Ne⌉₊ ≤ k + Sf.N₀ := le_trans (by omega) (le_trans hN (Nat.le_add_left _ _))
    exact (Nat.le_ceil Ne).trans (by exact_mod_cast h1)
  obtain ⟨hθc, hθj⟩ := hth Sf hTθ k p₀ fr Rm hA v hv
  obtain ⟨-, hgc⟩ := hgch Sf hTg k p₀ fr Rm hA
  set P := (Is (k + Sf.N₀)).P with hP
  set s := hiS hI Sf k p₀ with hsdef
  set r := (arrM hI Sf k p₀ fr).rad v with hrdef
  have hs0 : 0 < s := (hi_scale hI Sf k p₀).pos
  have hRm2 : 2 ≤ Rm := hA.2.1
  have hRm0 : 0 < Rm := by linarith
  obtain ⟨hr1, hr2⟩ := n3_rad_bounds (arrM hI Sf k p₀ fr) (by linarith) hv
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr1
  have hdom : ∀ u : E7, ‖u‖ < 13 / 10 * r → ((1 : ℝ), arrCentre (Is (k + Sf.N₀)) p₀ fr s v) ∈
      TauCeti.flowDomain (hVec (Is (k + Sf.N₀)) (s • v16 (afVec fr.F u))) := fun u hu =>
    ((hgc v hv).2 u (by nlinarith)).1 1 ⟨zero_le_one, le_rfl⟩
  -- smallness of `m̃ s`
  have hsLb : s ≤ Scales.Lb P := by
    have := hA.2.2.2.2
    nlinarith
  have hRX : Rm ≤ hiRX Sf k := hA.2.2.1
  have hRX0 : 0 ≤ hiRX Sf k := by linarith
  obtain ⟨-, -, hK2⟩ := hnum Sf hNn k s Rm hs0 hsLb (by linarith) (by linarith)
  obtain ⟨hε0, hε3, -⟩ := hε (k + Sf.N₀) hNe
  have hlog : 0 ≤ Scales.ε P * Real.log (1 / Scales.ε P) * Rm := by
    have : 0 ≤ Real.log (1 / Scales.ε P) :=
      Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
    positivity
  have hmt0 : 0 ≤ Scales.mt P * s := mul_nonneg (abx_mt_nonneg P) hs0.le
  have hRm3 : 8 ≤ Rm ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hRm2 3
    norm_num at this; linarith
  have hm : 26 / 5 * (Scales.mt P * s) ≤ 1 / (12 * (Kb + 1)) := by
    have h1 : K₂ * (Rm ^ 3 * (Scales.mt P * s)) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hK₂0.le) hK2
      have : 0 ≤ Rm ^ 3 * (Scales.ε P * Real.log (1 / Scales.ε P) * Rm) := by positivity
      nlinarith
    have h2 : K₂ * (8 * (Scales.mt P * s)) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hK₂0.le) h1
      exact mul_le_mul_of_nonneg_right hRm3 hmt0
    have h3 : 0 < 12 * (Kb + 1) := by positivity
    rw [le_div_iff₀ h3]
    rw [hK₂] at h2
    nlinarith
  -- the jets of `traErr` in the form `Kb r⁻¹^j`
  have hgsr : P.gs / (s * r) ≤ G := by
    have hRe' : P.R = R₁f * P.gs := hRe (k + Sf.N₀)
    have h1 : 50 * P.R * Rm ≤ s := hA.2.2.2.1
    have h2 : 1 / (2 * Rm) ≤ r := hr1
    have hgs := P.gs_pos
    have hq : 25 * R₁f * P.gs = (50 * (R₁f * P.gs) * Rm) * (1 / (2 * Rm)) := by
      have : Rm ≠ 0 := hRm0.ne'
      field_simp
      norm_num
    have h3 : 25 * R₁f * P.gs ≤ s * r := by
      calc 25 * R₁f * P.gs = (50 * (R₁f * P.gs) * Rm) * (1 / (2 * Rm)) := hq
        _ ≤ s * r := by
          rw [← hRe']
          exact mul_le_mul h1 h2 (by positivity) hs0.le
    rw [div_le_iff₀ (by positivity), hG]
    field_simp
    nlinarith
  have hθj' : ∀ y ∈ ball (0 : E7) (13 / 10 * r), ∀ j ≤ 3,
      ‖iteratedFDeriv ℝ j (traErr (Is (k + Sf.N₀)) (traPhi (Is (k + Sf.N₀)) p₀ fr s v) s) y‖ ≤ Kb * r⁻¹ ^ j := by
    intro y hy j hj
    refine (hθj y hy j hj).trans ?_
    have hr1' : 1 ≤ r⁻¹ := by rw [one_le_inv₀ hr0]; exact hr2
    have hp1 : 1 ≤ r⁻¹ ^ j := one_le_pow₀ hr1'
    have hh := n3_hiErr_le_one hI Sf k
    have hX : P.gs / (s * r ^ (j + 1)) = (P.gs / (s * r)) * r⁻¹ ^ j := by
      rw [pow_succ, inv_pow]; field_simp
    rw [hX]
    have hX2 : P.gs / (s * r) * r⁻¹ ^ j ≤ G * r⁻¹ ^ j := mul_le_mul_of_nonneg_right hgsr (by positivity)
    have : hiErr Sf k + P.gs / (s * r) * r⁻¹ ^ j ≤ (1 + G) * r⁻¹ ^ j := by nlinarith
    calc Kθ * (hiErr Sf k + P.gs / (s * r) * r⁻¹ ^ j) ≤ Kθ * ((1 + G) * r⁻¹ ^ j) :=
          mul_le_mul_of_nonneg_left this hKθ
      _ = Kb * r⁻¹ ^ j := by rw [hKb]; ring
  -- the generic statement
  have hgen := n3_src_gen (Is (k + Sf.N₀)) p₀ fr v hs0 hr0 hr2 hKb0 hdom (hθc.of_le (by norm_num)) hθj' hm
  obtain ⟨hMc, hMj, hMl⟩ := hgen
  -- transport to `arrUp`
  set Ψ := arrUp (Is (k + Sf.N₀)) p₀ fr s (arrM hI Sf k p₀ fr) v with hΨ
  set Φ := traPhi (Is (k + Sf.N₀)) p₀ fr s v with hΦ
  have hΨeq : ∀ q' ∈ ball v (13 / 10 * r), Ψ q' = Φ (q' - v) := by
    intro q' hq'
    have : ‖q' - v‖ ≤ 13 / 10 * r := by
      have := (mem_ball_iff_norm.1 hq').le; exact this
    show bulkChartUp _ _ s (afVec fr.F (sqBall (13 / 10 * r) (q' - v))) = _
    rw [acpt_sqBall_eq (by positivity) this]
    rfl
  have hΦsm : ∀ y : E7, ‖y‖ < 13 / 10 * r → MDifferentiableAt 𝓘₇ 𝓘₇ Φ y := fun y hy =>
    ((n3_src_erow (Is (k + Sf.N₀)) p₀ fr hs0 v hdom y hy).2.2 y hy).mdifferentiableAt (by simp)
  have hshift : ∀ q ∈ ball v (13 / 10 * r), cofrMap (Is (k + Sf.N₀)) Ψ q = cofrMap (Is (k + Sf.N₀)) Φ (q - v) := by
    intro q hq
    refine n3_cofrMap_shift _ Ψ Φ v q ?_ (hΦsm _ (mem_ball_iff_norm.1 hq))
    filter_upwards [isOpen_ball.mem_nhds hq] with q' hq' using hΨeq q' hq'
  have hMeq : ∀ q ∈ ball v (13 / 10 * r), s⁻¹ • cofrMap (Is (k + Sf.N₀)) Ψ q =
      (fun y => s⁻¹ • cofrMap (Is (k + Sf.N₀)) Φ y) (q - v) := fun q hq => by
    simp only [hshift q hq]
  have hmapsv : ∀ q ∈ ball v (13 / 10 * r), q - v ∈ ball (0 : E7) (13 / 10 * r) := fun q hq => by
    rw [mem_ball_zero_iff]; exact mem_ball_iff_norm.1 hq
  refine ⟨?_, fun q hq j hj => ?_, fun q hq w => ?_⟩
  · refine (hMc.comp ((contDiff_id.sub contDiff_const : ContDiff ℝ ∞ (fun q : E7 => q - v)).of_le (by norm_num)).contDiffOn
      hmapsv).congr (fun q hq => hMeq q hq)
  · have heq : (fun q' => s⁻¹ • cofrMap (Is (k + Sf.N₀)) Ψ q') =ᶠ[nhds q]
        fun q' => (fun y => s⁻¹ • cofrMap (Is (k + Sf.N₀)) Φ y) (-v + (1 : ℝ) • q') := by
      filter_upwards [isOpen_ball.mem_nhds hq] with q' hq'
      rw [hMeq q' hq']
      simp [sub_eq_add_neg, add_comm]
    rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
    refine (iter_affine (fun y => s⁻¹ • cofrMap (Is (k + Sf.N₀)) Φ y) (-v) one_ne_zero j q).trans ?_
    simp only [abs_one, one_pow, mul_one]
    exact hMj _ (by simpa [sub_eq_add_neg, add_comm] using hmapsv q hq) j hj
  · rw [hMeq q hq]
    exact hMl _ (hmapsv q hq) w

end N3
end ArrNear
end Approx
end EinsteinSmallDiameter
