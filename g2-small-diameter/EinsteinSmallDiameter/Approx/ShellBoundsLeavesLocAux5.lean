import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDefs
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesLocAux3
import EinsteinSmallDiameter.Approx.ShellSplitAux
import EinsteinSmallDiameter.Approx.AtlasPartsAux4
import EinsteinSmallDiameter.Approx.ShellReduceAux7

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

/-!
# Helpers for `ShellBoundsLeavesLoc.lean`, part 5: `sblo_loc_smul`

Affine sub-charts `v ↦ Φ(y₀ + a v)` (`sblo_aff_chart`, `sblo_holder_aff_le`) and the localisation of a product with a
cut-off: `sblo_loc_smul_aux` (sub-chart `v ↦ Φ((1-a)x + a v)`, `a = min(c(A),1)/4`, band bound of `g` there, Leibniz rule
`norm_iteratedFDeriv_smul_le`, `ShellReduceAux7.holder_of_jets`).
-/


namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

section Holder
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem sblo_iteratedFDeriv_aff (f : E7 → F) (y₀ : E7) {a : ℝ} (ha : 0 < a) (i : ℕ) (v : E7) :
    iteratedFDeriv ℝ i (fun v => f (y₀ + a • v)) v = a ^ i • iteratedFDeriv ℝ i f (y₀ + a • v) := by
  have h := iteratedFDeriv_comp_dilation a ha (fun w => f (y₀ + w)) i v
  rw [iteratedFDeriv_comp_add_left] at h
  exact h

theorem sblo_holder_aff_le (f : E7 → F) (j : ℕ) (y₀ : E7) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hmap : ∀ v ∈ ball (0 : E7) 1, y₀ + a • v ∈ ball (0 : E7) 1) :
    holderENormOn j 0 (ball 0 1) (fun v => f (y₀ + a • v)) ≤ holderENormOn j 0 (ball 0 1) f := by
  unfold holderENormOn
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) ?_
  · refine iSup₂_le fun v hv => ?_
    rw [sblo_iteratedFDeriv_aff f y₀ ha, enorm_smul]
    have : ‖a ^ i‖ₑ ≤ 1 := by
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
      exact ENNReal.ofReal_le_one.2 (pow_le_one₀ ha.le ha1)
    calc _ ≤ 1 * ‖iteratedFDeriv ℝ i f (y₀ + a • v)‖ₑ := by gcongr
      _ = _ := one_mul _
      _ ≤ _ := le_biSup (fun q => ‖iteratedFDeriv ℝ i f q‖ₑ) (hmap v hv)
  · refine holder_domRestrict_le fun v hv w hw => ?_
    rw [sblo_iteratedFDeriv_aff f y₀ ha, sblo_iteratedFDeriv_aff f y₀ ha, edist_eq_enorm_sub,
      ← smul_sub, enorm_smul, ← edist_eq_enorm_sub]
    have h1 := edist_le_holder_domRestrict (α := 0) (s := ball 0 1) (iteratedFDeriv ℝ j f) (hmap v hv) (hmap w hw)
    have : ‖a ^ j‖ₑ ≤ 1 := by
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
      exact ENNReal.ofReal_le_one.2 (pow_le_one₀ ha.le ha1)
    simp only [NNReal.coe_zero, ENNReal.rpow_zero, mul_one] at h1 ⊢
    calc _ ≤ 1 * edist (iteratedFDeriv ℝ j f (y₀ + a • v)) (iteratedFDeriv ℝ j f (y₀ + a • w)) := by gcongr
      _ ≤ _ := by rw [one_mul]; exact h1

end Holder


theorem sblo_aff_chart {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M]
    (Φ : E7 → M) (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) (y₀ : E7) (a : ℝ) :
    ContMDiff 𝓘₇ 𝓘₇ ∞ (fun v => Φ (y₀ + a • v)) ∧
      ∀ {k : ℕ} (om : TauCeti.RoughForm 𝓘₇ M ℝ k) (v : E7),
        chartReading (fun v => Φ (y₀ + a • v)) om v = a ^ k • chartReading Φ om (y₀ + a • v) := by
  have hσs : ContDiff ℝ ∞ (fun v : E7 => y₀ + a • v) := by fun_prop
  refine ⟨hΦ.comp (contMDiff_iff_contDiff.2 hσs), fun {k} om v => ?_⟩
  have hΦd : MDifferentiableAt 𝓘₇ 𝓘₇ Φ (y₀ + a • v) := hΦ.mdifferentiableAt (by simp)
  have hσd : MDifferentiableAt 𝓘₇ 𝓘₇ (fun v : E7 => y₀ + a • v) v :=
    (contMDiff_iff_contDiff.2 hσs).mdifferentiableAt (by simp)
  have hc := mfderiv_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := 𝓘₇) v hΦd hσd
  have hfd : fderiv ℝ (fun v : E7 => y₀ + a • v) v = a • ContinuousLinearMap.id ℝ E7 :=
    (((hasFDerivAt_id v).const_smul a).const_add y₀).fderiv
  have hmf : mfderiv 𝓘₇ 𝓘₇ (fun v : E7 => y₀ + a • v) v = a • ContinuousLinearMap.id ℝ E7 := by
    rw [mfderiv_eq_fderiv]; exact hfd
  have h1 : @Eq (E7 →L[ℝ] E7) (mfderiv 𝓘₇ 𝓘₇ (fun v => Φ (y₀ + a • v)) v)
      ((mfderiv 𝓘₇ 𝓘₇ Φ (y₀ + a • v)).comp (a • ContinuousLinearMap.id ℝ E7)) := by
    have := hc
    rw [hmf] at this
    exact this
  show pullAlt (mfderiv 𝓘₇ 𝓘₇ (fun v => Φ (y₀ + a • v)) v) (om (Φ (y₀ + a • v))) =
    a ^ k • pullAlt (mfderiv 𝓘₇ 𝓘₇ Φ (y₀ + a • v)) (om (Φ (y₀ + a • v)))
  rw [h1]
  exact sblo_pullAlt_comp_smul _ _ _


variable (I : ConstructionInput)

theorem sblo_loc_smul_aux {Kg Kf c : ℝ → ℝ} {lo lo' hi : ℝ} {k : ℕ}
    (g : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k) (f : CoreCover I.P I.AH → ℝ) (j : ℕ) (hj : j ≤ 3)
    {e : ℝ} (he : 0 ≤ e) (hgs : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ g) (hfs : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ f)
    (hg : CoreChartSmall I Kg lo' hi g j e)
    (hsupp : ∀ q : CoreCover I.P I.AH, I.P.gs * I.AH.r q.1.2 < lo → f q = 0) (hc : ∀ A, 0 < c A)
    (hmargin : ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), CoreAdmB I 0 hi Φ s A → ∀ p ∈ ball (0 : E7) 1,
      lo ≤ I.P.gs * I.AH.r (Φ p).1.2 → ∀ p' ∈ ball (0 : E7) 1, ‖p' - p‖ < c A →
      lo' ≤ I.P.gs * I.AH.r (Φ p').1.2)
    (hf : ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), CoreAdmB I 0 hi Φ s A → ∀ p ∈ ball (0 : E7) 1,
      ∀ m ≤ j, ‖iteratedFDeriv ℝ m (fun v ↦ f (Φ v)) p‖ ≤ Kf A) :
    ∃ K' : ℝ → ℝ, (∀ A, 0 ≤ K' A) ∧ CoreChartSmall I K' 0 hi (fun q ↦ f q • g q) j e := by
  refine ⟨fun A => (j + 3) * (2 ^ j * max 0 (Kf A) * (4 / min (c A) 1) ^ j * max 0 (Kg A)), fun A => ?_, ?_⟩
  · have := hc A
    have : 0 < min (c A) 1 := lt_min this one_pos
    positivity
  intro Φ s A hs hΦs hreg hphi hmet hpos
  have hadm : CoreAdmB I 0 hi Φ s A := ⟨hs, hΦs.contMDiffOn, hreg, hphi, hmet, hpos⟩
  set c' : ℝ := min (c A) 1 with hc'
  have hc'0 : 0 < c' := lt_min (hc A) one_pos
  have hc'1 : c' ≤ 1 := min_le_right _ _
  have hc'c : c' ≤ c A := min_le_left _ _
  set a : ℝ := c' / 4 with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 4 := by rw [ha]; linarith
  set F : E7 → ℝ := fun p => f (Φ p) with hF
  set G : E7 → Alt k := fun p => s⁻¹ ^ k • chartReading Φ g p with hG
  have hFs : ContDiff ℝ ∞ F := contMDiff_iff_contDiff.1 (hfs.comp hΦs)
  have hGs : ContDiff ℝ ∞ G := (ss_contDiff_chartReading Φ hΦs g hgs).const_smul _
  have hread : (fun p => s⁻¹ ^ k • chartReading Φ (fun q ↦ f q • g q) p) = fun p => F p • G p := by
    funext p
    have : chartReading Φ (fun q ↦ f q • g q) p = f (Φ p) • chartReading Φ g p := by
      unfold chartReading
      ext v; rfl
    rw [this, hG, hF, smul_comm]
  set Mf : ℝ := max 0 (Kf A) with hMf
  set Mg : ℝ := max 0 (Kg A) with hMg
  set B : ℝ := 2 ^ j * Mf * a⁻¹ ^ j * (Mg * e) with hB
  have hB0 : 0 ≤ B := by positivity
  have hKB : (j + 3) * (2 ^ j * max 0 (Kf A) * (4 / min (c A) 1) ^ j * max 0 (Kg A)) * e = (j + 3) * B := by
    rw [hB, ha, inv_div]; ring
  have hjet : ∀ i ≤ j, ∀ x ∈ ball (0 : E7) 1, ‖iteratedFDeriv ℝ i (fun p => F p • G p) x‖ ≤ B := by
    intro i hi x hx
    by_cases hx0 : I.P.gs * I.AH.r (Φ x).1.2 < lo
    · have hV : IsOpen {p : E7 | I.P.gs * I.AH.r (Φ p).1.2 < lo} :=
        isOpen_lt (continuous_const.mul (I.AH.r_continuous.comp (continuous_snd.comp
          (continuous_subtype_val.comp hΦs.continuous)))) continuous_const
      have h0 : EqOn (fun p => F p • G p) (fun _ => (0 : Alt k)) {p : E7 | I.P.gs * I.AH.r (Φ p).1.2 < lo} := by
        intro p hp
        simp only [hF, hsupp (Φ p) hp, zero_smul]
      rw [sblo_iteratedFDeriv_congr hV h0 i hx0]
      simp [hB0]
    · have hx0 := not_lt.1 hx0
      -- sub-chart
      set y₀ : E7 := (1 - a) • x with hy₀
      have hmap : ∀ v ∈ ball (0 : E7) 1, y₀ + a • v ∈ ball (0 : E7) 1 := by
        intro v hv
        rw [mem_ball_zero_iff] at hv hx ⊢
        calc ‖y₀ + a • v‖ ≤ ‖y₀‖ + ‖a • v‖ := norm_add_le _ _
          _ = (1 - a) * ‖x‖ + a * ‖v‖ := by
            rw [hy₀, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ha0.le]
          _ < 1 := by nlinarith
      have haffx : y₀ + a • x = x := by
        rw [hy₀, ← add_smul]; simp
      obtain ⟨hΨs, hΨr⟩ := sblo_aff_chart Φ hΦs y₀ a
      have hmarg : ∀ v ∈ ball (0 : E7) 1, lo' ≤ I.P.gs * I.AH.r (Φ (y₀ + a • v)).1.2 := by
        intro v hv
        refine hmargin Φ s A hadm x hx hx0 _ (hmap v hv) ?_
        have : y₀ + a • v - x = a • (v - x) := by
          rw [hy₀, smul_sub, sub_smul, one_smul]; abel
        rw [this, norm_smul, Real.norm_of_nonneg ha0.le]
        have hv' : ‖v - x‖ < 2 := by
          calc ‖v - x‖ ≤ ‖v‖ + ‖x‖ := norm_sub_le _ _
            _ < 2 := by
              rw [mem_ball_zero_iff] at hv hx; linarith
        calc a * ‖v - x‖ < a * 2 := by gcongr
          _ ≤ c A := by rw [ha]; linarith
      have hreadΨ : ∀ {m : ℕ} (om' : TauCeti.RoughForm 𝓘₇ (CoreCover I.P I.AH) ℝ m) (v : E7),
          (a * s)⁻¹ ^ m • chartReading (fun v => Φ (y₀ + a • v)) om' v =
            s⁻¹ ^ m • chartReading Φ om' (y₀ + a • v) := by
        intro m om' v
        rw [hΨr om' v, smul_smul]; congr 1
        rw [mul_inv, mul_pow, mul_comm, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha0.ne', one_pow, one_mul]
      have hphi' : holderENormOn 3 0 (ball 0 1)
          (fun p ↦ (a * s)⁻¹ ^ 3 • chartReading (fun v => Φ (y₀ + a • v)) (phiProd I.P I.AH) p) ≤
          ENNReal.ofReal A := by
        have e1 : (fun p ↦ (a * s)⁻¹ ^ 3 • chartReading (fun v => Φ (y₀ + a • v)) (phiProd I.P I.AH) p) =
            fun p => (fun y => s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) y) (y₀ + a • p) :=
          funext fun p => hreadΨ _ p
        rw [e1]
        have h1 := sblo_holder_aff_le (F := Alt 3) (fun y => s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) y) 3 y₀
          ha0 (by linarith) hmap
        exact h1.trans hphi
      have hbound := hg (fun v => Φ (y₀ + a • v)) (a * s) A (mul_pos ha0 hs) hΨs
        (fun p hp => by
          obtain ⟨_, h2, h3⟩ := hreg _ (hmap p hp)
          exact ⟨hmarg p hp, h2, le_trans (by nlinarith) h3⟩)
        hphi'
        (fun p hp v => by rw [hreadΨ]; exact hmet _ (hmap p hp) v)
        (fun p hp => by rw [hreadΨ]; exact hpos _ (hmap p hp))
      have hG' : (fun p => (a * s)⁻¹ ^ k • chartReading (fun v => Φ (y₀ + a • v)) g p) =
          fun p => G (y₀ + a • p) := funext fun p => hreadΨ g p
      rw [hG'] at hbound
      have hGb : ∀ m ≤ j, ‖iteratedFDeriv ℝ m G x‖ ≤ a⁻¹ ^ j * (Mg * e) := by
        intro m hm
        have h1 := (AtlasPartsAux4.apa4_it_le j 0 (s := ball 0 1) (fun p => G (y₀ + a • p)) hm hx).trans hbound
        have hKg : Kg A * e ≤ Mg * e := mul_le_mul_of_nonneg_right (le_max_right _ _) he
        have h2 : ‖iteratedFDeriv ℝ m (fun p => G (y₀ + a • p)) x‖ ≤ Mg * e := by
          rw [← ofReal_norm_eq_enorm] at h1
          have := (ENNReal.ofReal_le_ofReal hKg)
          exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_left _ _) he)).1 (h1.trans this)
        rw [sblo_iteratedFDeriv_aff G y₀ ha0, haffx, norm_smul, Real.norm_of_nonneg (by positivity)] at h2
        have ha1' : 1 ≤ a⁻¹ := one_le_inv₀ ha0 |>.2 (by linarith)
        calc ‖iteratedFDeriv ℝ m G x‖ = a⁻¹ ^ m * (a ^ m * ‖iteratedFDeriv ℝ m G x‖) := by
              rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha0.ne', one_pow, one_mul]
          _ ≤ a⁻¹ ^ m * (Mg * e) := by gcongr
          _ ≤ a⁻¹ ^ j * (Mg * e) := by
              gcongr
      have hleib := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (N := ∞) hFs hGs x (n := i) (by exact_mod_cast le_top)
      refine hleib.trans ?_
      have hterm : ∀ m ∈ Finset.range (i + 1), (i.choose m : ℝ) * ‖iteratedFDeriv ℝ m F x‖ *
          ‖iteratedFDeriv ℝ (i - m) G x‖ ≤ (i.choose m : ℝ) * (Mf * (a⁻¹ ^ j * (Mg * e))) := by
        intro m hm
        have hmi : m ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
        have h1 : ‖iteratedFDeriv ℝ m F x‖ ≤ Mf :=
          (hf Φ s A hadm x hx m (hmi.trans hi)).trans (le_max_right _ _)
        have h2 := hGb (i - m) (by omega)
        rw [mul_assoc]
        gcongr
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      have hsum : (∑ m ∈ Finset.range (i + 1), (i.choose m : ℝ)) = 2 ^ i := by
        exact_mod_cast Nat.sum_range_choose i
      rw [hsum, hB]
      have h2 : (2 : ℝ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hi
      have hnn : 0 ≤ Mf * (a⁻¹ ^ j * (Mg * e)) := by positivity
      calc (2 : ℝ) ^ i * (Mf * (a⁻¹ ^ j * (Mg * e))) ≤ 2 ^ j * (Mf * (a⁻¹ ^ j * (Mg * e))) :=
            mul_le_mul_of_nonneg_right h2 hnn
        _ = _ := by ring
  have h3 := ShellReduceAux7.holder_of_jets (s := ball (0 : E7) 1) (f := fun p => F p • G p) (j := j) hB0 hjet
  rw [hread]
  rw [hKB]
  exact h3

end Approx
end EinsteinSmallDiameter
