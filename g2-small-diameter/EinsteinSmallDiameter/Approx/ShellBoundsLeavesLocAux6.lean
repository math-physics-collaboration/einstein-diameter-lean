import EinsteinSmallDiameter.Approx.ShellBoundsLeavesLocAux5

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

/-!
# Helpers for `ShellBoundsLeavesLoc.lean`, part 6: generic Leibniz rule for `d(F•R)`

`sbloB k : (E7 →L ℝ) →L Alt k →L Alt (k+1)`, `ℓ, w ↦ alternatizeUncurryFin (ℓ.smulRight w)`; identity
`extDeriv (F•R) = F•extDeriv R + sbloB (dF) R` and the jet bound for `F•Gd + s⁻¹•sbloB (dF) G`.
-/

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil

section Gen
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The wedge-with-a-1-form map, as a bilinear map (linear structure), generic in `E`. -/
noncomputable def sbloBLg (k : ℕ) : (E →L[ℝ] ℝ) →ₗ[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] (E [⋀^Fin (k + 1)]→L[ℝ] ℝ) :=
  LinearMap.mk₂ ℝ (fun l w => ContinuousAlternatingMap.alternatizeUncurryFin (l.smulRight w))
    (fun l₁ l₂ w => by
      rw [show (l₁ + l₂).smulRight w = l₁.smulRight w + l₂.smulRight w by ext; simp; try ring,
        ContinuousAlternatingMap.alternatizeUncurryFin_add])
    (fun c l w => by
      rw [show (c • l).smulRight w = c • l.smulRight w by ext; simp; try ring,
        ContinuousAlternatingMap.alternatizeUncurryFin_smul])
    (fun l w₁ w₂ => by
      rw [show l.smulRight (w₁ + w₂) = l.smulRight w₁ + l.smulRight w₂ by ext; simp; try ring,
        ContinuousAlternatingMap.alternatizeUncurryFin_add])
    (fun c l w => by
      rw [show l.smulRight (c • w) = c • l.smulRight w by ext; simp; try ring,
        ContinuousAlternatingMap.alternatizeUncurryFin_smul])

theorem sbloBLg_apply (k : ℕ) (l : E →L[ℝ] ℝ) (w : E [⋀^Fin k]→L[ℝ] ℝ) :
    sbloBLg k l w = ContinuousAlternatingMap.alternatizeUncurryFin (l.smulRight w) := rfl

theorem sbloBLg_bound (k : ℕ) (l : E →L[ℝ] ℝ) (w : E [⋀^Fin k]→L[ℝ] ℝ) :
    ‖sbloBLg k l w‖ ≤ ((k : ℝ) + 1) * ‖l‖ * ‖w‖ := by
  rw [sbloBLg_apply]
  have h := ContinuousAlternatingMap.norm_alternatizeUncurryFin_le (l.smulRight w)
  rw [ContinuousLinearMap.norm_smulRight_apply] at h
  simpa [mul_assoc] using h

theorem sblo_extDeriv_smul {k : ℕ} {F : E → ℝ} {R : E → (E [⋀^Fin k]→L[ℝ] ℝ)} {x : E}
    (hF : DifferentiableAt ℝ F x) (hR : DifferentiableAt ℝ R x) :
    extDeriv (fun p => F p • R p) x = F x • extDeriv R x + sbloBLg k (fderiv ℝ F x) (R x) := by
  unfold extDeriv
  rw [fderiv_fun_smul hF hR, ContinuousAlternatingMap.alternatizeUncurryFin_add,
    ContinuousAlternatingMap.alternatizeUncurryFin_smul]
  rfl

/-- Generic Leibniz bound for a pointwise-bounded bilinear map into `Y`. -/
theorem sblo_leibB {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (B0 : (E →L[ℝ] ℝ) →ₗ[ℝ] X →ₗ[ℝ] Y) (β : ℝ) (hβ : 0 ≤ β)
    (hB : ∀ l w, ‖B0 l w‖ ≤ β * ‖l‖ * ‖w‖) {f : E → (E →L[ℝ] ℝ)} {g : E → X}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => B0 (f y) (g y)) x‖ ≤
      β * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  let B : (E →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] Y := LinearMap.mkContinuous₂ B0 β (fun l w => by
    have := hB l w; linarith)
  have hBn : ‖B‖ ≤ β := LinearMap.mkContinuous₂_norm_le _ hβ _
  have h1 := B.norm_iteratedFDeriv_le_of_bilinear hf hg x (n := n) (by exact_mod_cast le_top)
  refine h1.trans ?_
  exact mul_le_mul_of_nonneg_right hBn (Finset.sum_nonneg (fun _ _ => by positivity))

theorem sblo_jet_gen {k : ℕ} {s : ℝ} (hs : 0 < s) {F : E → ℝ} {G : E → (E [⋀^Fin k]→L[ℝ] ℝ)}
    {Gd : E → (E [⋀^Fin (k + 1)]→L[ℝ] ℝ)} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hGd : ContDiff ℝ ∞ Gd) (x : E) (i : ℕ) {M0 M1 MG MGd : ℝ} (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    (hMG : 0 ≤ MG) (hMGd : 0 ≤ MGd)
    (hF0 : ∀ m ≤ i, ‖iteratedFDeriv ℝ m F x‖ ≤ M0)
    (hF1 : ∀ m, 1 ≤ m → m ≤ i + 1 → ‖iteratedFDeriv ℝ m F x‖ ≤ M1)
    (hG0 : ∀ m ≤ i, ‖iteratedFDeriv ℝ m G x‖ ≤ MG)
    (hGd0 : ∀ m ≤ i, ‖iteratedFDeriv ℝ m Gd x‖ ≤ MGd) :
    ‖iteratedFDeriv ℝ i (fun p => F p • Gd p + s⁻¹ • sbloBLg k (fderiv ℝ F p) (G p)) x‖ ≤
      2 ^ i * (M0 * MGd) + s⁻¹ * (((k : ℝ) + 1) * (2 ^ i * (M1 * MG))) := by
  have hdF : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hT : ContDiff ℝ ∞ (fun p => sbloBLg k (fderiv ℝ F p) (G p)) := by
    -- bilinear in smooth data: use the continuous version inside generic spaces
    let B : (E →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin (k + 1)]→L[ℝ] ℝ) :=
      LinearMap.mkContinuous₂ (sbloBLg k) ((k : ℝ) + 1) (fun l w => by
        have := sbloBLg_bound k l w; linarith)
    exact B.isBoundedBilinearMap.contDiff.comp (hdF.prodMk hG)
  have h1 : ContDiff ℝ ∞ (fun p => F p • Gd p) := hF.smul hGd
  have h2 : ContDiff ℝ ∞ (fun p => s⁻¹ • sbloBLg k (fderiv ℝ F p) (G p)) := hT.const_smul _
  have hadd := iteratedFDeriv_add_apply (x := x) (i := i) (h1.contDiffAt.of_le (by exact_mod_cast le_top))
    (h2.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [show (fun p => F p • Gd p + s⁻¹ • sbloBLg k (fderiv ℝ F p) (G p)) =
    (fun p => F p • Gd p) + (fun p => s⁻¹ • sbloBLg k (fderiv ℝ F p) (G p)) from rfl, hadd]
  have hcs := iteratedFDeriv_const_smul_apply (x := x) (i := i) (a := s⁻¹)
    (f := fun p => sbloBLg k (fderiv ℝ F p) (G p)) (hT.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [show (fun p => s⁻¹ • sbloBLg k (fderiv ℝ F p) (G p)) =
    s⁻¹ • (fun p => sbloBLg k (fderiv ℝ F p) (G p)) from rfl, hcs]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hl := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (N := ∞) hF hGd x (n := i) (by exact_mod_cast le_top)
    refine hl.trans ?_
    have hterm : ∀ m ∈ Finset.range (i + 1), (i.choose m : ℝ) * ‖iteratedFDeriv ℝ m F x‖ *
        ‖iteratedFDeriv ℝ (i - m) Gd x‖ ≤ (i.choose m : ℝ) * (M0 * MGd) := by
      intro m hm
      have hmi : m ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      rw [mul_assoc]
      gcongr
      · exact hF0 m hmi
      · exact hGd0 (i - m) (by omega)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hsum : (∑ m ∈ Finset.range (i + 1), (i.choose m : ℝ)) = 2 ^ i := by
      exact_mod_cast Nat.sum_range_choose i
    rw [hsum]
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hs.le)
    have hl := sblo_leibB (sbloBLg k) ((k : ℝ) + 1) (by positivity) (sbloBLg_bound k) hdF hG x i
    refine hl.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hterm : ∀ m ∈ Finset.range (i + 1), (i.choose m : ℝ) * ‖iteratedFDeriv ℝ m (fderiv ℝ F) x‖ *
        ‖iteratedFDeriv ℝ (i - m) G x‖ ≤ (i.choose m : ℝ) * (M1 * MG) := by
      intro m hm
      have hmi : m ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      rw [mul_assoc, norm_iteratedFDeriv_fderiv]
      gcongr
      · exact hF1 (m + 1) (by omega) (by omega)
      · exact hG0 (i - m) (by omega)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hsum : (∑ m ∈ Finset.range (i + 1), (i.choose m : ℝ)) = 2 ^ i := by
      exact_mod_cast Nat.sum_range_choose i
    rw [hsum]

end Gen

variable (I : ConstructionInput)

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Explicit uniform constant of `sblo_loc_dsmul_u_aux` (independent of the construction input, `hi`, `ℓ`). -/
noncomputable def sbloKd (j k : ℕ) (Kg Kd Kf c : ℝ → ℝ) (Λ A : ℝ) : ℝ :=
  (j + 3) * (2 ^ j * (4 / min (max (c A) 0) 1) ^ j *
    (max 0 (Kf A) * (1 + max 0 Λ) * max 0 (Kd A) + ((k : ℝ) + 1) * max 0 (Kf A) * max 0 (Kg A)))

theorem sbloKd_nonneg (j k : ℕ) (Kg Kd Kf c : ℝ → ℝ) (Λ A : ℝ) : 0 ≤ sbloKd j k Kg Kd Kf c Λ A := by
  unfold sbloKd
  have : 0 ≤ min (max (c A) 0) 1 := le_min (le_max_right _ _) zero_le_one
  positivity

/-- Explicit uniform constant of `sblo_loc_smul_u_aux`. -/
noncomputable def sbloKs (j k : ℕ) (Kg Kf c : ℝ → ℝ) (A : ℝ) : ℝ :=
  (j + 3) * (2 ^ j * max 0 (Kf A) * (4 / min (max (c A) 0) 1) ^ j * max 0 (Kg A))

theorem sbloKs_nonneg (j k : ℕ) (Kg Kf c : ℝ → ℝ) (A : ℝ) : 0 ≤ sbloKs j k Kg Kf c A := by
  unfold sbloKs
  have : 0 ≤ min (max (c A) 0) 1 := le_min (le_max_right _ _) zero_le_one
  positivity

set_option maxHeartbeats 800000 in
theorem sblo_loc_dsmul_u_aux {Kg Kd Kf c : ℝ → ℝ} {lo lo' hi ℓ : ℝ} {k : ℕ}
    (Γ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k) (f : CoreCover I.P I.AH → ℝ) (j : ℕ) (hj : j ≤ 3)
    {e : ℝ} (he : 0 ≤ e) (hℓ : 0 < ℓ) (Λ : ℝ) (hΛ : max I.P.gs hi ≤ Λ * ℓ) (hΓs : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ Γ)
    (hfs : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ f)
    (hΓ : CoreChartSmall I Kg lo' hi Γ j (ℓ * e))
    (hdΓ : CoreChartSmall I Kd lo' hi (fun q ↦ atPoint (k := k + 1) (TauCeti.mextDeriv Γ) q) j e)
    (hsupp : ∀ q : CoreCover I.P I.AH, I.P.gs * I.AH.r q.1.2 < lo → f q = 0) (hc : ∀ A, 0 < c A)
    (hmargin : ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), CoreAdmB I 0 hi Φ s A → ∀ p ∈ ball (0 : E7) 1,
      lo ≤ I.P.gs * I.AH.r (Φ p).1.2 → ∀ p' ∈ ball (0 : E7) 1, ‖p' - p‖ < c A →
      lo' ≤ I.P.gs * I.AH.r (Φ p').1.2)
    (hf : ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), CoreAdmB I 0 hi Φ s A → ∀ p ∈ ball (0 : E7) 1,
      ‖f (Φ p)‖ ≤ Kf A ∧ ∀ m : ℕ, 1 ≤ m → m ≤ j + 1 →
        ‖iteratedFDeriv ℝ m (fun v ↦ f (Φ v)) p‖ ≤ Kf A * (s / ℓ)) :
    CoreChartSmall I (sbloKd j k Kg Kd Kf c Λ) 0 hi
      (fun q ↦ atPoint (k := k + 1) (TauCeti.mextDeriv (fun q' : CoreCover I.P I.AH ↦ f q' • Γ q')) q) j e := by
  set Λ' : ℝ := max 0 Λ with hΛ'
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
  set G : E7 → Alt k := fun p => s⁻¹ ^ k • chartReading Φ Γ p with hG
  set Gd : E7 → Alt (k + 1) := fun p => s⁻¹ ^ (k + 1) • chartReading Φ (TauCeti.mextDeriv Γ) p with hGd
  have hFs : ContDiff ℝ ∞ F := contMDiff_iff_contDiff.1 (hfs.comp hΦs)
  have hRs : ContDiff ℝ ∞ (chartReading Φ Γ) := ss_contDiff_chartReading Φ hΦs Γ hΓs
  have hGs : ContDiff ℝ ∞ G := hRs.const_smul _
  have hdΓs : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (TauCeti.mextDeriv Γ) :=
    TauCeti.isSmoothForm_mextDeriv (p := ∞) hΓs (by simp)
  have hGds : ContDiff ℝ ∞ Gd := (ss_contDiff_chartReading Φ hΦs _ hdΓs).const_smul _
  have hu : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (fun q' : CoreCover I.P I.AH ↦ f q' • Γ q') := hΓs.fun_smul hfs
  set H : E7 → Alt (k + 1) := fun p => F p • Gd p + s⁻¹ • sbloBLg k (fderiv ℝ F p) (G p) with hH
  have hread : (fun p => s⁻¹ ^ (k + 1) • chartReading Φ (fun q ↦ atPoint (k := k + 1)
      (TauCeti.mextDeriv (fun q' : CoreCover I.P I.AH ↦ f q' • Γ q')) q) p) = H := by
    funext p
    have h1 : chartReading Φ (fun q ↦ atPoint (k := k + 1)
        (TauCeti.mextDeriv (fun q' : CoreCover I.P I.AH ↦ f q' • Γ q')) q) p =
        extDeriv (chartReading Φ (fun q' : CoreCover I.P I.AH ↦ f q' • Γ q')) p :=
      chartReading_mextDeriv Φ (hΦs.of_le (by simp)) _ (hu.of_le (by simp)) p
    have h2 : chartReading Φ (fun q' : CoreCover I.P I.AH ↦ f q' • Γ q') =
        fun p => F p • chartReading Φ Γ p := by
      funext p; unfold chartReading; ext v; rfl
    have h3 : chartReading Φ (TauCeti.mextDeriv Γ) p = extDeriv (chartReading Φ Γ) p :=
      chartReading_mextDeriv Φ (hΦs.of_le (by simp)) Γ (hΓs.of_le (by simp)) p
    rw [h1, h2, sblo_extDeriv_smul (hFs.differentiable (by simp) p) (hRs.differentiable (by simp) p)]
    simp only [hH, hGd, hG, h3, map_smul]
    module
  set Mf : ℝ := max 0 (Kf A) with hMf
  set Mg : ℝ := max 0 (Kg A) with hMg
  set Md : ℝ := max 0 (Kd A) with hMd
  set B : ℝ := 2 ^ j * a⁻¹ ^ j * (Mf * (1 + Λ') * Md + ((k : ℝ) + 1) * Mf * Mg) * e with hB
  have hMf0 : 0 ≤ Mf := le_max_left _ _
  have hMg0 : 0 ≤ Mg := le_max_left _ _
  have hMd0 : 0 ≤ Md := le_max_left _ _
  have hS0 : 0 ≤ Λ' := le_max_left _ _
  have hB0 : 0 ≤ B := by positivity
  have hKB : sbloKd j k Kg Kd Kf c Λ A * e = (j + 3) * B := by
    have hcA : max (c A) 0 = c A := max_eq_left (hc A).le
    simp only [sbloKd, hcA, ← hMf, ← hMg, ← hMd, ← hΛ']
    rw [hB, ha, hc', inv_div]; ring
  have hjet : ∀ i ≤ j, ∀ x ∈ ball (0 : E7) 1, ‖iteratedFDeriv ℝ i H x‖ ≤ B := by
    intro i hij x hx
    by_cases hx0 : I.P.gs * I.AH.r (Φ x).1.2 < lo
    · have hV : IsOpen {p : E7 | I.P.gs * I.AH.r (Φ p).1.2 < lo} :=
        isOpen_lt (continuous_const.mul (I.AH.r_continuous.comp (continuous_snd.comp
          (continuous_subtype_val.comp hΦs.continuous)))) continuous_const
      have h0 : EqOn H (fun _ => (0 : Alt (k + 1))) {p : E7 | I.P.gs * I.AH.r (Φ p).1.2 < lo} := by
        intro p hp
        have hFz : F =ᶠ[nhds p] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (hV.mem_nhds hp) (fun p' hp' => hsupp (Φ p') hp')
        have hdz : fderiv ℝ F p = 0 := by rw [hFz.fderiv_eq]; simp
        have hFp : F p = 0 := hsupp (Φ p) hp
        simp [hH, hFp, hdz]
      rw [sblo_iteratedFDeriv_congr hV h0 i hx0]
      simp [hB0]
    · have hx0 := not_lt.1 hx0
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
      have hGb : ∀ {m : ℕ} (om : TauCeti.RoughForm 𝓘₇ (CoreCover I.P I.AH) ℝ m) (Kω : ℝ → ℝ) (e' : ℝ),
          0 ≤ e' → CoreChartSmall I Kω lo' hi om j e' → ∀ i ≤ j,
          ‖iteratedFDeriv ℝ i (fun p => s⁻¹ ^ m • chartReading Φ om p) x‖ ≤ a⁻¹ ^ j * (max 0 (Kω A) * e') := by
        intro m om Kω e' he' hom i hij
        have hbound := hom (fun v => Φ (y₀ + a • v)) (a * s) A (mul_pos ha0 hs) hΨs
          (fun p hp => by
            obtain ⟨_, h2, h3⟩ := hreg _ (hmap p hp)
            exact ⟨hmarg p hp, h2, le_trans (by nlinarith) h3⟩)
          hphi'
          (fun p hp v => by rw [hreadΨ]; exact hmet _ (hmap p hp) v)
          (fun p hp => by rw [hreadΨ]; exact hpos _ (hmap p hp))
        have hG' : (fun p => (a * s)⁻¹ ^ m • chartReading (fun v => Φ (y₀ + a • v)) om p) =
            fun p => (fun y => s⁻¹ ^ m • chartReading Φ om y) (y₀ + a • p) := funext fun p => hreadΨ om p
        rw [hG'] at hbound
        have h1 := (AtlasPartsAux4.apa4_it_le j 0 (s := ball 0 1)
          (fun p => (fun y => s⁻¹ ^ m • chartReading Φ om y) (y₀ + a • p)) hij hx).trans hbound
        have hKg : Kω A * e' ≤ max 0 (Kω A) * e' := mul_le_mul_of_nonneg_right (le_max_right _ _) he'
        have h2 : ‖iteratedFDeriv ℝ i (fun p => (fun y => s⁻¹ ^ m • chartReading Φ om y) (y₀ + a • p)) x‖ ≤
            max 0 (Kω A) * e' := by
          rw [← ofReal_norm_eq_enorm] at h1
          have := (ENNReal.ofReal_le_ofReal hKg)
          exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_left _ _) he')).1 (h1.trans this)
        rw [sblo_iteratedFDeriv_aff (fun y => s⁻¹ ^ m • chartReading Φ om y) y₀ ha0, haffx, norm_smul,
          Real.norm_of_nonneg (by positivity)] at h2
        have ha1' : 1 ≤ a⁻¹ := one_le_inv₀ ha0 |>.2 (by linarith)
        calc ‖iteratedFDeriv ℝ i (fun p => s⁻¹ ^ m • chartReading Φ om p) x‖
            = a⁻¹ ^ i * (a ^ i * ‖iteratedFDeriv ℝ i (fun y => s⁻¹ ^ m • chartReading Φ om y) x‖) := by
              rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha0.ne', one_pow, one_mul]
          _ ≤ a⁻¹ ^ i * (max 0 (Kω A) * e') := by gcongr
          _ ≤ a⁻¹ ^ j * (max 0 (Kω A) * e') := by
              gcongr
      have hsl : s / ℓ ≤ Λ' := by
        obtain ⟨_, h2, h3⟩ := hreg x hx
        have h4 : s ≤ max I.P.gs hi := h3.trans (max_le_max le_rfl h2)
        rw [div_le_iff₀ hℓ]
        exact (h4.trans hΛ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hℓ.le)
      have hGg := hGb Γ Kg (ℓ * e) (mul_nonneg hℓ.le he) hΓ
      have hGdd := hGb (fun q ↦ atPoint (k := k + 1) (TauCeti.mextDeriv Γ) q) Kd e he hdΓ
      have hF0 : ∀ m ≤ i, ‖iteratedFDeriv ℝ m F x‖ ≤ Mf * (1 + Λ') := by
        intro m hm
        obtain ⟨h0, h1⟩ := hf Φ s A hadm x hx
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [norm_iteratedFDeriv_zero]
          calc ‖F x‖ ≤ Kf A := h0
            _ ≤ Mf := le_max_right _ _
            _ ≤ Mf * (1 + Λ') := by nlinarith
        · calc ‖iteratedFDeriv ℝ m F x‖ ≤ Kf A * (s / ℓ) := h1 m hm0 (by omega)
            _ ≤ Mf * (s / ℓ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
            _ ≤ Mf * Λ' := by gcongr
            _ ≤ Mf * (1 + Λ') := by nlinarith
      have hF1 : ∀ m, 1 ≤ m → m ≤ i + 1 → ‖iteratedFDeriv ℝ m F x‖ ≤ Mf * (s / ℓ) := by
        intro m hm1 hm2
        exact ((hf Φ s A hadm x hx).2 m hm1 (by omega)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      have hmain := sblo_jet_gen hs hFs hGs hGds x i (M0 := Mf * (1 + Λ')) (M1 := Mf * (s / ℓ))
        (MG := a⁻¹ ^ j * (Mg * (ℓ * e))) (MGd := a⁻¹ ^ j * (Md * e)) (by positivity) (by positivity)
        (by positivity) (by positivity) hF0 hF1 (fun m hm => hGg m (hm.trans hij))
        (fun m hm => hGdd m (hm.trans hij))
      refine hmain.trans ?_
      have hpow : (2 : ℝ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hij
      have e2 : s⁻¹ * (((k : ℝ) + 1) * (2 ^ i * (Mf * (s / ℓ) * (a⁻¹ ^ j * (Mg * (ℓ * e)))))) =
          2 ^ i * (((k : ℝ) + 1) * Mf * Mg * a⁻¹ ^ j * e) := by
        field_simp
      rw [e2, hB]
      have hnn1 : 0 ≤ Mf * (1 + Λ') * (a⁻¹ ^ j * (Md * e)) := by positivity
      have hnn2 : 0 ≤ ((k : ℝ) + 1) * Mf * Mg * a⁻¹ ^ j * e := by positivity
      calc 2 ^ i * (Mf * (1 + Λ') * (a⁻¹ ^ j * (Md * e))) + 2 ^ i * (((k : ℝ) + 1) * Mf * Mg * a⁻¹ ^ j * e)
          ≤ 2 ^ j * (Mf * (1 + Λ') * (a⁻¹ ^ j * (Md * e))) + 2 ^ j * (((k : ℝ) + 1) * Mf * Mg * a⁻¹ ^ j * e) :=
            add_le_add (mul_le_mul_of_nonneg_right hpow hnn1) (mul_le_mul_of_nonneg_right hpow hnn2)
        _ = _ := by ring
  have h3 := ShellReduceAux7.holder_of_jets (s := ball (0 : E7) 1) (f := H) (j := j) hB0 hjet
  rw [hread, hKB]
  exact h3

set_option maxHeartbeats 800000 in
theorem sblo_loc_smul_u_aux {Kg Kf c : ℝ → ℝ} {lo lo' hi : ℝ} {k : ℕ}
    (g : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k) (f : CoreCover I.P I.AH → ℝ) (j : ℕ) (hj : j ≤ 3)
    {e : ℝ} (he : 0 ≤ e) (hgs : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ g) (hfs : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ f)
    (hg : CoreChartSmall I Kg lo' hi g j e)
    (hsupp : ∀ q : CoreCover I.P I.AH, I.P.gs * I.AH.r q.1.2 < lo → f q = 0) (hc : ∀ A, 0 < c A)
    (hmargin : ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), CoreAdmB I 0 hi Φ s A → ∀ p ∈ ball (0 : E7) 1,
      lo ≤ I.P.gs * I.AH.r (Φ p).1.2 → ∀ p' ∈ ball (0 : E7) 1, ‖p' - p‖ < c A →
      lo' ≤ I.P.gs * I.AH.r (Φ p').1.2)
    (hf : ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), CoreAdmB I 0 hi Φ s A → ∀ p ∈ ball (0 : E7) 1,
      ∀ m ≤ j, ‖iteratedFDeriv ℝ m (fun v ↦ f (Φ v)) p‖ ≤ Kf A) :
    CoreChartSmall I (sbloKs j k Kg Kf c) 0 hi (fun q ↦ f q • g q) j e := by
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
  have hKB : sbloKs j k Kg Kf c A * e = (j + 3) * B := by
    have hcA : max (c A) 0 = c A := max_eq_left (hc A).le
    simp only [sbloKs, hcA, ← hMf, ← hMg]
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


set_option maxHeartbeats 800000 in
theorem sblo_loc_dsmul_aux {Kg Kd Kf c : ℝ → ℝ} {lo lo' hi ℓ : ℝ} {k : ℕ}
    (Γ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k) (f : CoreCover I.P I.AH → ℝ) (j : ℕ) (hj : j ≤ 3)
    {e : ℝ} (he : 0 ≤ e) (hℓ : 0 < ℓ) (hΓs : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ Γ)
    (hfs : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ f)
    (hΓ : CoreChartSmall I Kg lo' hi Γ j (ℓ * e))
    (hdΓ : CoreChartSmall I Kd lo' hi (fun q ↦ atPoint (k := k + 1) (TauCeti.mextDeriv Γ) q) j e)
    (hsupp : ∀ q : CoreCover I.P I.AH, I.P.gs * I.AH.r q.1.2 < lo → f q = 0) (hc : ∀ A, 0 < c A)
    (hmargin : ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), CoreAdmB I 0 hi Φ s A → ∀ p ∈ ball (0 : E7) 1,
      lo ≤ I.P.gs * I.AH.r (Φ p).1.2 → ∀ p' ∈ ball (0 : E7) 1, ‖p' - p‖ < c A →
      lo' ≤ I.P.gs * I.AH.r (Φ p').1.2)
    (hf : ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), CoreAdmB I 0 hi Φ s A → ∀ p ∈ ball (0 : E7) 1,
      ‖f (Φ p)‖ ≤ Kf A ∧ ∀ m : ℕ, 1 ≤ m → m ≤ j + 1 →
        ‖iteratedFDeriv ℝ m (fun v ↦ f (Φ v)) p‖ ≤ Kf A * (s / ℓ)) :
    ∃ K' : ℝ → ℝ, (∀ A, 0 ≤ K' A) ∧ CoreChartSmall I K' 0 hi
      (fun q ↦ atPoint (k := k + 1) (TauCeti.mextDeriv (fun q' : CoreCover I.P I.AH ↦ f q' • Γ q')) q) j e :=
  ⟨sbloKd j k Kg Kd Kf c (max I.P.gs hi / ℓ), fun A => sbloKd_nonneg _ _ _ _ _ _ _ _,
    sblo_loc_dsmul_u_aux I Γ f j hj he hℓ _ (div_mul_cancel₀ _ hℓ.ne').ge hΓs hfs hΓ hdΓ hsupp hc hmargin hf⟩

theorem sblo_loc_smul_aux' {Kg Kf c : ℝ → ℝ} {lo lo' hi : ℝ} {k : ℕ}
    (g : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k) (f : CoreCover I.P I.AH → ℝ) (j : ℕ) (hj : j ≤ 3)
    {e : ℝ} (he : 0 ≤ e) (hgs : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ g) (hfs : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ f)
    (hg : CoreChartSmall I Kg lo' hi g j e)
    (hsupp : ∀ q : CoreCover I.P I.AH, I.P.gs * I.AH.r q.1.2 < lo → f q = 0) (hc : ∀ A, 0 < c A)
    (hmargin : ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), CoreAdmB I 0 hi Φ s A → ∀ p ∈ ball (0 : E7) 1,
      lo ≤ I.P.gs * I.AH.r (Φ p).1.2 → ∀ p' ∈ ball (0 : E7) 1, ‖p' - p‖ < c A →
      lo' ≤ I.P.gs * I.AH.r (Φ p').1.2)
    (hf : ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), CoreAdmB I 0 hi Φ s A → ∀ p ∈ ball (0 : E7) 1,
      ∀ m ≤ j, ‖iteratedFDeriv ℝ m (fun v ↦ f (Φ v)) p‖ ≤ Kf A) :
    CoreChartSmall I (sbloKs j k Kg Kf c) 0 hi (fun q ↦ f q • g q) j e :=
  sblo_loc_smul_u_aux I g f j hj he hgs hfs hg hsupp hc hmargin hf

/-- Uniform `sblo_loc_smul` (statement of `sblkx_loc_smul_u`). -/
theorem sblo_loc_smul_u :
    ∃ Kmap : ℕ → ℕ → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ, (∀ j k Kg Kf c A, 0 ≤ Kmap j k Kg Kf c A) ∧
      ∀ (I : ConstructionInput) {Kg Kf c : ℝ → ℝ} {lo lo' hi : ℝ} {k : ℕ}
        (g : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k) (f : CoreCover I.P I.AH → ℝ) (j : ℕ) (hj : j ≤ 3)
        {e : ℝ} (he : 0 ≤ e) (hgs : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ g) (hfs : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ f)
        (hg : CoreChartSmall I Kg lo' hi g j e)
        (hsupp : ∀ q : CoreCover I.P I.AH, I.P.gs * I.AH.r q.1.2 < lo → f q = 0) (hc : ∀ A, 0 < c A)
        (hmargin : ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), CoreAdmB I 0 hi Φ s A → ∀ p ∈ ball (0 : E7) 1,
          lo ≤ I.P.gs * I.AH.r (Φ p).1.2 → ∀ p' ∈ ball (0 : E7) 1, ‖p' - p‖ < c A →
          lo' ≤ I.P.gs * I.AH.r (Φ p').1.2)
        (hf : ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), CoreAdmB I 0 hi Φ s A → ∀ p ∈ ball (0 : E7) 1,
          ∀ m ≤ j, ‖iteratedFDeriv ℝ m (fun v ↦ f (Φ v)) p‖ ≤ Kf A),
        CoreChartSmall I (Kmap j k Kg Kf c) 0 hi (fun q ↦ f q • g q) j e :=
  ⟨fun j k Kg Kf c A => sbloKs j k Kg Kf c A, fun j k Kg Kf c A => sbloKs_nonneg j k Kg Kf c A,
    fun I {Kg Kf c} {lo lo' hi} {k} g f j hj {e} he hgs hfs hg hsupp hc hmargin hf =>
      sblo_loc_smul_u_aux I g f j hj he hgs hfs hg hsupp hc hmargin hf⟩

/-- Uniform `sblo_loc_dsmul`: `K` quantified before the construction input, depending only on
`(j, k, Kg, Kd, Kf, c)` and a ratio bound `Λ` with `max g_s hi ≤ Λ ℓ` (extra hypothesis, needed because the
cut-off derivatives are only bounded by `K_f s/ℓ`). The statement of `sblkx_loc_dsmul_u` WITHOUT `Λ` is not
provable by this estimate (the constant grows like `max(g_s, hi)/ℓ`). -/
theorem sblo_loc_dsmul_u' :
    ∃ Kmap : ℕ → ℕ → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → ℝ,
      (∀ j k Kg Kd Kf c Λ A, 0 ≤ Kmap j k Kg Kd Kf c Λ A) ∧
      ∀ (I : ConstructionInput) {Kg Kd Kf c : ℝ → ℝ} {lo lo' hi ℓ : ℝ} {k : ℕ} (Λ : ℝ)
        (hΛ : max I.P.gs hi ≤ Λ * ℓ)
        (Γ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k) (f : CoreCover I.P I.AH → ℝ) (j : ℕ) (hj : j ≤ 3)
        {e : ℝ} (he : 0 ≤ e) (hℓ : 0 < ℓ) (hΓs : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ Γ)
        (hfs : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ f)
        (hΓ : CoreChartSmall I Kg lo' hi Γ j (ℓ * e))
        (hdΓ : CoreChartSmall I Kd lo' hi (fun q ↦ atPoint (k := k + 1) (TauCeti.mextDeriv Γ) q) j e)
        (hsupp : ∀ q : CoreCover I.P I.AH, I.P.gs * I.AH.r q.1.2 < lo → f q = 0) (hc : ∀ A, 0 < c A)
        (hmargin : ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), CoreAdmB I 0 hi Φ s A → ∀ p ∈ ball (0 : E7) 1,
          lo ≤ I.P.gs * I.AH.r (Φ p).1.2 → ∀ p' ∈ ball (0 : E7) 1, ‖p' - p‖ < c A →
          lo' ≤ I.P.gs * I.AH.r (Φ p').1.2)
        (hf : ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), CoreAdmB I 0 hi Φ s A → ∀ p ∈ ball (0 : E7) 1,
          ‖f (Φ p)‖ ≤ Kf A ∧ ∀ m : ℕ, 1 ≤ m → m ≤ j + 1 →
            ‖iteratedFDeriv ℝ m (fun v ↦ f (Φ v)) p‖ ≤ Kf A * (s / ℓ)),
        CoreChartSmall I (Kmap j k Kg Kd Kf c Λ) 0 hi
          (fun q ↦ atPoint (k := k + 1) (TauCeti.mextDeriv (fun q' : CoreCover I.P I.AH ↦ f q' • Γ q')) q) j e :=
  ⟨sbloKd, sbloKd_nonneg,
    fun I {Kg Kd Kf c} {lo lo' hi ℓ} {k} Λ hΛ Γ f j hj {e} he hℓ hΓs hfs hΓ hdΓ hsupp hc hmargin hf =>
      sblo_loc_dsmul_u_aux I Γ f j hj he hℓ Λ hΛ hΓs hfs hΓ hdΓ hsupp hc hmargin hf⟩

end Approx
end EinsteinSmallDiameter
