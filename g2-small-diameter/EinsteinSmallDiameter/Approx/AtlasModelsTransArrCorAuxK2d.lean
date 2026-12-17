import EinsteinSmallDiameter.Approx.AtlasModelsTransArrCorAuxK2c

/-!
# K2 of the array transitions (`arr_coinc'`): the main theorem
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

variable {Is : ℕ → ConstructionInput}

set_option maxHeartbeats 800000 in
theorem arr_coinc_main (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ)
    (hB2 : ∀ (P : Params) (s : ℝ), 0 ≤ s → ∀ (ξ : E7) (g : AllowedMap) (ε : Fin 7 → Bool), g.A = signIso ε →
      ∀ (κ : ℝ) (v w : E7) (Mξ : ℝ), (∀ i : Fin 4, |E7.coord (bIdx i) ξ| ≤ Mξ) →
        (∀ x, ‖traAff P s ξ g κ v w x - (g.toFun x + κ • E7.e 0)‖ ≤
          16 * Scales.mt P * s * ((Mξ + ‖v‖) * ‖x - v‖ + Mξ * ‖g.toFun x‖ + ‖w‖ * Mξ + ‖w‖ * ‖g.toFun x‖)) ∧
        ‖traAffL P s ξ g v w - g.A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤
          16 * Scales.mt P * s * (2 * Mξ + ‖v‖ + ‖w‖))
    (hTail : ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
        (∀ i : Fin 4, |E7.coord (bIdx i) (arrXi fr (hiS hI Sf k p₀))| ≤
          2 * Scales.Lb (Is (k + Sf.N₀)).P / hiS hI Sf k p₀) ∧
        64 * Scales.mt (Is (k + Sf.N₀)).P * (2 * Scales.Lb (Is (k + Sf.N₀)).P + hiS hI Sf k p₀ * (Rm + 2)) *
          (Rm + 2) ≤ hiErr Sf k ∧
        64 * hiErr Sf k ≤ 1 / Rm) :
    ∃ (N₁ : ℕ) (Ca : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      Ca * traE hI Sf k p₀ Rm ≤ 1 →
      ∀ E : ℝ, Ca * traE hI Sf k p₀ Rm ≤ E →
        ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ w ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v / 2),
          ∀ q ∈ ball w ((arrM hI Sf k p₀ fr).rad w / 2), (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v p = (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) w q →
          ∃ g ∈ (arrM hI Sf k p₀ fr).allowed, ∃ τ : E7 → E7, τ p = q ∧
            (∀ p' ∈ ball p (min ((arrM hI Sf k p₀ fr).rad v) ((arrM hI Sf k p₀ fr).rad w) / 4), (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) w (τ p') = (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v p') ∧
            holderENormOn 2 0 (ball p (min ((arrM hI Sf k p₀ fr).rad v) ((arrM hI Sf k p₀ fr).rad w) / 4)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal E := by
  obtain ⟨N₁, Kθ, hK0, hTr⟩ := arr_transition hI hF Yc hY C K Kt Cp
  obtain ⟨N₂, hgeo⟩ := tra_geo hI hF Yc hY C K Kt Cp
  obtain ⟨N₃, htail⟩ := hTail
  obtain ⟨N₄, hD2⟩ := tra_deck_window hI hF Yc hY C K Kt Cp
  refine ⟨max (max N₁ N₂) (max N₃ N₄), 5 * (9 * Kθ + 2), ?_⟩
  intro Sf hT k p₀ fr Rm hA hsmall E hE v hv w hw p hp q hq hψ
  have hTc : ∀ N, N ≤ max (max N₁ N₂) (max N₃ N₄) → TailHyp C K Kt Cp N Sf := fun N hN =>
    ⟨hT.1, hT.2.1, hT.2.2.1, hN.trans hT.2.2.2⟩
  have hT1 := hTc N₁ ((le_max_left _ _).trans (le_max_left _ _))
  have hT2 := hTc N₂ ((le_max_right _ _).trans (le_max_left _ _))
  have hT4 := hTc N₄ ((le_max_right _ _).trans (le_max_right _ _))
  have hN3 : N₃ ≤ Sf.N₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hT.2.2.2
  have hs : 0 < hiS hI Sf k p₀ := (hi_scale hI Sf k p₀).pos
  have h23 := hI.L2_eq_L3 (k + Sf.N₀)
  have hR2 : 2 ≤ Rm := hA.2.1
  have hR0 : 0 < Rm := by linarith
  have hLb8 : 8 * (Rm + 2) * hiS hI Sf k p₀ ≤ Scales.Lb (Is (k + Sf.N₀)).P := hA.2.2.2.2
  have hLb0 : 0 ≤ Scales.Lb (Is (k + Sf.N₀)).P := by nlinarith
  obtain ⟨hMξ, hTa, hTb⟩ := htail Sf hN3 k p₀ fr Rm hA
  set s := hiS hI Sf k p₀ with hsdef
  set ξ := arrXi fr s with hξdef
  set m := arrM hI Sf k p₀ fr with hmdef
  set P := (Is (k + Sf.N₀)).P with hPdef
  set Lb := Scales.Lb P with hLbdef
  set mt := Scales.mt P with hmtdef
  have hmt : 0 ≤ mt := k2_mt_nonneg P
  obtain ⟨hrv0, hrv1⟩ := trh_rad_pos hR0 hv
  obtain ⟨hrw0, hrw1⟩ := trh_rad_pos hR0 hw
  have hpv : ‖p - v‖ < m.rad v / 2 := by rw [← dist_eq_norm]; exact mem_ball.1 hp
  have hqw : ‖q - w‖ < m.rad w / 2 := by rw [← dist_eq_norm]; exact mem_ball.1 hq
  have hvR : ‖v‖ ≤ Rm := hv.1
  have hwR : ‖w‖ ≤ Rm := hw.1
  have hpR : ‖p‖ ≤ Rm + 1 / 2 := by
    have : ‖p‖ ≤ ‖v‖ + ‖p - v‖ := by simpa using norm_add_le v (p - v)
    linarith
  have hqR : ‖q‖ ≤ Rm + 1 / 2 := by
    have : ‖q‖ ≤ ‖w‖ + ‖q - w‖ := by simpa using norm_add_le w (q - w)
    linarith
  -- scalar bookkeeping
  obtain ⟨hi0, hhi, hsc_a, hsc_b, hsc_c⟩ := k2r_scal mt s Lb Rm (hiErr Sf k) (2 * Lb / s) ‖v‖ ‖w‖ hmt hs hLb0 hR2
    (by field_simp) (norm_nonneg _) hvR (norm_nonneg _) hwR hTa hTb
  obtain ⟨-, -, -, hsc_b', -⟩ := k2r_scal mt s Lb Rm (hiErr Sf k) (2 * Lb / s) ‖w‖ ‖v‖ hmt hs hLb0 hR2
    (by field_simp) (norm_nonneg _) hwR (norm_nonneg _) hvR hTa hTb
  have hE0 : 0 ≤ traE hI Sf k p₀ Rm := tra_traE_nonneg hI Sf k p₀ Rm
  have hhiE : hiErr Sf k ≤ traE hI Sf k p₀ Rm := by
    unfold traE
    have := (Is (k + Sf.N₀)).P.gs_pos
    have : 0 ≤ (Is (k + Sf.N₀)).P.gs * Rm ^ 2 / hiS hI Sf k p₀ := by positivity
    linarith
  have hKE : 9 * Kθ * traE hI Sf k p₀ Rm ≤ 1 / 5 := by nlinarith
  -- geometry of the charts
  obtain ⟨hlv, hdv⟩ := hgeo Sf hT2 k p₀ fr Rm hA v hv
  obtain ⟨hlw, hdw⟩ := hgeo Sf hT2 k p₀ fr Rm hA w hw
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hp0 : p - v ∈ ball (0 : E7) (13 / 10 * m.rad v) := by rw [mem_ball_zero_iff]; linarith
  have hq0 : q - w ∈ ball (0 : E7) (13 / 10 * m.rad w) := by rw [mem_ball_zero_iff]; linarith
  -- the coincidence upstairs
  have hψ' : bulkMap (Is (k + Sf.N₀)) (traPhi (Is (k + Sf.N₀)) p₀ fr s v (p - v)) =
      bulkMap (Is (k + Sf.N₀)) (traPhi (Is (k + Sf.N₀)) p₀ fr s w (q - w)) := by
    have h := hψ
    unfold arrP at h
    rw [tra_psi_eq _ p₀ fr s m Rm hv hrv0 (by linarith : ‖p - v‖ ≤ 13 / 10 * m.rad v),
      tra_psi_eq _ p₀ fr s m Rm hw hrw0 (by linarith : ‖q - w‖ ≤ 13 / 10 * m.rad w)] at h
    exact h
  obtain ⟨h, hh⟩ := bulkMap_eq_iff _ _ _ hψ'
  have hproj_smul : ∀ z : BulkCover (Is (k + Sf.N₀)).D,
      bulkProj (Is (k + Sf.N₀)).D (h • z) = (h.1 : Equiv.Perm H) (bulkProj (Is (k + Sf.N₀)).D z) := by
    intro z
    show (((Is (k + Sf.N₀)).D.proj ((Is (k + Sf.N₀)).D.lift h z.1) : HcircOpens) : H) = _
    rw [(Is (k + Sf.N₀)).D.proj_lift]
    rfl
  set z := trhStar P s (ξ + v) (p - v) - ξ with hz
  set z' := trhStar P s (ξ + w) (q - w) - ξ with hz'
  have hrel : arrPt P fr s z' = (h.1 : Equiv.Perm H) (arrPt P fr s z) := by
    rw [← k2r_proj _ h23 p₀ fr hs.ne' w (q - w) hlw (hdw _ hq0 1 h01),
      ← k2r_proj _ h23 p₀ fr hs.ne' v (p - v) hlv (hdv _ hp0 1 h01), ← hproj_smul, hh]
  -- window
  have hzn : ‖z‖ ≤ Rm + 2 := by
    have h1 := k2r_window P hs ξ v (p - v) (2 * Lb / s) ‖v‖ hMξ le_rfl
    have h2 := hsc_b ‖p - v‖ (norm_nonneg _) (by linarith)
    rw [show v + (p - v) = p by abel] at h1
    linarith
  have hz'n : ‖z'‖ ≤ Rm + 2 := by
    have h1 := k2r_window P hs ξ w (q - w) (2 * Lb / s) ‖w‖ hMξ le_rfl
    have h2 := hsc_b' ‖q - w‖ (norm_nonneg _) (by linarith)
    rw [show w + (q - w) = q by abel] at h1
    linarith
  -- deck element: D2, D1, D0
  obtain ⟨g0, kk, hg0A, hg0⟩ := hD2 Sf hT4 k p₀ fr Rm hA h z z' hzn hz'n hrel.symm
  set ε := sgnV kk with hεdef
  have hD1 := tra_sign_char P h23 fr hs h g0 ε hg0A hg0
  set c : ℝ := E7.coord 0 q - E7.coord 0 (g0.toFun p) with hc
  set g : AllowedMap := ⟨g0.A, g0.b + c • E7.e 0, g0.fix_phi⟩ with hgdef
  have hgA : g.A = signIso ε := hg0A
  have hgh : ∀ u : E7, (h.1 : Equiv.Perm H) (arrPt P fr s u) = arrPt P fr s (g.toFun u) :=
    tra_allowed_circ P fr s h.1 g0 hg0 c
  have hgp0 : E7.coord 0 (g.toFun p) = E7.coord 0 q := by
    have e : g.toFun p = g0.toFun p + c • E7.e 0 := by
      simp only [hgdef, AllowedMap.toFun]; abel
    rw [e]
    simp [hc]
  have hgmem : g ∈ m.allowed := ⟨⟨kk, hgA⟩, h.1, h.2, hgh⟩
  have hA0 : ∀ ζ : E7, E7.coord 0 (g.A ζ) = (((wPihat h : ℤˣ) : ℤ) : ℝ) * E7.coord 0 ζ := fun ζ => by
    rw [hD1, hgA, GroupAux.coord_signIso]
  -- base identity
  have hoff := k2r_off P fr hs.ne' h.1 g hgh 0 v w p q hrel
  have hℓp : traAff P s ξ g 0 v w p = q := by
    ext i
    by_cases hi : i = 0
    · subst hi; rw [k2r_circ P fr s g ε hgA, hgp0]; simp
    · exact hoff i hi
  -- bounds of the affine part
  obtain ⟨hdev, hdevL⟩ := hB2 P s hs.le ξ g ε hgA 0 v w (2 * Lb / s) hMξ
  have hTe : ‖traAffL P s ξ g v w - g.A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ hiErr Sf k / 8 :=
    hdevL.trans hsc_a
  have hAn : ‖g.A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
    LinearIsometry.norm_toContinuousLinearMap_le g.A.toLinearIsometry
  have hTn : ‖traAffL P s ξ g v w‖ ≤ 1 + hiErr Sf k / 8 := by
    have := norm_le_insert' (traAffL P s ξ g v w) (g.A.toContinuousLinearEquiv.toContinuousLinearMap)
    linarith
  have hTn2 : ‖traAffL P s ξ g v w‖ ≤ 2 := by linarith
  set D : ℝ := ‖q - g.toFun p‖ with hDdef
  have hDle : D ≤ hiErr Sf k := by
    have h1 := hdev p
    rw [hℓp, zero_smul, add_zero] at h1
    refine hsc_c D ‖g.toFun p‖ ‖p - v‖ ‖q‖ (norm_nonneg _) h1 (norm_nonneg _) (by linarith) (norm_nonneg _) ?_ hqR
    have : ‖g.toFun p‖ ≤ ‖q‖ + ‖q - g.toFun p‖ := by
      have := norm_sub_le q (q - g.toFun p)
      simpa using this
    exact this
  -- the ball
  set r : ℝ := min (m.rad v) (m.rad w) / 4 with hrdef
  have hr0 : 0 < r := by rw [hrdef]; have := lt_min hrv0 hrw0; linarith
  have hrv4 : r ≤ m.rad v / 4 := by rw [hrdef]; have := min_le_left (m.rad v) (m.rad w); linarith
  have hrw4 : r ≤ m.rad w / 4 := by rw [hrdef]; have := min_le_right (m.rad v) (m.rad w); linarith
  have hUv : ∀ x ∈ ball p r, x - v ∈ ball (0 : E7) (13 / 10 * m.rad v) := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff]
    have : ‖x - v‖ ≤ ‖x - p‖ + ‖p - v‖ := by simpa using norm_add_le (x - p) (p - v)
    linarith
  have hℓd := tra_aff_hasFDerivAt P s ξ g 0 v w
  have hUw : ∀ x ∈ ball p r, traAff P s ξ g 0 v w x - w ∈ ball (0 : E7) (13 / 10 * m.rad w) := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff]
    have h1 := k2_aff_lip _ _ hℓd x p
    rw [hℓp] at h1
    have h2 : ‖traAff P s ξ g 0 v w x - w‖ ≤ ‖traAff P s ξ g 0 v w x - q‖ + ‖q - w‖ := by
      simpa using norm_add_le (traAff P s ξ g 0 v w x - q) (q - w)
    have h3 : ‖traAffL P s ξ g v w‖ * ‖x - p‖ ≤ 2 * r :=
      mul_le_mul hTn2 hx.le (norm_nonneg _) (by norm_num)
    linarith
  obtain ⟨τ, hτd, hid, hoffτ, hbr, hjet⟩ := hTr Sf hT1 k p₀ fr Rm hA v hv w hw h g hgh hA0 0 (ball p r)
    isOpen_ball (convex_ball _ _) hUv hUw p (mem_ball_self hr0) (E7.coord 0 q)
  have hτp : τ p = q := by
    refine k2r_tau_p _ p₀ fr hs w w (τ p) q (fun i hi => ?_) ?_ hbr
    · rw [hoffτ p i hi, hℓp]
    · rw [hid p (mem_ball_self hr0), ← hh]
  have hCnn : 0 ≤ 9 * Kθ * traE hI Sf k p₀ Rm := by positivity
  obtain ⟨hmv, hjets⟩ := k2_jets (ball p r) isOpen_ball (convex_ball _ _) τ (traAff P s ξ g 0 v w)
    (traAffL P s ξ g v w) g.A.toContinuousLinearEquiv.toContinuousLinearMap hℓd hτd p q (mem_ball_self hr0) hτp hℓp r
    (9 * Kθ * traE hI Sf k p₀ Rm) (hiErr Sf k / 8)
    (fun x hx => by rw [mem_ball, dist_eq_norm] at hx; exact hx.le) (by linarith) hr0.le hCnn
    (fun x hx j hj1 hj2 => by
      refine (hjet x hx j hj1 hj2).trans ?_
      have h9 : (1 + ‖traAffL P s ξ g v w‖) ^ 2 ≤ 9 := by nlinarith [norm_nonneg (traAffL P s ξ g v w)]
      calc _ ≤ 9 * (Kθ * traE hI Sf k p₀ Rm) := mul_le_mul_of_nonneg_right h9 (by positivity)
        _ = _ := by ring) hTe
  have hTc' : ‖traAffL P s ξ g v w‖ + 9 * Kθ * traE hI Sf k p₀ Rm ≤ 5 / 4 := by linarith
  refine ⟨g, hgmem, τ, hτp, ?_, ?_⟩
  · intro p' hp'
    have hp'1 : ‖p' - p‖ < r := by rw [← dist_eq_norm]; exact mem_ball.1 hp'
    have hp'v : ‖p' - v‖ ≤ 13 / 10 * m.rad v := by
      have : ‖p' - v‖ ≤ ‖p' - p‖ + ‖p - v‖ := by simpa using norm_add_le (p' - p) (p - v)
      linarith
    have hτq := hmv p' hp'
    have hτw : ‖τ p' - w‖ ≤ 13 / 10 * m.rad w := by
      have h1 : ‖τ p' - w‖ ≤ ‖τ p' - q‖ + ‖q - w‖ := by simpa using norm_add_le (τ p' - q) (q - w)
      have h2 := mul_le_mul_of_nonneg_right hTc' hr0.le
      nlinarith
    unfold arrP
    rw [tra_psi_eq _ p₀ fr s m Rm hw hrw0 hτw, tra_psi_eq _ p₀ fr s m Rm hv hrv0 hp'v, hid p' hp', bulkMap_invariant]
  · have hAcd : ContDiff ℝ 2 (fun x : E7 => g.A.toContinuousLinearEquiv.toContinuousLinearMap x +
        (q - g.A.toContinuousLinearEquiv.toContinuousLinearMap p)) :=
      g.A.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add contDiff_const
    have hf1 : ContDiffOn ℝ 2 (fun x => τ x - (g.A.toContinuousLinearEquiv.toContinuousLinearMap x +
        (q - g.A.toContinuousLinearEquiv.toContinuousLinearMap p))) (ball p r) := hτd.sub hAcd.contDiffOn
    have hsh := k2r_shift_jets (ball p r) isOpen_ball _ hf1 (q - g.toFun p) _ (fun i hi x hx => hjets i hi x hx)
    have hfun : (fun p' => τ p' - g.toFun p') = fun y => (τ y - (g.A.toContinuousLinearEquiv.toContinuousLinearMap y +
        (q - g.A.toContinuousLinearEquiv.toContinuousLinearMap p))) + (q - g.toFun p) := by
      funext y
      simp only [AllowedMap.toFun, LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
      abel
    rw [hfun]
    refine (ShellReduceAux7.holder_of_jets (j := 2)
      (B := 9 * Kθ * traE hI Sf k p₀ Rm + hiErr Sf k / 8 + ‖q - g.toFun p‖) (by positivity)
      (fun i hi x hx => hsh i hi x hx)).trans (ENNReal.ofReal_le_ofReal ?_)
    push_cast
    nlinarith

end Approx
end EinsteinSmallDiameter
