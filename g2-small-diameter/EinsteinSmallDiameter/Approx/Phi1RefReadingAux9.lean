import EinsteinSmallDiameter.Approx.Phi1RefReadingAux8

/-!
# Phi1RefReadingAux9: positivity and metric of the reading of `φ_prod` in a compact-part chart
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Bundle

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem mfderiv_affF_cpt (AH : AtiyahHitchinData) (i : AH.Y) {a : E4}
    (ha : a ∈ ball (atlasC AH i) (atlasρ AH i)) {κ : ℝ} (hκ : 0 < κ) (hκl : κ ≤ atlasρ AH i / 2)
    {p : E7} (hp : p ∈ ball (0 : E7) 1) :
    ContMDiffAt 𝓘₄ 𝓘₄ ∞ (affF (atlasχ AH i) a (κ • ContinuousLinearMap.id ℝ E4)) (wProj p) ∧
    mfderiv 𝓘₄ 𝓘₄ (affF (atlasχ AH i) a (κ • ContinuousLinearMap.id ℝ E4)) (wProj p) =
      (mfderiv 𝓘₄ 𝓘₄ (atlasχ AH i) (a + κ • wProj p)).comp (κ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) := by
  have hmem := cpt_mem AH i ha hκ hκl hp
  have hg : ContMDiffAt 𝓘₄ 𝓘₄ ∞ (atlasχ AH i) (a + κ • wProj p) :=
    (atlas_smooth AH i).contMDiffAt (isOpen_ball.mem_nhds hmem)
  have hf : ContMDiffAt 𝓘₄ 𝓘₄ ∞ (affF (atlasχ AH i) a (κ • ContinuousLinearMap.id ℝ E4)) (wProj p) :=
    affF_contMDiffAt _ _ _ _ (by simpa using hg)
  refine ⟨hf, ?_⟩
  have hA : MDifferentiableAt 𝓘₄ 𝓘₄ (fun w : E4 ↦ a + (κ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) w) (wProj p) :=
    ((contDiffAt_const.add (κ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4).contDiff.contDiffAt).contMDiffAt :
      ContMDiffAt 𝓘₄ 𝓘₄ ∞ (fun w : E4 ↦ a + (κ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) w) (wProj p)).mdifferentiableAt (by simp)
  have hg' : MDifferentiableAt 𝓘₄ 𝓘₄ (atlasχ AH i) (a + (κ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) (wProj p)) := by
    simpa using hg.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (I := 𝓘₄) (I' := 𝓘₄) (I'' := 𝓘₄) (wProj p) hg' hA
  have hAd : mfderiv 𝓘₄ 𝓘₄ (fun w : E4 ↦ a + (κ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) w) (wProj p) =
      (κ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) := by
    rw [mfderiv_eq_fderiv]; exact ((κ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4).hasFDerivAt.const_add a).fderiv
  have : affF (atlasχ AH i) a (κ • ContinuousLinearMap.id ℝ E4) =
      (atlasχ AH i) ∘ (fun w : E4 ↦ a + (κ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) w) := rfl
  rw [this, hcomp, hAd]
  rfl

theorem phiProdX_eq_pullAlt (P : Params) (Y : CoreY) (q : E3 × Y.ah.Y) :
    atPoint (phiProdX P Y.ah) q =
      pullAlt ((adaptedMap Y q : E7 →L[ℝ] E7).comp (dpaMX P q.1 : E7 →L[ℝ] E7)) stdPhi := by
  have h2 : atPoint (phiN Y) q = pullAlt (adaptedMap Y q : E7 →L[ℝ] E7) stdPhi :=
    phiN_eq_pullAlt_adaptedMap Y q
  have hdx : ∀ (i : Fin 3) (w : E7), atPoint (dxN Y i) q ![(dpaMX P q.1 : E7 →L[ℝ] E7) w] =
      atPoint (LamX P Y.ah i) q ![w] := by
    intro i w
    rw [dxN_apply]
    show _ = LamX P Y.ah i q ![w]
    rw [lamX_apply]
    show (e37.symm (dpaMX P q.1 w)).1 i = _
    rw [dpaMX_apply]
    simp
  have hW : ∀ (i : Fin 3) (w z : E7), atPoint (WN Y i) q
      ![(dpaMX P q.1 : E7 →L[ℝ] E7) w, (dpaMX P q.1 : E7 →L[ℝ] E7) z] = atPoint (WcX P Y.ah i) q ![w, z] := by
    intro i w z
    rw [WN_apply]
    show _ = WcX P Y.ah i q ![w, z]
    rw [wcX_apply]
    show (Y.ah.W i).val q.2 ![(e37.symm (dpaMX P q.1 w)).2, (e37.symm (dpaMX P q.1 z)).2] = _
    rw [dpaMX_apply, dpaMX_apply]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    have h := ContinuousMultilinearMap.map_smul_univ ((Y.ah.W i).val q.2).toContinuousMultilinearMap
      (fun _ : Fin 2 => P.gs) ![(e37.symm w).2, (e37.symm z).2]
    have e : (fun j : Fin 2 => P.gs • (![(e37.symm w).2, (e37.symm z).2] : Fin 2 → _) j) =
        ![P.gs • (e37.symm w).2, P.gs • (e37.symm z).2] := by
      funext j; fin_cases j <;> rfl
    have h2 : ((Y.ah.W i).val q.2) ![P.gs • (e37.symm w).2, P.gs • (e37.symm z).2] =
        (∏ _j : Fin 2, P.gs) • ((Y.ah.W i).val q.2) ![(e37.symm w).2, (e37.symm z).2] :=
      (congrArg ((Y.ah.W i).val q.2).toContinuousMultilinearMap e.symm).trans h
    rw [h2]
    simp [Fin.prod_univ_two]
    try ring
  have key : atPoint (phiProdX P Y.ah) q = pullAlt (dpaMX P q.1 : E7 →L[ℝ] E7) (atPoint (phiN Y) q) := by
    ext v
    have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    rw [hv, pullAlt_apply]
    have h3 : (fun i => (dpaMX P q.1 : E7 →L[ℝ] E7) (![v 0, v 1, v 2] i)) =
        ![(dpaMX P q.1 : E7 →L[ℝ] E7) (v 0), (dpaMX P q.1 : E7 →L[ℝ] E7) (v 1),
          (dpaMX P q.1 : E7 →L[ℝ] E7) (v 2)] := by
      funext i; fin_cases i <;> rfl
    have hphiN : atPoint (phiN Y) q =
        ContinuousAlternatingMap.wedge (ContinuousAlternatingMap.wedge (atPoint (dxN Y 0) q)
          (atPoint (dxN Y 1) q)) (atPoint (dxN Y 2) q) +
        ∑ i, ContinuousAlternatingMap.wedge (atPoint (dxN Y i) q) (atPoint (WN Y i) q) := rfl
    rw [h3, phiProdX_apply, hphiN]
    simp only [Fin.sum_univ_three, ContinuousAlternatingMap.add_apply, w12, w11]
    rw [wedge111_apply]
    simp only [wedge12_apply, ContinuousAlternatingMap.wedge_apply_one_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hdx, hW]
  rw [key, h2, ← pullAlt_comp]

theorem cpt_mem_closed (AH : AtiyahHitchinData) (i : AH.Y) {a : E4} (ha : a ∈ ball (atlasC AH i) (atlasρ AH i))
    {κ : ℝ} (hκ : 0 < κ) (hκl : κ ≤ atlasρ AH i / 2) {p : E7} (hp : p ∈ ball (0 : E7) 1) :
    a + κ • wProj p ∈ closedBall (atlasC AH i) (3 / 2 * atlasρ AH i) := by
  have hρ := atlasρ_pos AH i
  have hv1 : ‖p‖ < 1 := by simpa using hp
  have hw : ‖wProj p‖ ≤ 1 := (prc_wProj_norm_le p).trans hv1.le
  rw [mem_ball] at ha
  rw [mem_closedBall]
  calc dist (a + κ • wProj p) (atlasC AH i) ≤ dist (a + κ • wProj p) a + dist a (atlasC AH i) :=
        dist_triangle _ _ _
    _ ≤ κ + atlasρ AH i := by
        refine add_le_add ?_ ha.le
        rw [dist_eq_norm]
        simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
        nlinarith
    _ ≤ _ := by linarith

theorem norm_sq_E7_split (w : E7) :
    ‖w‖ ^ 2 = E7.coord 1 w ^ 2 + E7.coord 2 w ^ 2 + E7.coord 3 w ^ 2 + ‖wProj w‖ ^ 2 := by
  have h1 : ‖w‖ ^ 2 = ∑ i, E7.coord i w * E7.coord i w := E7.norm_sq_eq w
  have e0 : (wProj w).ofLp 0 = E7.coord 0 w := rfl
  have e1 : (wProj w).ofLp 1 = E7.coord 4 w := rfl
  have e2 : (wProj w).ofLp 2 = E7.coord 5 w := rfl
  have e3 : (wProj w).ofLp 3 = E7.coord 6 w := rfl
  rw [h1, prc_E4_norm_sq, e0, e1, e2, e3, Fin.sum_univ_seven]
  ring

theorem abs_coord_le (i : Fin 7) (p : E7) : |E7.coord i p| ≤ ‖p‖ := by
  have h1 : ‖p‖ ^ 2 = ∑ j, E7.coord j p * E7.coord j p := E7.norm_sq_eq p
  have h2 : E7.coord i p * E7.coord i p ≤ ∑ j, E7.coord j p * E7.coord j p :=
    Finset.single_le_sum (f := fun j ↦ E7.coord j p * E7.coord j p) (fun j _ ↦ mul_self_nonneg _)
      (Finset.mem_univ i)
  have h3 : |E7.coord i p| ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [sq_abs, h1, sq]; exact h2
  by_contra h
  push_neg at h
  nlinarith [norm_nonneg p, abs_nonneg (E7.coord i p)]

theorem cpt_lower (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (i : AH.Y) {a : E4}
    (ha : a ∈ ball (atlasC AH i) (atlasρ AH i)) {κ s ρ' c0 m : ℝ} (hκ : 0 < κ) (hκl : κ ≤ atlasρ AH i / 2)
    (hs : 0 < s) (hρ : P.gs * κ = ρ' * s) (hc : |s * P.LT / (P.L2 * P.L3)| ≤ c0) (hm : 0 < m)
    (hmY : ∀ b ∈ closedBall (atlasC AH i) (3 / 2 * atlasρ AH i), ∀ u : E4,
      m * ‖u‖ ^ 2 ≤ ‖(mfderiv 𝓘₄ 𝓘₄ (atlasχ AH i) b) u‖ ^ 2)
    {p : E7} (hp : p ∈ ball (0 : E7) 1) (w : E7) :
    min (1 / (2 + c0 ^ 2)) (ρ' ^ 2 * m) * ‖w‖ ^ 2 ≤
      ‖(s⁻¹ • ((adaptedMap (AHEndFacts.coreYOfEnd AH) (cptChart P AH n₀ i a κ s p) : E7 →L[ℝ] E7).comp
        ((dpaMX P (cptChart P AH n₀ i a κ s p).1 : E7 →L[ℝ] E7).comp
          (mfderiv 𝓘₇ 𝓘₇ (cptChart P AH n₀ i a κ s) p)))) w‖ ^ 2 := by
  obtain ⟨hf, hdf⟩ := mfderiv_affF_cpt AH i ha hκ hκl hp
  have hD : mfderiv 𝓘₇ 𝓘₇ (cptChart P AH n₀ i a κ s) p w =
      e37 (chartT P n₀ s w, (mfderiv 𝓘₄ 𝓘₄ (atlasχ AH i) (a + κ • wProj p)) (κ • wProj w)) := by
    show mfderiv 𝓘₇ 𝓘₇ (rawChart AH n₀ (chartT P n₀ s) _) p w = _
    rw [rawChart_mfderiv AH _ _ _ p w hf, hdf]
    rfl
  set c := s * P.LT / (P.L2 * P.L3) with hcdef
  set b := a + κ • wProj p with hb
  have hbm : b ∈ closedBall (atlasC AH i) (3 / 2 * atlasρ AH i) := cpt_mem_closed AH i ha hκ hκl hp
  set x : E3 := dpaLam P (cptChart P AH n₀ i a κ s p).1 (chartT P n₀ s w) with hx
  set y' : TangentSpace 𝓘₄ (cptChart P AH n₀ i a κ s p).2 :=
    P.gs • (mfderiv 𝓘₄ 𝓘₄ (atlasχ AH i) b) (κ • wProj w) with hy'
  have hvec : ((adaptedMap (AHEndFacts.coreYOfEnd AH) (cptChart P AH n₀ i a κ s p) : E7 →L[ℝ] E7).comp
      ((dpaMX P (cptChart P AH n₀ i a κ s p).1 : E7 →L[ℝ] E7).comp
        (mfderiv 𝓘₇ 𝓘₇ (cptChart P AH n₀ i a κ s) p))) w =
      adaptedMap (AHEndFacts.coreYOfEnd AH) (cptChart P AH n₀ i a κ s p) (e37 (x, y')) := by
    show adaptedMap (AHEndFacts.coreYOfEnd AH) (cptChart P AH n₀ i a κ s p)
      (dpaMX P (cptChart P AH n₀ i a κ s p).1 (mfderiv 𝓘₇ 𝓘₇ (cptChart P AH n₀ i a κ s) p w)) = _
    rw [hD, dpaMX_apply, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hN := adapted_norm_sq (AHEndFacts.coreYOfEnd AH) (cptChart P AH n₀ i a κ s p) x y'
  have hxj : ∀ j : Fin 3, x j = s * lamS c j p ![w] := fun j ↦ by
    have h := congrArg (fun F : Alt 1 ↦ F ![w]) (reading_lam_cpt P n₀ s p j)
    have e : (fun i : Fin 1 ↦ chartT P n₀ s (![w] i)) = ![chartT P n₀ s w] := by
      funext i; fin_cases i; rfl
    have h2 : ((lamN P j (n₀ + chartT P n₀ s p)).compContinuousLinearMap (chartT P n₀ s)) ![w] = x j :=
      (congrArg (fun f : Fin 1 → E3 ↦ (lamN P j (n₀ + chartT P n₀ s p)) f) e).trans
        (dpa_lamN_apply P (n₀ + chartT P n₀ s p) (chartT P n₀ s w) j)
    have h3 : (s • lamS c j p) ![w] = s * lamS c j p ![w] := rfl
    exact h2.symm.trans (h.trans h3)
  obtain ⟨l0, l1, l2⟩ := lamS_apply c p ![w]
  set X1 := E7.coord 1 w with hX1
  set X2 := E7.coord 2 w with hX2
  set X3 := E7.coord 3 w with hX3
  set kk := c * E7.coord 2 p with hkk
  have hx2 : ‖x‖ ^ 2 = s ^ 2 * ((X1 + (-kk) * X3) ^ 2 + X2 ^ 2 + X3 ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    rw [hxj 0, hxj 1, hxj 2]
    have := l0; have := l1; have := l2
    simp only [Matrix.cons_val_zero] at *
    show (s * lamS c 0 p ![w]) ^ 2 + (s * lamS c 1 p ![w]) ^ 2 + (s * lamS c 2 p ![w]) ^ 2 = _
    rw [l0, l1, l2]
    ring
  have hy2 : ρ' ^ 2 * s ^ 2 * m * ‖wProj w‖ ^ 2 ≤ ‖y'‖ ^ 2 := by
    have h1 := hmY b hbm (κ • wProj w)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ, mul_pow] at h1
    have e : P.gs ^ 2 * κ ^ 2 = ρ' ^ 2 * s ^ 2 := by rw [← mul_pow, hρ, mul_pow]
    have h2 : ‖y'‖ ^ 2 = P.gs ^ 2 * ‖(mfderiv 𝓘₄ 𝓘₄ (atlasχ AH i) b) (κ • wProj w)‖ ^ 2 := by
      have := norm_smul P.gs ((mfderiv 𝓘₄ 𝓘₄ (atlasχ AH i) b) (κ • wProj w))
      rw [Real.norm_eq_abs, abs_of_pos P.gs_pos] at this
      show (‖P.gs • (mfderiv 𝓘₄ 𝓘₄ (atlasχ AH i) b) (κ • wProj w)‖) ^ 2 = _
      rw [this, mul_pow]
    rw [h2]
    calc ρ' ^ 2 * s ^ 2 * m * ‖wProj w‖ ^ 2 = P.gs ^ 2 * (m * (κ ^ 2 * ‖wProj w‖ ^ 2)) := by
          rw [← e]; ring
      _ ≤ _ := by gcongr
  have hkabs : |kk| ≤ c0 := by
    rw [hkk, abs_mul]
    have h1 : |E7.coord 2 p| ≤ 1 := by
      have := abs_coord_le 2 p
      have hp1 : ‖p‖ < 1 := by simpa using hp
      linarith
    calc |c| * |E7.coord 2 p| ≤ |c| * 1 := by gcongr
      _ ≤ c0 := by rw [mul_one]; exact hc
  have hlow : (1 / (2 + c0 ^ 2)) * (X1 ^ 2 + X2 ^ 2 + X3 ^ 2) ≤
      (X1 + (-kk) * X3) ^ 2 + X2 ^ 2 + X3 ^ 2 := by
    have hk2 : kk ^ 2 ≤ c0 ^ 2 := by
      have := sq_le_sq' (abs_le.1 hkabs).1 (abs_le.1 hkabs).2
      exact this
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have hk3 : 0 ≤ c0 ^ 2 - kk ^ 2 := sub_nonneg.2 hk2
    nlinarith [sq_nonneg (kk * (X1 + (-kk) * X3) - X3), sq_nonneg X2, sq_nonneg X3, sq_nonneg (X1 + (-kk) * X3),
      mul_nonneg hk3 (sq_nonneg X3), mul_nonneg hk3 (sq_nonneg (X1 + (-kk) * X3)), mul_nonneg hk3 (sq_nonneg X2)]
  have hsplit := norm_sq_E7_split w
  have key : ‖(s⁻¹ • ((adaptedMap (AHEndFacts.coreYOfEnd AH) (cptChart P AH n₀ i a κ s p) : E7 →L[ℝ] E7).comp
        ((dpaMX P (cptChart P AH n₀ i a κ s p).1 : E7 →L[ℝ] E7).comp
          (mfderiv 𝓘₇ 𝓘₇ (cptChart P AH n₀ i a κ s) p)))) w‖ ^ 2 =
      s⁻¹ ^ 2 * (‖x‖ ^ 2 + ‖y'‖ ^ 2) := by
    show ‖s⁻¹ • ((adaptedMap (AHEndFacts.coreYOfEnd AH) (cptChart P AH n₀ i a κ s p) : E7 →L[ℝ] E7).comp
        ((dpaMX P (cptChart P AH n₀ i a κ s p).1 : E7 →L[ℝ] E7).comp
          (mfderiv 𝓘₇ 𝓘₇ (cptChart P AH n₀ i a κ s) p)) w)‖ ^ 2 = _
    rw [hvec, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), hN]
    rfl
  rw [key, hx2]
  have hs2 : s⁻¹ ^ 2 * s ^ 2 = 1 := by field_simp
  have hmu1 : min (1 / (2 + c0 ^ 2)) (ρ' ^ 2 * m) ≤ 1 / (2 + c0 ^ 2) := min_le_left _ _
  have hmu2 : min (1 / (2 + c0 ^ 2)) (ρ' ^ 2 * m) ≤ ρ' ^ 2 * m := min_le_right _ _
  have hX : 0 ≤ X1 ^ 2 + X2 ^ 2 + X3 ^ 2 := by positivity
  have hW : 0 ≤ ‖wProj w‖ ^ 2 := by positivity
  have hs2pos : 0 < s⁻¹ ^ 2 := by positivity
  calc min (1 / (2 + c0 ^ 2)) (ρ' ^ 2 * m) * ‖w‖ ^ 2
      = min (1 / (2 + c0 ^ 2)) (ρ' ^ 2 * m) * (X1 ^ 2 + X2 ^ 2 + X3 ^ 2) +
        min (1 / (2 + c0 ^ 2)) (ρ' ^ 2 * m) * ‖wProj w‖ ^ 2 := by rw [hsplit]; ring
    _ ≤ (1 / (2 + c0 ^ 2)) * (X1 ^ 2 + X2 ^ 2 + X3 ^ 2) + (ρ' ^ 2 * m) * ‖wProj w‖ ^ 2 := by
        gcongr
    _ ≤ ((X1 + (-kk) * X3) ^ 2 + X2 ^ 2 + X3 ^ 2) + (ρ' ^ 2 * m) * ‖wProj w‖ ^ 2 := by gcongr
    _ = s⁻¹ ^ 2 * (s ^ 2 * ((X1 + (-kk) * X3) ^ 2 + X2 ^ 2 + X3 ^ 2)) + s⁻¹ ^ 2 * (ρ' ^ 2 * s ^ 2 * m * ‖wProj w‖ ^ 2) := by
        field_simp
    _ ≤ _ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hy2) hs2pos.le

end Phi1RR2
end Approx
end EinsteinSmallDiameter
