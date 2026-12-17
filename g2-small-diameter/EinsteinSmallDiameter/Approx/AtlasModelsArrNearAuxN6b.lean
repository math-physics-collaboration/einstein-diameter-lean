import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN6a
import EinsteinSmallDiameter.Approx.AtlasModelsArrFarAux4
import EinsteinSmallDiameter.Approx.AtlasModelsArrFarAux3
import EinsteinSmallDiameter.Approx.AtlasModelsTransArrCore
import EinsteinSmallDiameter.Approx.AtlasModelsTransArrAlg
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxC4
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighWeightAux3

/-!
# `arrN_phiStd0`: the `φ₀^b`-reading of the array chart from the `θ̃`-reading

`n6_phiStd0`: the statement of the lemma `arrN_phiStd0`, proved from the statement of `arrN_theta` (taken as the hypothesis
`ArrNThetaStmt`, so that the file does not import `AtlasModelsArrNear2`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 3

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear

open Construction Existence Nil Models ChartNorm Curv BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- The statement of `arrN_theta` (a `Prop`, so that the lemma can be fed to `n6_phiStd0`). -/
def ArrNThetaStmt (hI : FamilyScales Is) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) : Prop :=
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

/-- Jets under `q ↦ L (h (A q))` (generic spaces). -/
theorem n6_jets_transfer {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (Aeq : E7 ≃ₗᵢ[ℝ] E7) (L : V →L[ℝ] W) (hL : ‖L‖ ≤ 1) (h : E7 → V) (p : E7)
    {j : ℕ} (hh : ContDiffAt ℝ j h (Aeq p)) :
    ‖iteratedFDeriv ℝ j (fun q => L (h (Aeq q))) p‖ ≤ ‖iteratedFDeriv ℝ j h (Aeq p)‖ := by
  have hG : ContDiffAt ℝ j (fun q => h (Aeq q)) p :=
    hh.comp p Aeq.toContinuousLinearEquiv.contDiff.contDiffAt
  have h1 := L.norm_iteratedFDeriv_comp_left (f := fun q => h (Aeq q)) (x := p) (n := j) hG
    (by exact_mod_cast le_rfl)
  have e2 : ‖iteratedFDeriv ℝ j (h ∘ Aeq) p‖ = ‖iteratedFDeriv ℝ j h (Aeq p)‖ :=
    Aeq.norm_iteratedFDeriv_comp_right h p j
  have e3 : (L ∘ fun q => h (Aeq q)) = fun q => L (h (Aeq q)) := rfl
  rw [e3] at h1
  calc _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j (fun q => h (Aeq q)) p‖ := h1
    _ ≤ 1 * ‖iteratedFDeriv ℝ j (fun q => h (Aeq q)) p‖ := by gcongr
    _ = _ := by rw [one_mul]; exact e2

/-- The pull-back of `dx⁰` by `afVec F`. -/
theorem n6_pull_abxJ (F : Fam) : pullAlt (arrAfL F) (abxJ (E7.coord 0)) = abxJ (E7.coord 0) := by
  ext v
  simp only [pullAlt_apply]
  show abxJ (E7.coord 0) (fun i => arrAfL F (v i)) = abxJ (E7.coord 0) v
  have h1 : (fun i => arrAfL F (v i)) = ![arrAfL F (v 0)] := by
    funext i; fin_cases i; rfl
  have h2 : v = ![v 0] := by funext i; fin_cases i; rfl
  rw [h1, abxJ_apply]
  conv_rhs => rw [h2, abxJ_apply]
  exact tra_afVec_coord0 F (v 0)


set_option maxHeartbeats 3200000 in
/-- **`arrN_phiStd0`** (statement of the lemma), from the statement of `arrN_theta`. -/
theorem n6_phiStd0 (hI : FamilyScales Is) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ)
    (hθ : ArrNThetaStmt hI C K Kt Cp) :
    ∃ (N₁ : ℕ) (Kp : ℝ), 0 ≤ Kp ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v), ∀ j ≤ 2,
        ‖iteratedFDeriv ℝ j (fun q ↦ (hiS hI Sf k p₀)⁻¹ ^ 3 • chartReading
            (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v) (phiStd0 (Is (k + Sf.N₀))) q -
            stdPhi) p‖ ≤ Kp * arrErr3 hI Sf k p₀ Rm := by
  obtain ⟨Nθ, Kθ, hKθ, hθ'⟩ := hθ
  obtain ⟨Nb, Cg2, hCg2, hch⟩ := arrG_chart hI C K Kt Cp
  obtain ⟨R₁, hR₁, hRe⟩ := hI.R_eq
  obtain ⟨Nn, hnum⟩ := hiC_num hI 0 le_rfl
  obtain ⟨Nx, hNx⟩ := whn_hiRX_ge hI 1
  obtain ⟨Ne, hε⟩ := bt_eps_small hI 1 one_pos
  set q : ℝ := 1 / (50 * R₁) with hq
  have hq0 : 0 ≤ q := by positivity
  set M : ℝ := 432 + Kθ * (1 + 2 * q) with hM
  obtain ⟨Cc, hCc, hcore⟩ := n6_core M
  set A0 : ℝ := (432 + 5 * Kθ) + 2 * (432 + Kθ) ^ 2 + 32 * Kθ ^ 2 * q + 8 * Kθ with hA0
  have hA00 : 0 ≤ A0 := by positivity
  refine ⟨max (max (max Nb Nθ) (max Nn Nx)) ⌈Ne⌉₊, Cc * A0, by positivity, ?_⟩
  intro Sf hT k p₀ fr Rm hA v hv p hp j hj
  have hNN : max (max (max Nb Nθ) (max Nn Nx)) ⌈Ne⌉₊ ≤ Sf.N₀ := hT.2.2.2
  have hTb : TailHyp C K Kt Cp Nb Sf := arrF_tail_mono hT (by omega)
  have hTθ : TailHyp C K Kt Cp Nθ Sf := arrF_tail_mono hT (by omega)
  have hNn : Nn ≤ Sf.N₀ := by omega
  have hNx' : Nx ≤ Sf.N₀ := by omega
  have hNe : Ne ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil Ne
    have h2 : (⌈Ne⌉₊ : ℝ) ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
      exact_mod_cast (show ⌈Ne⌉₊ ≤ k + Sf.N₀ by omega)
    linarith
  obtain ⟨hε0, hε3, hE1⟩ := hε (k + Sf.N₀) hNe
  have hs0 := whn_s_pos hI Sf k p₀
  have hsLb := whn_s_le_Lb hI Sf k p₀
  have hRm2 : 2 ≤ Rm := hA.2.1
  have hRm0 : 0 < Rm := by linarith
  set m := arrM hI Sf k p₀ fr with hm
  set s := hiS hI Sf k p₀ with hsdef
  have hrad := arrS_rad_pos m hRm0 hv
  have hrad1 : m.rad v ≤ 1 := min_le_left _ _
  have hdv : 1 / Rm ≤ infDist v m.L := hv.2
  have hradlow : 1 / (2 * Rm) ≤ m.rad v := by
    unfold FlatModel.rad
    refine le_min ?_ ?_
    · rw [div_le_one (by positivity)]; linarith
    · have : 1 / (2 * Rm) = 1 / Rm / 2 := by field_simp
      rw [this]; linarith
  -- the chart data
  obtain ⟨-, hallc⟩ := hch Sf hTb k p₀ fr Rm hA
  obtain ⟨hproj, hu⟩ := hallc v hv
  set c := arrCentre (Is (k + Sf.N₀)) p₀ fr s v with hcdef
  set Φ0 := bulkChartUp (Is (k + Sf.N₀)) c s with hΦ0def
  have hsurj : ∀ y : E7, ∃ u, afVec fr.F u = y ∧ ‖u‖ = ‖y‖ := fun y =>
    ⟨(arrF_afEq fr.F).symm y, by rw [← arrF_afEq_apply]; simp, by simp⟩
  have hu37 : ∀ u : E7, ‖u‖ ≤ m.rad v → ‖u‖ ≤ 37 / 20 * m.rad v := fun u hu' => by linarith
  have hdom : ∀ y ∈ ball (0 : E7) (m.rad v), ∀ τ ∈ Icc (0 : ℝ) 1,
      (τ, c) ∈ TauCeti.flowDomain (hVec (Is (k + Sf.N₀)) (s • v16 y)) := by
    intro y hy τ hτ
    obtain ⟨u, hu1, hu2⟩ := hsurj y
    have := ((hu u (hu37 u (by rw [hu2]; exact (mem_ball_zero_iff.1 hy).le))).1 τ hτ)
    rwa [hu1] at this
  have hG : ∀ y ∈ ball (0 : E7) (m.rad v), toE6 (bulkProj (Is (k + Sf.N₀)).D (Φ0 y)) =
      abxBase (Is (k + Sf.N₀)).P s (toE6 (bulkProj (Is (k + Sf.N₀)).D c)) y := fun y hy =>
    abx_chartUp_base (Is (k + Sf.N₀)) c s y (hdom y hy 1 ⟨zero_le_one, le_rfl⟩)
  have hΦM : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Φ0 (ball 0 (m.rad v)) := by
    intro y hy
    have := abx_chart_smoothAt (Is (k + Sf.N₀)) c s (w := fun x => x) contDiff_id (v₀ := y)
      (hdom y hy 1 ⟨zero_le_one, le_rfl⟩)
    exact this.contMDiffWithinAt
  have hΦsm : ∀ y ∈ ball (0 : E7) (m.rad v), ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ0 y := fun y hy =>
    (hΦM y hy).contMDiffAt (isOpen_ball.mem_nhds hy)
  -- the `θ̃`-error in the `x` variable
  set P := (Is (k + Sf.N₀)).P with hP
  set Aeq := arrF_afEq fr.F with hAeq
  set ℓe : E7 → Alt 1 := fun x => s⁻¹ • chartReading Φ0 (thetaCover (Is (k + Sf.N₀)).D).val x -
    abxJ (E7.coord 0) with hℓe
  obtain ⟨hθc, hθj⟩ := hθ' Sf hTθ k p₀ fr Rm hA v hv
  have hrad13 : m.rad v < 13 / 10 * m.rad v := by linarith
  have hsymm_mem : ∀ x ∈ ball (0 : E7) (m.rad v), Aeq.symm x ∈ ball (0 : E7) (13 / 10 * m.rad v) := by
    intro x hx
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
    exact (mem_ball_zero_iff.1 hx).trans hrad13
  have hsymm_mem' : ∀ x ∈ ball (0 : E7) (m.rad v), Aeq.symm x ∈ ball (0 : E7) (m.rad v) := by
    intro x hx
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_ball_zero_iff.1 hx
  have htra : ∀ y ∈ ball (0 : E7) (m.rad v), traErr (Is (k + Sf.N₀)) (traPhi (Is (k + Sf.N₀)) p₀ fr s v) s y =
      arrF_pullL (arrAfL fr.F) (ℓe (afVec fr.F y)) := by
    intro y hy
    have hpm : afVec fr.F y ∈ ball (0 : E7) (m.rad v) := by
      rw [mem_ball_zero_iff, arrF_afVec_norm]; exact mem_ball_zero_iff.1 hy
    have hΦd : MDifferentiableAt 𝓘₇ 𝓘₇ Φ0 (afVec fr.F y) :=
      ((hΦM _ hpm).contMDiffAt (isOpen_ball.mem_nhds hpm)).mdifferentiableAt (by simp)
    have h := arrF_reading_aff fr.F Φ0 (thetaCover (Is (k + Sf.N₀)).D).val 0 y
      (by simpa using hΦd)
    simp only [sub_zero] at h
    show s⁻¹ • chartReading (fun x => Φ0 (afVec fr.F x)) (thetaCover (Is (k + Sf.N₀)).D).val y -
      abxJ (E7.coord 0) = _
    rw [h, map_sub, map_smul, arrF_pullL_apply, arrF_pullL_apply, n6_pull_abxJ]
  set L1 : Alt 1 →L[ℝ] Alt 1 := arrF_pullL (k := 1) ((Aeq.symm.toContinuousLinearEquiv : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
    with hL1
  have hL1n : ‖L1‖ ≤ 1 := by
    refine arrF_pullL_norm_le _ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    simp
  have hℓeq : ∀ x ∈ ball (0 : E7) (m.rad v), ℓe x = L1 (traErr (Is (k + Sf.N₀)) (traPhi (Is (k + Sf.N₀)) p₀ fr s v) s
      (Aeq.symm x)) := by
    intro x hx
    rw [htra _ (hsymm_mem' x hx), hL1, arrF_pullL_apply, arrF_pullL_apply]
    have e : afVec fr.F (Aeq.symm x) = x := by
      rw [← arrF_afEq_apply]; exact Aeq.apply_symm_apply x
    rw [e]
    ext w
    simp only [pullAlt_apply]
    congr 1
    funext i
    show w i = arrAfL fr.F (Aeq.symm (w i))
    rw [arrS_afL_apply, ← arrF_afEq_apply, Aeq.apply_symm_apply]
  have hℓc : ContDiffOn ℝ 2 ℓe (ball 0 (m.rad v)) := by
    have h1 : ContDiffOn ℝ 2 (fun x => L1 (traErr (Is (k + Sf.N₀)) (traPhi (Is (k + Sf.N₀)) p₀ fr s v) s
        (Aeq.symm x))) (ball 0 (m.rad v)) :=
      L1.contDiff.comp_contDiffOn ((hθc.of_le (by norm_cast)).comp
        Aeq.symm.toContinuousLinearEquiv.contDiff.contDiffOn hsymm_mem)
    exact h1.congr hℓeq
  -- the scalars
  set e := hiErr Sf k with he
  have he0 : 0 ≤ e := hiErr_nonneg Sf k
  have hX1 : 1 ≤ hiRX Sf k := hNx Sf hNx' k
  have he1 : e ≤ 1 := by
    rw [he, hiC_hiErr_eq]
    exact pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ hX1)
  have hE0 : 0 ≤ Scales.ε P * Real.log (1 / Scales.ε P) :=
    mul_nonneg hε0.le (Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith))
  obtain ⟨hmρ, hB, -⟩ := hnum Sf hNn k s 1 hs0 hsLb le_rfl (by linarith)
  have hμ : Scales.mt P * s ≤ 36 * e := by
    have : (1 : ℝ) ^ 3 * (Scales.mt P * s + Scales.ε P * Real.log (1 / Scales.ε P) * 1) ≤ 36 * e := hB
    nlinarith
  have hμ0 : 0 ≤ Scales.mt P * s := mul_nonneg (abx_mt_nonneg P) hs0.le
  set a : ℝ := P.gs / s with ha
  have ha0 : 0 ≤ a := div_nonneg P.gs_pos.le hs0.le
  have hRa : Rm * a ≤ q := by
    have h50 : 50 * P.R * Rm ≤ s := hA.2.2.2.1
    rw [hRe (k + Sf.N₀)] at h50
    rw [ha, hq, ← mul_div_assoc, div_le_div_iff₀ hs0 (by positivity)]
    nlinarith [P.gs_pos]
  have hrad_pow : ∀ n : ℕ, (1 / m.rad v) ^ n ≤ (2 * Rm) ^ n := fun n => by
    refine pow_le_pow_left₀ (by positivity) ?_ n
    rw [div_le_iff₀ hrad]
    rw [div_le_iff₀ (by positivity)] at hradlow
    linarith
  have hgs : ∀ n : ℕ, P.gs / (s * m.rad v ^ n) ≤ a * (2 * Rm) ^ n := fun n => by
    calc P.gs / (s * m.rad v ^ n) = a * (1 / m.rad v) ^ n := by
          rw [ha, one_div, inv_pow, div_mul_eq_mul_div, mul_comm, ← div_eq_mul_inv]
          field_simp
      _ ≤ a * (2 * Rm) ^ n := mul_le_mul_of_nonneg_left (hrad_pow n) ha0
  set τ₀ : ℝ := Kθ * (e + a * (2 * Rm) ^ 1) with hτ₀
  set τ₁ : ℝ := Kθ * (e + a * (2 * Rm) ^ 2) with hτ₁
  set τ₂ : ℝ := Kθ * (e + a * (2 * Rm) ^ 3) with hτ₂
  have hτ0 : 0 ≤ τ₀ := by positivity
  have hτ1 : 0 ≤ τ₁ := by positivity
  have hτ2 : 0 ≤ τ₂ := by positivity
  have hRm1 : 1 ≤ Rm := by linarith
  have hM0 : 12 * (Scales.mt P * s) + τ₀ ≤ M := by
    have h1 : a * (2 * Rm) ^ 1 ≤ 2 * q := by rw [pow_one]; nlinarith
    calc 12 * (Scales.mt P * s) + τ₀ ≤ 432 + Kθ * (1 + 2 * q) := by
          have : Kθ * (e + a * (2 * Rm) ^ 1) ≤ Kθ * (1 + 2 * q) := by gcongr
          linarith
      _ = M := rfl
  have hℓj : ∀ x ∈ ball (0 : E7) (m.rad v),
      ‖iteratedFDeriv ℝ 0 ℓe x‖ ≤ τ₀ ∧ ‖iteratedFDeriv ℝ 1 ℓe x‖ ≤ τ₁ ∧ ‖iteratedFDeriv ℝ 2 ℓe x‖ ≤ τ₂ := by
    have key : ∀ x ∈ ball (0 : E7) (m.rad v), ∀ n ≤ 2, ‖iteratedFDeriv ℝ n ℓe x‖ ≤
        Kθ * (e + a * (2 * Rm) ^ (n + 1)) := by
      intro x hx n hn
      have hxm := hsymm_mem x hx
      have hev : ℓe =ᶠ[nhds x] fun q => L1 (traErr (Is (k + Sf.N₀)) (traPhi (Is (k + Sf.N₀)) p₀ fr s v) s
          (Aeq.symm q)) := by
        filter_upwards [isOpen_ball.mem_nhds hx] with q hq using hℓeq q hq
      rw [(hev.iteratedFDeriv ℝ n).self_of_nhds]
      have hcd : ContDiffAt ℝ n (traErr (Is (k + Sf.N₀)) (traPhi (Is (k + Sf.N₀)) p₀ fr s v) s) (Aeq.symm x) :=
        (hθc.contDiffAt (isOpen_ball.mem_nhds hxm)).of_le (by exact_mod_cast hn.trans (by norm_num))
      refine (n6_jets_transfer Aeq.symm L1 hL1n _ x hcd).trans ?_
      refine (hθj _ hxm n (hn.trans (by norm_num))).trans ?_
      gcongr
      exact hgs (n + 1)
    intro x hx
    have k0 := key x hx 0 (by norm_num)
    have k1 := key x hx 1 (by norm_num)
    have k2 := key x hx 2 (by norm_num)
    exact ⟨k0, k1, k2⟩
  obtain ⟨hcc, hcb⟩ := hcore (Is (k + Sf.N₀)) hs0 hmρ Φ0 hrad hrad1 hΦsm (toE6 (bulkProj (Is (k + Sf.N₀)).D c)) hG
    τ₀ τ₁ τ₂ hτ0 hτ1 hτ2 hM0 hℓc hℓj
  -- the transfer to the point `p`
  have hsqr : ∀ x : E7, ‖x‖ < m.rad v → sqBall (13 / 10 * m.rad v) x = x := fun x hx =>
    acpt_sqBall_eq (by positivity) (by linarith)
  have hpm : ‖p - v‖ < m.rad v := by rw [← dist_eq_norm]; exact mem_ball.1 hp
  have hev : (fun q => s⁻¹ ^ 3 • chartReading (arrUp (Is (k + Sf.N₀)) p₀ fr s m v) (phiStd0 (Is (k + Sf.N₀))) q -
      stdPhi) =ᶠ[𝓝 p] fun q => (arrF_pullL (arrAfL fr.F) : Alt 3 →L[ℝ] Alt 3)
        ((fun y => s⁻¹ ^ 3 • chartReading Φ0 (phiStd0 (Is (k + Sf.N₀))) y - stdPhi) (arrF_afEq fr.F (q - v))) := by
    filter_upwards [isOpen_ball.mem_nhds hp] with q hq
    have hqm : ‖q - v‖ < m.rad v := by rw [← dist_eq_norm]; exact mem_ball.1 hq
    have hevΦ : arrUp (Is (k + Sf.N₀)) p₀ fr s m v =ᶠ[nhds q] fun x => Φ0 (afVec fr.F (x - v)) := by
      filter_upwards [isOpen_ball.mem_nhds hq] with x hx
      have hxm : ‖x - v‖ < m.rad v := by rw [← dist_eq_norm]; exact mem_ball.1 hx
      show Φ0 (afVec fr.F (sqBall (13 / 10 * m.rad v) (x - v))) = Φ0 (afVec fr.F (x - v))
      rw [hsqr _ hxm]
    have hpm' : afVec fr.F (q - v) ∈ ball (0 : E7) (m.rad v) := by
      rw [mem_ball_zero_iff, arrF_afVec_norm]; exact hqm
    have hΦd : MDifferentiableAt 𝓘₇ 𝓘₇ Φ0 (afVec fr.F (q - v)) :=
      ((hΦM _ hpm').contMDiffAt (isOpen_ball.mem_nhds hpm')).mdifferentiableAt (by simp)
    show s⁻¹ ^ 3 • chartReading (arrUp (Is (k + Sf.N₀)) p₀ fr s m v) (phiStd0 (Is (k + Sf.N₀))) q - stdPhi = _
    rw [cvr_reading_congr hevΦ, arrF_reading_aff fr.F Φ0 _ v q hΦd]
    show _ = (arrF_pullL (arrAfL fr.F) : Alt 3 →L[ℝ] Alt 3)
      (s⁻¹ ^ 3 • chartReading Φ0 (phiStd0 (Is (k + Sf.N₀))) (afVec fr.F (q - v)) - stdPhi)
    rw [map_sub, map_smul, arrF_pullL_apply, arrF_pullL_apply, arrF_pull_phi]
  rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
  have hpm' : arrF_afEq fr.F (p - v) ∈ ball (0 : E7) (m.rad v) := by
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]; exact hpm
  have hcda : ContDiffAt ℝ j (fun y => s⁻¹ ^ 3 • chartReading Φ0 (phiStd0 (Is (k + Sf.N₀))) y - stdPhi)
      (arrF_afEq fr.F (p - v)) :=
    (hcc.contDiffAt (isOpen_ball.mem_nhds hpm')).of_le (by exact_mod_cast hj)
  refine (arrF_jets_transfer (arrF_afEq fr.F) _ (arrF_pullL_norm_le _ (arrF_afL_norm_le _)) _ v p hcda).trans ?_
  obtain ⟨b0, b1, b2⟩ := hcb _ hpm'
  -- the arithmetic
  have hE : arrErr3 hI Sf k p₀ Rm = e + Rm ^ 3 * a := by
    unfold arrErr3; rw [ha]; ring
  rw [hE]
  set X : ℝ := Rm * a with hXdef
  set Z : ℝ := Rm ^ 2 * a with hZdef
  set Y : ℝ := Rm ^ 3 * a with hYdef
  have hX0 : 0 ≤ X := by positivity
  have hZ0 : 0 ≤ Z := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hXZ : X ≤ Z := by
    rw [hXdef, hZdef]; nlinarith [mul_nonneg ha0 (sub_nonneg.2 hRm1), mul_nonneg ha0 hRm0.le]
  have hZY : Z ≤ Y := by
    rw [hZdef, hYdef]
    have : Rm ^ 2 ≤ Rm ^ 3 := by nlinarith [sq_nonneg Rm]
    exact mul_le_mul_of_nonneg_right this ha0
  have hZ2 : Z ^ 2 ≤ q * Y := by
    have : Z ^ 2 = X * Y := by rw [hZdef, hXdef, hYdef]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hRa hY0 |>.trans (le_of_eq (by ring))
  have eτ₀ : τ₀ = Kθ * e + 2 * Kθ * X := by rw [hτ₀, hXdef]; ring
  have eτ₁ : τ₁ = Kθ * e + 4 * Kθ * Z := by rw [hτ₁, hZdef]; ring
  have eτ₂ : τ₂ = Kθ * e + 8 * Kθ * Y := by rw [hτ₂, hYdef]; ring
  have hEn : 0 ≤ e + Y := by linarith
  have hA0' : ∀ c : ℝ, c ≤ A0 → c * (e + Y) ≤ A0 * (e + Y) := fun c hc =>
    mul_le_mul_of_nonneg_right hc hEn
  have hη0 : 12 * (Scales.mt P * s) + τ₀ ≤ A0 * (e + Y) := by
    refine le_trans ?_ (hA0' (432 + 5 * Kθ) (by rw [hA0]; nlinarith [sq_nonneg (432 + Kθ), mul_nonneg (sq_nonneg Kθ) hq0, hKθ]))
    rw [eτ₀]
    nlinarith [mul_nonneg hKθ he0, mul_nonneg hKθ (sub_nonneg.2 (hXZ.trans hZY)), mul_nonneg hKθ hY0]
  have hη1 : 12 * (Scales.mt P * s) + τ₁ ≤ A0 * (e + Y) := by
    refine le_trans ?_ (hA0' (432 + 5 * Kθ) (by rw [hA0]; nlinarith [sq_nonneg (432 + Kθ), mul_nonneg (sq_nonneg Kθ) hq0, hKθ]))
    rw [eτ₁]
    nlinarith [mul_nonneg hKθ he0, mul_nonneg hKθ (sub_nonneg.2 hZY), mul_nonneg hKθ hY0]
  have hη2 : (12 * (Scales.mt P * s) + τ₁) ^ 2 + τ₂ ≤ A0 * (e + Y) := by
    have h1 : 12 * (Scales.mt P * s) + τ₁ ≤ (432 + Kθ) * e + 4 * Kθ * Z := by rw [eτ₁]; nlinarith
    have h0 : 0 ≤ 12 * (Scales.mt P * s) + τ₁ := by positivity
    have h2 : (12 * (Scales.mt P * s) + τ₁) ^ 2 ≤ ((432 + Kθ) * e + 4 * Kθ * Z) ^ 2 := pow_le_pow_left₀ h0 h1 2
    have h3 : ((432 + Kθ) * e + 4 * Kθ * Z) ^ 2 ≤ 2 * (432 + Kθ) ^ 2 * e ^ 2 + 32 * Kθ ^ 2 * Z ^ 2 := by
      nlinarith [sq_nonneg ((432 + Kθ) * e - 4 * Kθ * Z)]
    have h4 : e ^ 2 ≤ e := by nlinarith
    have h5 : 2 * (432 + Kθ) ^ 2 * e ^ 2 ≤ 2 * (432 + Kθ) ^ 2 * e := by gcongr
    have h6 : 32 * Kθ ^ 2 * Z ^ 2 ≤ 32 * Kθ ^ 2 * (q * Y) := by gcongr
    have h7 : τ₂ ≤ 8 * Kθ * (e + Y) := by rw [eτ₂]; nlinarith [mul_nonneg hKθ he0]
    rw [hA0]
    nlinarith [mul_nonneg (sq_nonneg (432 + Kθ)) he0, mul_nonneg (sq_nonneg Kθ) (mul_nonneg hq0 hY0),
      mul_nonneg hKθ he0, mul_nonneg hKθ hY0, mul_nonneg (sq_nonneg (432 + Kθ)) hY0,
      mul_nonneg (mul_nonneg (sq_nonneg Kθ) hq0) he0]
  interval_cases j
  · rw [norm_iteratedFDeriv_zero]
    calc _ ≤ Cc * (12 * (Scales.mt P * s) + τ₀) := b0
      _ ≤ Cc * (A0 * (e + Y)) := mul_le_mul_of_nonneg_left hη0 hCc
      _ = _ := by ring
  · calc _ ≤ Cc * (12 * (Scales.mt P * s) + τ₁) := b1
      _ ≤ Cc * (A0 * (e + Y)) := mul_le_mul_of_nonneg_left hη1 hCc
      _ = _ := by ring
  · calc _ ≤ Cc * ((12 * (Scales.mt P * s) + τ₁) ^ 2 + τ₂) := b2
      _ ≤ Cc * (A0 * (e + Y)) := mul_le_mul_of_nonneg_left hη2 hCc
      _ = _ := by ring

end ArrNear
end Approx
end EinsteinSmallDiameter
