import EinsteinSmallDiameter.Existence.PackageSplit2AuxD5
import EinsteinSmallDiameter.Existence.PackageSplit1AuxW
import EinsteinSmallDiameter.Existence.PackageSplit1AuxM
import EinsteinSmallDiameter.Existence.PackageFieldsIdentity
import EinsteinSmallDiameter.Existence.JetIdentityNoether

/-!
# Helpers of `PackageSplit2.lean` (jet identities): `dirac_eq_diracDiff`

`hj_dirac_eq` is the statement of `dirac_eq_diracDiff` with `diracDiff φ η μ` written pointwise as
`y ↦ ddP (φ y) (η y) (μ y)` (equal by unfolding; `diracDiff` itself is defined in `PackageSplit2.lean`).
Route: `φ' = φ + η` is `C¹` and positive (`hd_chartDD`), `dφ' = τ₀Θ(φ') + μ` (from the equation and `T₁_add`),
so `Θ(φ') = d((φ' - F)/τ₀)` with `F = ι_Vψ + uφ` is weakly closed, hence closed (`hj_weak_unique`), and
`lem_identity_C1` gives `ι_ZΘ(φ') ∧ μ = 0` (`hj_key_alg`, using `ι_Zψ ∧ ψ = 0`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

section HJ
variable {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)

theorem hj_weak_unique (hc₀ : 0 < c₀) {k : ℕ} (f : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hf : TauCeti.IsSmoothForm 𝓘₇ 1 f) (h : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1))
    (hw : A.HasWeakExtDeriv f h)
    (hc : ∀ x, ContinuousOn (chartReading (A.chart x) h) (ball (0 : E7) c₀)) :
    TauCeti.mextDeriv f = h := by
  funext x
  apply A.eq_at_of_chartReading_zero hc₀
  have hr := gh_reading_c1 A f hf x
  have hcont : ContinuousOn (chartReading (A.chart x) (TauCeti.mextDeriv f)) (ball (0 : E7) c₀) := by
    rw [gh_reading_d A f hf x]
    exact pieces_continuousOn_extDeriv isOpen_ball hr.contDiffOn
  exact HasWeakExtDerivOn.eqOn isOpen_ball hcont (hc x) (gh_weak_C1 A f hf x) (hw x) (mem_ball_self hc₀)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem hj_curry_self (a : Alt 4) (Z : E7) :
    (ContinuousAlternatingMap.wedge (a.curryLeft Z) a : Alt 7) = 0 := by
  refine ContinuousAlternatingMap.ext fun (v : Fin 7 → E7) => ?_
  have h1 := congrArg (fun F : Alt 7 => F v) (SolvJetAux.wedge_curry_zero a a Z)
  have h2 := JetNoether.np_comm43 a (a.curryLeft Z) v
  simp only [ContinuousAlternatingMap.add_apply] at h1
  change _ = (0 : ℝ)
  change _ + _ = (0 : ℝ) at h1
  linarith

theorem hj_wedge_sub_left {k l : ℕ} (a a' : E7 [⋀^Fin k]→L[ℝ] ℝ) (b : E7 [⋀^Fin l]→L[ℝ] ℝ) :
    (a - a').wedge b = a.wedge b - a'.wedge b := by
  have h : a - a' = a + (-1 : ℝ) • a' := by ext w; simp [sub_eq_add_neg]
  rw [h, ContinuousAlternatingMap.wedge_add_left, ContinuousAlternatingMap.wedge_smul_left]
  ext w
  simp [sub_eq_add_neg]

end HJ

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem hj_key_alg (τ : ℝ) (Z : E7) (φc : Alt 3) (Θ' m dφ' : Alt 4) (dψ0 : Alt 5)
    (hlem : (ContinuousAlternatingMap.wedge (φc.curryLeft Z) dψ0 : Alt 7) +
      (ContinuousAlternatingMap.wedge (Θ'.curryLeft Z) dφ' : Alt 7) = 0) (hm : dψ0 = 0)
    (hd : dφ' = τ • Θ' + m) :
    (ContinuousAlternatingMap.wedge (Θ'.curryLeft Z) m : Alt 7) = 0 := by
  subst hm
  subst hd
  refine ContinuousAlternatingMap.ext fun (v : Fin 7 → E7) => ?_
  have h1 := congrArg (fun F : Alt 7 => F v) hlem
  have h2 := congrArg (fun F : Alt 7 => F v) (hj_curry_self Θ' Z)
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.wedge_add_right,
    ContinuousAlternatingMap.wedge_smul_right, ContinuousAlternatingMap.wedge_zero_right,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, ContinuousAlternatingMap.coe_zero,
    Pi.zero_apply] at h1 h2
  change _ = (0 : ℝ)
  rw [h2, mul_zero] at h1
  linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem hj_dd_eq (w e : Alt 3) (m : Alt 4)
    (key : ∀ Z, (ContinuousAlternatingMap.wedge ((Theta (w + e)).curryLeft Z) m : Alt 7) = 0) :
    (basisForm fun Z => topRatio w (ContinuousAlternatingMap.wedge ((Theta w).curryLeft Z) m)) =
      ddP w e m := by
  unfold ddP
  refine congrArg basisForm (funext fun Z => ?_)
  unfold pcnF pcnW
  rw [ContinuousAlternatingMap.curryLeft_sub, ContinuousLinearMap.sub_apply, hj_wedge_sub_left, key Z, sub_zero]

section HJ2
variable {G : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem hj_dirac_core (A : ScaleAtlas G c₀ C₀ α) (hc₀ : 0 < c₀)
    (η : TauCeti.RoughForm 𝓘₇ G.M ℝ 3) (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η)
    (V : (x : G.M) → TangentSpace 𝓘₇ x) (u : G.M → ℝ)
    (hV : TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ G.φ V)) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u)
    (hpos : ∀ x, IsPositive (atPoint (k := 3) G.φ x + atPoint (k := 3) η x))
    (hrel : ∀ x, (G.T₁ x + G.P η x - G.τ₀ • G.Q η x : Alt 4) = atPoint (k := 4) (muGen G.φ V u) x) :
    diracForm G.φ V u = fun y => ddP (atPoint (k := 3) G.φ y) (atPoint (k := 3) η y)
        (atPoint (k := 4) (muGen G.φ V u) y) := by
  have hφ1 : TauCeti.IsSmoothForm 𝓘₇ 1 G.φ := G.smooth.of_le (by simp)
  set φ' : TauCeti.RoughForm 𝓘₇ G.M ℝ 3 := G.φ + η with hφ'
  have hφ'1 : TauCeti.IsSmoothForm 𝓘₇ 1 φ' := hφ1.add hη
  set F : TauCeti.RoughForm 𝓘₇ G.M ℝ 3 := fun x => atPoint (k := 3)
    (TauCeti.RoughForm.interior V (fun y => (Theta (G.φ y) : Alt 4))) x + u x • atPoint (k := 3) G.φ x with hF
  have hF1 : TauCeti.IsSmoothForm 𝓘₇ 1 F := gh_F_smooth G.φ G.smooth G.positive V u hV hu
  have hμ : muGen G.φ V u = TauCeti.mextDeriv F := rfl
  have hd : ∀ x, (atPoint (k := 4) (TauCeti.mextDeriv φ') x : Alt 4) =
      G.τ₀ • (Theta (atPoint (k := 3) φ' x) : Alt 4) + atPoint (k := 4) (muGen G.φ V u) x := by
    intro x
    have h1 := G.T₁_add η hη x
    have h2 := hrel x
    have h1' : (atPoint (k := 4) (TauCeti.mextDeriv φ') x : Alt 4) -
        G.τ₀ • (Theta (atPoint (k := 3) φ' x) : Alt 4) = (G.T₁ x + G.P η x - G.τ₀ • G.Q η x : Alt 4) := h1
    rw [h2] at h1'
    rw [add_comm]
    exact sub_eq_iff_eq_add.1 h1'
  set G' : TauCeti.RoughForm 𝓘₇ G.M ℝ 3 := G.τ₀⁻¹ • (φ' + (-1 : ℝ) • F) with hG'
  have hG'1 : TauCeti.IsSmoothForm 𝓘₇ 1 G' := (hφ'1.add (hF1.smul (-1 : ℝ))).smul G.τ₀⁻¹
  have hdiff : ∀ (H3 : TauCeti.RoughForm 𝓘₇ G.M ℝ 3), TauCeti.IsSmoothForm 𝓘₇ 1 H3 → ∀ x,
      DifferentiableWithinAt ℝ (H3.inChartAt x) (Set.range 𝓘₇) (extChartAt 𝓘₇ x x) :=
    fun H3 hH3 x => (hH3.contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)
  set ψ' : TauCeti.RoughForm 𝓘₇ G.M ℝ 4 := fun y => (Theta (atPoint (k := 3) φ' y) : Alt 4) with hψ'
  have hdG' : ∀ x, (atPoint (k := 4) (TauCeti.mextDeriv G') x : Alt 4) =
      G.τ₀⁻¹ • ((atPoint (k := 4) (TauCeti.mextDeriv φ') x : Alt 4) -
        (atPoint (k := 4) (TauCeti.mextDeriv F) x : Alt 4)) := by
    intro x
    have e1 : TauCeti.mextDeriv G' = G.τ₀⁻¹ • TauCeti.mextDeriv (φ' + (-1 : ℝ) • F) :=
      TauCeti.mextDeriv_smul _ _
    have e2 := TauCeti.mextDeriv_add (x := x) (hdiff φ' hφ'1 x) (hdiff ((-1 : ℝ) • F) (hF1.smul _) x)
    have e3 : TauCeti.mextDeriv ((-1 : ℝ) • F) = (-1 : ℝ) • TauCeti.mextDeriv F :=
      TauCeti.mextDeriv_smul _ _
    rw [e1]
    show G.τ₀⁻¹ • (TauCeti.mextDeriv (φ' + (-1 : ℝ) • F) x) = _
    rw [e2, e3]
    show G.τ₀⁻¹ • ((TauCeti.mextDeriv φ' x) + (-1 : ℝ) • (TauCeti.mextDeriv F x)) = _
    rw [neg_one_smul, ← sub_eq_add_neg]
    rfl
  have hψeq : ψ' = TauCeti.mextDeriv G' := by
    funext x
    show (Theta (atPoint (k := 3) φ' x) : Alt 4) = (atPoint (k := 4) (TauCeti.mextDeriv G') x : Alt 4)
    rw [hdG', hd x]
    have : (atPoint (k := 4) (muGen G.φ V u) x : Alt 4) = (atPoint (k := 4) (TauCeti.mextDeriv F) x : Alt 4) := rfl
    rw [this, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ G.τ₀_ne, one_smul]
  have hψ1 : TauCeti.IsSmoothForm 𝓘₇ 1 ψ' := by
    have hUo : IsOpen {p : Alt 3 × Alt 3 | IsPositive (p.1 + p.2)} :=
      isOpen_setOf_isPositive.preimage (continuous_fst.add continuous_snd)
    exact pcn_isSmoothForm_comp (fun w v => (Theta (w + v) : Alt 4)) _ hUo
      (contDiffOn_Theta.comp (contDiff_fst.add contDiff_snd).contDiffOn (fun p hp => hp))
      (fun p hp B => by
        show IsPositive (pullAlt (B : E7 →L[ℝ] E7) p.1 + pullAlt (B : E7 →L[ℝ] E7) p.2)
        rw [← pullAlt_add]; exact isPositive_pullAlt hp B)
      (fun p hp B => by
        show Theta (pullAlt (B : E7 →L[ℝ] E7) p.1 + pullAlt (B : E7 →L[ℝ] E7) p.2) =
          pullAlt (B : E7 →L[ℝ] E7) (Theta (p.1 + p.2))
        rw [← pullAlt_add]; exact Theta_pullAlt hp B)
      G.φ η G.smooth hη hpos
  have hweak : A.HasWeakExtDeriv ψ' (0 : TauCeti.RoughForm 𝓘₇ G.M ℝ 5) := by
    rw [hψeq]
    exact gh_weak_zero_C1 A G' hG'1
  have hdψ : TauCeti.mextDeriv ψ' = (0 : TauCeti.RoughForm 𝓘₇ G.M ℝ 5) :=
    hj_weak_unique A hc₀ ψ' hψ1 0 hweak (fun x => by
      have h0 : chartReading (A.chart x) (0 : TauCeti.RoughForm 𝓘₇ G.M ℝ 5) = 0 :=
        funext fun p => chartReading_zero _ p
      rw [h0]; exact continuousOn_const)
  funext x
  have key : ∀ Z, (ContinuousAlternatingMap.wedge ((Theta (atPoint (k := 3) φ' x)).curryLeft Z)
      (atPoint (k := 4) (muGen G.φ V u) x) : Alt 7) = 0 := by
    intro Z
    exact hj_key_alg G.τ₀ Z (atPoint (k := 3) φ' x) (Theta (atPoint (k := 3) φ' x))
      (atPoint (k := 4) (muGen G.φ V u) x) (atPoint (k := 4) (TauCeti.mextDeriv φ') x)
      (atPoint (k := 5) (TauCeti.mextDeriv ψ') x) (lem_identity_C1 G φ' hφ'1 hpos x Z)
      (congrFun hdψ x) (hd x)
  exact hj_dd_eq (atPoint (k := 3) G.φ x) (atPoint (k := 3) η x)
    (atPoint (k := 4) (muGen G.φ V u) x) key

end HJ2

section HJ3
variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- positivity of `φ + η` at `x` from positivity of the scaled readings at the centre. -/
theorem hj_pos_of_reading (G : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas G c₀ C₀ α) (hc₀ : 0 < c₀)
    (η : TauCeti.RoughForm 𝓘₇ G.M ℝ 3) (x : G.M)
    (h : IsPositive (A.scaledReading G.φ x 0 + A.scaledReading η x 0)) :
    IsPositive (atPoint (k := 3) G.φ x + atPoint (k := 3) η x) := by
  have hp : (0 : E7) ∈ ball (0 : E7) c₀ := mem_ball_self hc₀
  have hρ := G.ρ_pos x
  have hs0 : (G.ρ x)⁻¹ ≠ 0 := (inv_pos.2 hρ).ne'
  obtain ⟨B, hB⟩ := be_exists_B (A.isInvertible x) hp
  have rφ : A.scaledReading G.φ x 0 = pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (atPoint (k := 3) G.φ (A.chart x 0)) := be_scaled (A.chart x) G.φ B hB _ hs0
  have rη : A.scaledReading η x 0 = pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (atPoint (k := 3) η (A.chart x 0)) := be_scaled (A.chart x) η B hB _ hs0
  have hc : A.chart x 0 = x := A.chart_zero x
  rw [rφ, rη, ← pullAlt_add, hc] at h
  exact hd_pos_of_pull (csnSc B hs0) h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem hj_dirac_eq (H : L2Hyps D α δ) : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ i,
    ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (P : S.X →L[ℝ] S.Y) (μ : S.V →L[ℝ] S.Y)
      (N : S.X → S.Y) (e : S.Y) (δ' : ℝ),
      (∀ η, S.toForm4 (P η) = (D i).P (S.toForm η)) →
      (∀ v, S.toForm4 (μ v) = muGen (D i).φ (S.toVF v) (S.toFn v)) →
      S.toForm4 e = (D i).T₁ →
      (∀ η, ‖η‖ ≤ δ' → S.toForm4 (N η) = -(D i).τ₀ • (D i).Q (S.toForm η)) →
      ∀ r, r ≤ δ' → r ≤ r₀ / ((D i).Lb / (D i).gs) ^ |δ| → ∀ η v, e + (P η - μ v) + N η = 0 →
        ‖η‖ ≤ r → diracForm (D i).φ (S.toVF v) (S.toFn v) =
          fun y => ddP (atPoint (k := 3) (D i).φ y) (atPoint (k := 3) (S.toForm η) y)
            (atPoint (k := 4) (muGen (D i).φ (S.toVF v) (S.toFn v)) y) := by
  obtain ⟨r₂, hr₂, K, hK0, hKe⟩ := hd_chartDD (c₀ := H.G.c₀) (C₀ := H.G.C₀) (α := α)
    H.G.c₀_lt_one.le H.hα1.le
  refine ⟨r₂ / 2, by positivity, fun i S P μ N e δ' hP hμ he hN r hrδ' hr η v heq hηr => ?_⟩
  set W : ℝ := ((D i).Lb / (D i).gs) ^ |δ| with hW
  have hLb : 0 < (D i).Lb := (D i).gs_pos.trans ((D i).gs_lt.trans (D i).LT_lt)
  have hWpos : 0 < W := Real.rpow_pos_of_pos (div_pos hLb (D i).gs_pos) _
  have hη0 : 0 ≤ ‖η‖ := norm_nonneg _
  have h2Wr : 2 * W * r ≤ r₂ := by
    have := (le_div_iff₀ hWpos).1 hr
    linarith
  have hζ : TauCeti.IsSmoothForm 𝓘₇ 1 (S.toForm η) := S.c1X η
  set NX := (H.G.atlas i).weightedNorm 1 δ 0 (S.toForm η) with hNX
  have hNXe : NX = ENNReal.ofReal ‖η‖ := by
    rw [S.normX η, ENNReal.ofReal_toReal (S.finX η)]
  -- positivity of `φ + η`
  have hpos : ∀ x, IsPositive (atPoint (k := 3) (D i).φ x + atPoint (k := 3) (S.toForm η) x) := by
    intro x
    have hρ := (D i).ρ_pos x
    have hw : 0 < (D i).w δ x := Real.rpow_pos_of_pos (div_pos hρ hLb) _
    have hwW : (D i).w δ x ≤ W := hd_w_le (D i) H.hδ0.le x
    have hadm := scaledReading_phi_admissible (D i) (H.G.atlas i) x
    set e' : E7 → Alt 3 := (H.G.atlas i).scaledReading (S.toForm η) x with he'
    have hc1 : ContDiffOn ℝ 1 e' (ball 0 H.G.c₀) :=
      ((H.G.atlas i).contDiff_scaledReading (S.toForm η) hζ x).contDiffOn
    have hw0 : ScaleAtlas.weight (D i) δ 0 x = ENNReal.ofReal ((D i).w δ x)⁻¹ := by
      unfold ScaleAtlas.weight
      rw [Real.rpow_zero, mul_one]
    have hH1 : holderENormOn 1 α (ball (0 : E7) H.G.c₀) e' ≤ ENNReal.ofReal ((D i).w δ x * ‖η‖) := by
      have h1 : ScaleAtlas.weight (D i) δ 0 x * holderENormOn 1 α (ball (0 : E7) H.G.c₀) e' ≤ NX := by
        rw [hNX, ScaleAtlas.weightedNorm_eq]
        exact le_iSup (fun x => ScaleAtlas.weight (D i) δ 0 x *
          holderENormOn 1 α (ball (0 : E7) H.G.c₀) ((H.G.atlas i).scaledReading (S.toForm η) x)) x
      rw [hw0, hNXe] at h1
      have h2 : ENNReal.ofReal ((D i).w δ x) * (ENNReal.ofReal ((D i).w δ x)⁻¹ *
          holderENormOn 1 α (ball (0 : E7) H.G.c₀) e') = holderENormOn 1 α (ball (0 : E7) H.G.c₀) e' := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hw.le, mul_inv_cancel₀ hw.ne', ENNReal.ofReal_one, one_mul]
      calc _ = ENNReal.ofReal ((D i).w δ x) * (ENNReal.ofReal ((D i).w δ x)⁻¹ *
          holderENormOn 1 α (ball (0 : E7) H.G.c₀) e') := h2.symm
        _ ≤ ENNReal.ofReal ((D i).w δ x) * ENNReal.ofReal ‖η‖ := by gcongr
        _ = _ := (ENNReal.ofReal_mul hw.le).symm
    have hH0 : holderENormOn 0 α (ball (0 : E7) H.G.c₀) e' ≤ ENNReal.ofReal (2 * W * r) := by
      have h := gh_h0_le_h1 (c := (0 : E7)) (r := H.G.c₀) H.hα1.le H.G.c₀_lt_one.le
        (hc1.differentiableOn (by simp))
      refine h.trans ?_
      calc 2 * holderENormOn 1 α (ball (0 : E7) H.G.c₀) e' ≤ 2 * ENNReal.ofReal ((D i).w δ x * ‖η‖) := by gcongr
        _ = ENNReal.ofReal (2 * ((D i).w δ x * ‖η‖)) := by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; simp
        _ ≤ ENNReal.ofReal (2 * W * r) := by
            apply ENNReal.ofReal_le_ofReal
            calc 2 * ((D i).w δ x * ‖η‖) ≤ 2 * (W * r) := by gcongr
              _ = _ := by ring
    have hH0r : holderENormOn 0 α (ball (0 : E7) H.G.c₀) e' ≤ ENNReal.ofReal r₂ :=
      hH0.trans (ENNReal.ofReal_le_ofReal h2Wr)
    obtain ⟨hpos, -⟩ := hKe ((H.G.atlas i).scaledReading (D i).φ x) e' (fun _ => 0) hadm hH0r
    exact hj_pos_of_reading (D i) (H.G.atlas i) H.G.c₀_pos (S.toForm η) x
      (hpos 0 (mem_ball_self H.G.c₀_pos))
  -- the relation `T₁ + Pη - τ₀ Qη = μ`
  have hηδ : ‖η‖ ≤ δ' := hηr.trans hrδ'
  have h1 := congrArg S.toForm4 heq
  rw [map_add, map_add, map_sub, map_zero, he, hP η, hμ v, hN η hηδ] at h1
  have hrel : ∀ x, ((D i).T₁ x + (D i).P (S.toForm η) x - (D i).τ₀ • (D i).Q (S.toForm η) x : Alt 4) =
      atPoint (k := 4) (muGen (D i).φ (S.toVF v) (S.toFn v)) x := by
    intro x
    have h2 : atPoint (k := 4) (D i).T₁ x + (atPoint (k := 4) ((D i).P (S.toForm η)) x -
        atPoint (k := 4) (muGen (D i).φ (S.toVF v) (S.toFn v)) x) +
        (-(D i).τ₀ • atPoint (k := 4) ((D i).Q (S.toForm η)) x) = 0 := congrFun h1 x
    have h3 : (atPoint (k := 4) (D i).T₁ x + atPoint (k := 4) ((D i).P (S.toForm η)) x -
        (D i).τ₀ • atPoint (k := 4) ((D i).Q (S.toForm η)) x) -
        atPoint (k := 4) (muGen (D i).φ (S.toVF v) (S.toFn v)) x = 0 := by
      rw [← h2]
      module
    exact sub_eq_zero.1 h3
  exact hj_dirac_core (H.G.atlas i) H.G.c₀_pos (S.toForm η) hζ (S.toVF v) (S.toFn v) (S.c1V v).1
    (S.c1V v).2 hpos hrel

end HJ3

end Existence
end EinsteinSmallDiameter
