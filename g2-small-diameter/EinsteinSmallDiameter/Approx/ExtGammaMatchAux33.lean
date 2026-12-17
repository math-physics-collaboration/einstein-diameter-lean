import EinsteinSmallDiameter.Approx.ExtGammaMatchAux32

/-!
# `ExtGammaMatchAux33`: chart readings of `endE`, `θ_A`, `J₀` and `φ_A` (hat arrays)
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

theorem oc_comb (p q : Fin 7 → ℝ) (c d : ℝ) : oc (fun k ↦ c * p k + d * q k) = c • oc p + d • oc q := by
  unfold oc
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  module

theorem oc_comb3 (p q r : Fin 7 → ℝ) (c d e : ℝ) :
    oc (fun k ↦ c * p k + d * q k + e * r k) = c • oc p + d • oc q + e • oc r := by
  unfold oc
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  module

/-- `dX^a` in hat units: `(1/8)(T_{5}, −T_{6}, T_{4})`. -/
noncomputable def DXC (a : Fin 3) : Fin 7 → ℝ := cz (fun c ↦ (1 / 8 : ℝ) * dxs a c)

theorem read_endDX (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) (a : Fin 3) :
    (endDX P a (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap
      ((chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v)) = s • oc (DXC a) := by
  have hw : ‖wProj v‖ < 1 := (prc_wProj_norm_le v).trans_lt (by simpa using hv)
  unfold endDX
  rw [sndForm_read, al7_comp_G]
  have : (fun c ↦ (P.gs • ((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).comp
      (_root_.fderiv ℝ Xt (ghF P north x₀ ψ₀ s (wProj v)))))
        (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj v) (e4 c))) = fun c ↦ s * ((1 / 8 : ℝ) * dxs a c) :=
    funext fun c ↦ endDX_coef P AH north x₀ ψ₀ s hi h hw a c
  rw [this, cz_smul, oc_smul]
  rfl

theorem endE_def0 (P : Params) (n : E3) (z : C2) :
    endE P 0 n z = lamEnd P 0 n - (2 * Scales.mt P * endX P z 0) • endDX P 1 z := rfl
theorem endE_def5 (P : Params) (n : E3) (z : C2) :
    endE P 5 n z = endDX P 2 z + (2 * Scales.mt P * endX P z 1) • lamEnd P 1 n +
      (2 * Scales.mt P * endX P z 0) • lamEnd P 2 n := rfl

/-- the arrays of the hat coframe `ê^a = s⁻¹ e^a ∘ Dc`. -/
noncomputable def cE (P : Params) (x₀ : E3) (s : ℝ) (a : Fin 6) (v : E7) : Fin 7 → ℝ :=
  match a with
  | 0 => fun k ↦ LamC (s * P.LT / (P.L2 * P.L3)) 0 v k - 2 * Scales.mt P * Xa P x₀ s (wProj v) 0 * DXC 1 k
  | 1 => LamC (s * P.LT / (P.L2 * P.L3)) 1 v
  | 2 => LamC (s * P.LT / (P.L2 * P.L3)) 2 v
  | 3 => DXC 0
  | 4 => DXC 1
  | 5 => fun k ↦ DXC 2 k + 2 * Scales.mt P * Xa P x₀ s (wProj v) 1 * LamC (s * P.LT / (P.L2 * P.L3)) 1 v k +
      2 * Scales.mt P * Xa P x₀ s (wProj v) 0 * LamC (s * P.LT / (P.L2 * P.L3)) 2 v k

theorem read_endE (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) (a : Fin 6) :
    (endE P a (n₀ + chartT P n₀ s v) (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap
      ((chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v)) = s • oc (cE P x₀ s a v) := by
  have hw : ‖wProj v‖ < 1 := (prc_wProj_norm_le v).trans_lt (by simpa using hv)
  have rl := read_lamEnd P AH n₀ north x₀ ψ₀ s hi h hv
  have rd := read_endDX P AH n₀ north x₀ ψ₀ s hi h hv
  have hX := endX_ghF P AH north x₀ ψ₀ s hi h hw
  set n := n₀ + chartT P n₀ s v with hn
  set z := ghF P north x₀ ψ₀ s (wProj v) with hz
  fin_cases a
  · show (endE P 0 n z).compContinuousLinearMap _ = _
    rw [endE_def0, cclW_sub, cclW_smul, rl, rd, hX]
    show _ = s • oc (fun k ↦ LamC (s * P.LT / (P.L2 * P.L3)) 0 v k -
      2 * Scales.mt P * Xa P x₀ s (wProj v) 0 * DXC 1 k)
    have := oc_comb (LamC (s * P.LT / (P.L2 * P.L3)) 0 v) (DXC 1) 1 (-(2 * Scales.mt P * Xa P x₀ s (wProj v) 0))
    simp only [one_mul, neg_mul, ← sub_eq_add_neg] at this
    rw [this]; module
  · show (lamEnd P 1 n).compContinuousLinearMap _ = _
    rw [rl]; rfl
  · show (lamEnd P 2 n).compContinuousLinearMap _ = _
    rw [rl]; rfl
  · show (endDX P 0 z).compContinuousLinearMap _ = _
    rw [rd]; rfl
  · show (endDX P 1 z).compContinuousLinearMap _ = _
    rw [rd]; rfl
  · show (endE P 5 n z).compContinuousLinearMap _ = _
    rw [endE_def5, cclW_add, cclW_add, cclW_smul, cclW_smul, rl, rl, rd, hX, hX]
    show _ = s • oc (fun k ↦ DXC 2 k + 2 * Scales.mt P * Xa P x₀ s (wProj v) 1 * LamC (s * P.LT / (P.L2 * P.L3)) 1 v k +
      2 * Scales.mt P * Xa P x₀ s (wProj v) 0 * LamC (s * P.LT / (P.L2 * P.L3)) 2 v k)
    have := oc_comb3 (DXC 2) (LamC (s * P.LT / (P.L2 * P.L3)) 1 v) (LamC (s * P.LT / (P.L2 * P.L3)) 2 v) 1
      (2 * Scales.mt P * Xa P x₀ s (wProj v) 1) (2 * Scales.mt P * Xa P x₀ s (wProj v) 0)
    simp only [one_mul] at this
    rw [this]; module

theorem oc_comb4 (p q r t : Fin 7 → ℝ) (c d e f : ℝ) :
    oc (fun k ↦ c * p k + d * q k + e * r k + f * t k) = c • oc p + d • oc q + e • oc r + f • oc t := by
  unfold oc
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  module

theorem cclW_neg {k : ℕ} {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (G : E7 →L[ℝ] F')
    (a : F' [⋀^Fin k]→L[ℝ] ℝ) : (-a).compContinuousLinearMap G = -a.compContinuousLinearMap G := by
  ext v; simp

/-- the hat array of `θ_A`. -/
noncomputable def cThA (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7) : Fin 7 → ℝ := fun k ↦
  (1 / 8 : ℝ) * ThC P north x₀ s v k +
    (Scales.mt P * (-5 * Xa P x₀ s (wProj v) 2)) * LamC (s * P.LT / (P.L2 * P.L3)) 0 v k +
    (Scales.mt P * (3 * Xa P x₀ s (wProj v) 0)) * LamC (s * P.LT / (P.L2 * P.L3)) 1 v k +
    (Scales.mt P * (-3 * Xa P x₀ s (wProj v) 1)) * LamC (s * P.LT / (P.L2 * P.L3)) 2 v k

theorem read_thetaA (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    (endThetaA P (n₀ + chartT P n₀ s v) (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap
      ((chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v)) = s • oc (cThA P north x₀ s v) := by
  have hw : ‖wProj v‖ < 1 := (prc_wProj_norm_le v).trans_lt (by simpa using hv)
  have rl := read_lamEnd P AH n₀ north x₀ ψ₀ s hi h hv
  have hX := endX_ghF P AH north x₀ ψ₀ s hi h hw
  unfold endThetaA endThetaLin endTheta
  rw [cclW_add, cclW_smul, cclW_smul, cclW_sub, cclW_add, cclW_smul, cclW_smul, cclW_smul, rl, rl, rl, hX, hX, hX,
    ExtGammaMatch.thetaCLM_eq, sndForm_read, al7_thL P AH north x₀ ψ₀ s hi h hv]
  have := oc_comb4 (ThC P north x₀ s v) (LamC (s * P.LT / (P.L2 * P.L3)) 0 v) (LamC (s * P.LT / (P.L2 * P.L3)) 1 v)
    (LamC (s * P.LT / (P.L2 * P.L3)) 2 v) (1 / 8) (Scales.mt P * (-5 * Xa P x₀ s (wProj v) 2))
    (Scales.mt P * (3 * Xa P x₀ s (wProj v) 0)) (Scales.mt P * (-3 * Xa P x₀ s (wProj v) 1))
  have e : P.gs * ghκ P s = (1 / 8) * s := ghκ_rho P s
  show _ = s • oc (fun k ↦ (1 / 8 : ℝ) * ThC P north x₀ s v k +
    (Scales.mt P * (-5 * Xa P x₀ s (wProj v) 2)) * LamC (s * P.LT / (P.L2 * P.L3)) 0 v k +
    (Scales.mt P * (3 * Xa P x₀ s (wProj v) 0)) * LamC (s * P.LT / (P.L2 * P.L3)) 1 v k +
    (Scales.mt P * (-3 * Xa P x₀ s (wProj v) 1)) * LamC (s * P.LT / (P.L2 * P.L3)) 2 v k)
  rw [this, smul_smul, ← mul_assoc, e]
  module

noncomputable def J0hat (P : Params) (x₀ : E3) (s : ℝ) (v : E7) : Alt 2 :=
  -ContinuousAlternatingMap.wedge (k := 1) (l := 1) (oc (cE P x₀ s 0 v)) (oc (cE P x₀ s 5 v)) -
    ContinuousAlternatingMap.wedge (k := 1) (l := 1) (oc (cE P x₀ s 1 v)) (oc (cE P x₀ s 3 v)) +
    ContinuousAlternatingMap.wedge (k := 1) (l := 1) (oc (cE P x₀ s 2 v)) (oc (cE P x₀ s 4 v))

/-- the reading of a wedge of two `endE`-type forms. -/
theorem read_w2 {a b : EndForm 1} {A B : Alt 1} (T : E7 →L[ℝ] E3) (G : E7 →L[ℝ] C2) (s : ℝ)
    (ha : a.compContinuousLinearMap (T.prod G) = s • A) (hb : b.compContinuousLinearMap (T.prod G) = s • B) :
    (w2 a b).compContinuousLinearMap (T.prod G) = s ^ 2 • ContinuousAlternatingMap.wedge (k := 1) (l := 1) A B := by
  unfold w2
  rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, ha, hb, ContinuousAlternatingMap.wedge_smul_left,
    ContinuousAlternatingMap.wedge_smul_right, smul_smul]
  congr 1; ring

theorem read_w3 {a b c : EndForm 1} {A B C : Alt 1} (T : E7 →L[ℝ] E3) (G : E7 →L[ℝ] C2) (s : ℝ)
    (ha : a.compContinuousLinearMap (T.prod G) = s • A) (hb : b.compContinuousLinearMap (T.prod G) = s • B)
    (hc : c.compContinuousLinearMap (T.prod G) = s • C) :
    (w3 a b c).compContinuousLinearMap (T.prod G) = s ^ 3 •
      ContinuousAlternatingMap.wedge (k := 1) (l := 2) A (ContinuousAlternatingMap.wedge (k := 1) (l := 1) B C) := by
  unfold w3
  rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, ha, ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
    hb, hc]
  simp only [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right, smul_smul]
  congr 1; ring

theorem read_J0 (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    (endJ0 P (n₀ + chartT P n₀ s v) (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap
      ((chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v)) = s ^ 2 • J0hat P x₀ s v := by
  have r := read_endE P AH n₀ north x₀ ψ₀ s hi h hv
  unfold endJ0 J0hat
  rw [cclW_add, cclW_sub, cclW_neg, read_w2 _ _ s (r 0) (r 5), read_w2 _ _ s (r 1) (r 3), read_w2 _ _ s (r 2) (r 4)]
  module

/-- the hat form `s⁻³ φ_A ∘ Dc`. -/
noncomputable def PhiAhat (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7) : Alt 3 :=
  ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (cThA P north x₀ s v)) (J0hat P x₀ s v) +
    ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (cE P x₀ s 0 v))
      (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (oc (cE P x₀ s 1 v)) (oc (cE P x₀ s 2 v))) +
    Vx P x₀ s (wProj v) • (ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (cE P x₀ s 0 v))
        (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (oc (cE P x₀ s 3 v)) (oc (cE P x₀ s 4 v))) +
      ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (cE P x₀ s 2 v))
        (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (oc (cE P x₀ s 3 v)) (oc (cE P x₀ s 5 v))) +
      ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (cE P x₀ s 1 v))
        (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (oc (cE P x₀ s 4 v)) (oc (cE P x₀ s 5 v))))

theorem read_phiA (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    (endPhiA P (n₀ + chartT P n₀ s v) (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap
      ((chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v)) = s ^ 3 • PhiAhat P north x₀ s v := by
  have hw : ‖wProj v‖ < 1 := (prc_wProj_norm_le v).trans_lt (by simpa using hv)
  have r := read_endE P AH n₀ north x₀ ψ₀ s hi h hv
  have rj := read_J0 P AH n₀ north x₀ ψ₀ s hi h hv
  have rt := read_thetaA P AH n₀ north x₀ ψ₀ s hi h hv
  have hV : endV (ghF P north x₀ ψ₀ s (wProj v)) = Vx P x₀ s (wProj v) := Vfun_ghF P AH north x₀ ψ₀ s hi h hw
  unfold endPhiA PhiAhat endE3
  rw [cclW_add, cclW_add, cclW_smul, cclW_add, cclW_add, hV]
  rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, rt, rj, ContinuousAlternatingMap.wedge_smul_left,
    ContinuousAlternatingMap.wedge_smul_right, smul_smul]
  rw [read_w3 _ _ s (r 0) (r 1) (r 2), read_w3 _ _ s (r 0) (r 3) (r 4), read_w3 _ _ s (r 2) (r 3) (r 5),
    read_w3 _ _ s (r 1) (r 4) (r 5)]
  have e : s * s ^ 2 = s ^ 3 := by ring
  rw [e]
  module

end EGM9
end Approx
end EinsteinSmallDiameter
