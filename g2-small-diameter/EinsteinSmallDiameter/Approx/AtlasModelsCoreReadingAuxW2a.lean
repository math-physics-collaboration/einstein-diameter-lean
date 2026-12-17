import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux1
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux2

/-!
# AtlasModelsCoreReadingAuxW2a: the exact group-law identity for `φ_prod` in the model chart

Copy of the helper `reading_lam_shift` of `AtlasModelsCoreReadingAux5` (that file imports this one), the reading of
`φ_prod` in `rawChart a' (chartT P n s) g` with the base point `a'` shifted along `n²`, the transport of the `W`-term along
`ycast`, and the algebraic identity
`s⁻³ Φ^*φ_prod − coreReading = −κ²(c p² + e) dt³ ∧ Ŵ₀`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreReadingW2

open Construction Existence Nil Models Construction.AHEndModel Phi1RR2 CoreReadingA2 AtlasCpt15 AtlasCpt22

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- `s⁻¹ λʲ` in a chart with shifted base point. -/
noncomputable def lamSh (c e : ℝ) (j : Fin 3) (p : E7) : Alt 1 :=
  match j with
  | 0 => tfm 1 + (-(c * E7.coord 2 p + e)) • tfm 3
  | 1 => tfm 2
  | 2 => tfm 3

theorem lamSh_apply (c e : ℝ) (p : E7) (v : Fin 1 → E7) :
    lamSh c e 0 p v = E7.coord 1 (v 0) + (-(c * E7.coord 2 p + e)) * E7.coord 3 (v 0) ∧
    lamSh c e 1 p v = E7.coord 2 (v 0) ∧ lamSh c e 2 p v = E7.coord 3 (v 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [lamSh, tfm, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rfl
  · rfl
  · rfl

theorem reading_lam_shift (P : Params) (n a' : E3) (e1 : ℝ) (ha : a' 1 = n 1 + e1) (s : ℝ) (p : E7) (j : Fin 3) :
    (lamN P j (a' + chartT P n s p)).compContinuousLinearMap (chartT P n s) =
      s • lamSh (s * P.LT / (P.L2 * P.L3)) (P.LT * e1 / P.L3) j p := by
  have hT := P.LT_pos.ne'
  have h2 := P.L2_pos.ne'
  have h3 := P.L3_pos.ne'
  ext v
  show (lamN P j (a' + chartT P n s p)) (fun i => chartT P n s (v i)) = s * (lamSh _ _ j p) v
  obtain ⟨c0, c1, c2⟩ := chartT_coords P n s (v 0)
  obtain ⟨d0, d1, d2⟩ := chartT_coords P n s p
  obtain ⟨l0, l1, l2⟩ := lamN_apply P (a' + chartT P n s p) (fun i => chartT P n s (v i))
  obtain ⟨m0, m1, m2⟩ := lamSh_apply (s * P.LT / (P.L2 * P.L3)) (P.LT * e1 / P.L3) p v
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [l0, m0]
    simp only [PiLp.add_apply, c0, c2, d1, ha]
    field_simp
    ring
  · simp only [Fin.mk_one, Fin.isValue]
    rw [l1, m1]
    simp only [c1]
    field_simp
  · simp only [Fin.reduceFinMk, Fin.isValue]
    rw [l2, m2]
    simp only [c2]
    field_simp

/-! ### Constant forms -/

theorem tfm_eq_e1s (m : Fin 7) : tfm m = BulkTorsion.e1s m := by
  ext v
  show E7.coord m (v 0) = (elemForm ![m] : Alt 1) v
  rw [elemForm_one']

/-- `dt¹ ∧ (dt² ∧ dt³) = e¹²³`. -/
theorem A0_eq_elem : A0 = (elemForm ![1, 2, 3] : Alt 3) := by
  unfold A0 W23
  rw [BulkTorsion.elemForm3_eq_wedge, BulkTorsion.bt_wedge_assoc, tfm_eq_e1s, tfm_eq_e1s, tfm_eq_e1s]

theorem A1_eq_zero : Phi1RR2.A1 = 0 := by
  unfold Phi1RR2.A1 W23
  rw [BulkTorsion.bt_wedge_assoc]
  ext v
  rw [wedge111_apply]
  show _ = (0 : ℝ)
  simp only [tfm]
  show _ = (0 : ℝ)
  ring

theorem tfm_eq_elem (i : Fin 3) : tfm (![1, 2, 3] i) = (elemForm (k := 1) ![![1, 2, 3] i] : Alt 1) := by
  rw [tfm_eq_e1s]; rfl

/-! ### Transport along `ycast` -/

/-- The `W`-term of the reading, for a chart `f` into `Y` of the package `B`. -/
noncomputable def zTerm (AH : AtiyahHitchinData) (f : E4 → AH.Y) (j : Fin 3) (p : E7) : Alt 2 :=
  ((AH.W j).val (f (wProj p))).compContinuousLinearMap ((mfderiv 𝓘₄ 𝓘₄ f (wProj p)).comp wProj)

theorem zTerm_cast {A B : AtiyahHitchinData} (h : A = B) (f : E4 → B.Y) (j : Fin 3) (p : E7) :
    zTerm A (fun w ↦ ycast h.symm (f w)) j p = zTerm B f j p := by
  subst h
  rfl

/-! ### The reading of `φ_prod` in a chart with shifted base point -/

theorem reading_phiProdX_shift (P : Params) (AH : AtiyahHitchinData) (n a' : E3) (e1 : ℝ) (ha : a' 1 = n 1 + e1)
    (g : E4 → AH.Y) {s : ℝ} (hs : 0 < s) {p : E7} (hg : ContMDiffAt 𝓘₄ 𝓘₄ ∞ g (wProj p)) :
    s⁻¹ ^ 3 • chartReading (rawChart AH a' (chartT P n s) g) (phiProdX P AH) p =
      (A0 + (-(s * P.LT / (P.L2 * P.L3) * E7.coord 2 p + P.LT * e1 / P.L3)) • Phi1RR2.A1) +
        (P.gs / s) ^ 2 • (((ContinuousAlternatingMap.wedge (tfm 1) (zTerm AH g 0 p) +
          (-(s * P.LT / (P.L2 * P.L3) * E7.coord 2 p + P.LT * e1 / P.L3)) •
            ContinuousAlternatingMap.wedge (tfm 3) (zTerm AH g 0 p)) +
          ContinuousAlternatingMap.wedge (tfm 2) (zTerm AH g 1 p)) +
          ContinuousAlternatingMap.wedge (tfm 3) (zTerm AH g 2 p)) := by
  have hL' : ∀ j : Fin 3, chartReading (rawChart AH a' (chartT P n s) g) (LamX P AH j) p =
      s • lamSh (s * P.LT / (P.L2 * P.L3)) (P.LT * e1 / P.L3) j p := fun j ↦ by
    rw [pr2_reading_LamX P AH a' (chartT P n s) g p hg j, reading_lam_shift P n a' e1 ha s p j]
  have hW : ∀ j : Fin 3, chartReading (rawChart AH a' (chartT P n s) g) (WcX P AH j) p =
      P.gs ^ 2 • zTerm AH g j p := fun j ↦ by
    unfold WcX
    rw [Phi1RR2.chartReading_smul, pr2_reading_YFX AH a' (chartT P n s) g p hg]
    rfl
  set c := s * P.LT / (P.L2 * P.L3) with hc
  set e := P.LT * e1 / P.L3 with he
  have hs0 : s ≠ 0 := hs.ne'
  have hsum : chartReading (rawChart AH a' (chartT P n s) g) (phiProdX P AH) p =
      s ^ 3 • ContinuousAlternatingMap.wedge (lamSh c e 0 p)
        (ContinuousAlternatingMap.wedge (lamSh c e 1 p) (lamSh c e 2 p)) +
      (s * P.gs ^ 2) • (((ContinuousAlternatingMap.wedge (lamSh c e 0 p) (zTerm AH g 0 p) +
        ContinuousAlternatingMap.wedge (lamSh c e 1 p) (zTerm AH g 1 p)) +
        ContinuousAlternatingMap.wedge (lamSh c e 2 p) (zTerm AH g 2 p))) := by
    unfold phiProdX
    simp only [Phi1RR2.chartReading_add, Phi1RR2.chartReading_wedge, hL', hW]
    simp only [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right]
    module
  have e1' : s⁻¹ ^ 3 * s ^ 3 = 1 := by field_simp
  have e2 : s⁻¹ ^ 3 * (s * P.gs ^ 2) = (P.gs / s) ^ 2 := by field_simp
  rw [hsum, smul_add, smul_smul, smul_smul, e1', e2, one_smul]
  simp only [A0, Phi1RR2.A1, W23, lamSh, ContinuousAlternatingMap.wedge_add_left, ContinuousAlternatingMap.wedge_smul_left]

end CoreReadingW2
end Approx
end EinsteinSmallDiameter
