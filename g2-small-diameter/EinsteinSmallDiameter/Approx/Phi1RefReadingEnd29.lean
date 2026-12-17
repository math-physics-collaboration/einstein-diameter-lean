import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd28

/-!
# Phi1RefReadingEnd29: the statement `matching_refReading` (proof; the lemma in `PointRefLeaves.lean` refers to it)
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem phiProdTNX_apply (P : Params) (AH : AtiyahHitchinData) (WT : Fin 3 → TauCeti.RoughForm 𝓘₄ AH.Y ℝ 2)
    (q : E3 × AH.Y) :
    atPoint (Phi1RR2.phiProdTNX P AH WT) q =
      w12 (atPoint (LamX P AH 0) q) (w11 (atPoint (LamX P AH 1) q) (atPoint (LamX P AH 2) q)) +
        ((w12 (atPoint (LamX P AH 0) q) (atPoint (Phi1RR2.WcTX P AH WT 0) q) +
          w12 (atPoint (LamX P AH 1) q) (atPoint (Phi1RR2.WcTX P AH WT 1) q)) +
          w12 (atPoint (LamX P AH 2) q) (atPoint (Phi1RR2.WcTX P AH WT 2) q)) := by
  unfold Phi1RR2.phiProdTNX
  simp only [Phi1RR2.atPoint_add', Phi1RR2.rough_wedge_apply]
  rfl

theorem phiProdTN_eq_X (P : Params) (AH : AtiyahHitchinData) (WT : Fin 3 → TauCeti.RoughForm 𝓘₄ AH.Y ℝ 2)
    (q : CoreCover P AH) : phiProdTN P AH WT q = Phi1RR2.phiProdTNX P AH WT q.1 := by
  have h := phiProdTNX_apply P AH WT q.1
  change _ = atPoint (Phi1RR2.phiProdTNX P AH WT) q.1
  rw [h]
  unfold phiProdTN
  simp only [Fin.sum_univ_three]
  have hl : ∀ i, lam P AH i q = atPoint (LamX P AH i) q.1 := fun i ↦ LamC_eq P AH i q
  have hy : ∀ i, (P.gs ^ 2 • yForm AH P (WT i) q : Alt 2) = atPoint (Phi1RR2.WcTX P AH WT i) q.1 := fun i ↦ by
    have e : yForm AH P (WT i) q = YFX AH (WT i) q.1 := YFC_eq P AH (WT i) q
    unfold Phi1RR2.WcTX
    show P.gs ^ 2 • yForm AH P (WT i) q = P.gs ^ 2 • (YFX AH (WT i) q.1)
    rw [e]; rfl
  rw [hl 0, hl 1, hl 2, hy 0, hy 1, hy 2]

theorem matching_r_lower {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (N : ℕ) (r : ℝ)
    (h : Scales.rc (Is N).P / 2 ≤ (Is N).P.gs * r) : (N : ℝ) / 8 ≤ r := by
  obtain ⟨N₁, hN₁⟩ := hI.L2_sq
  have hL2 := hN₁ N
  have h23 := hI.L2_eq_L3 N
  have hgs := hI.gs_eq N
  set P := (Is N).P with hP
  have hLT := P.LT_pos
  have hL2p := P.L2_pos
  have hpi := Real.pi_pos
  have hpi3 : 3 ≤ Real.pi := Real.pi_gt_three.le
  have hNN : (0 : ℝ) < ((N + N₁ : ℕ) : ℝ) := by
    by_contra hcon
    have : ((N + N₁ : ℕ) : ℝ) = 0 := le_antisymm (not_lt.1 hcon) (Nat.cast_nonneg _)
    rw [this] at hL2
    nlinarith
  have hmt : Scales.mt P = P.LT / (2 * P.L2 * P.L3) := rfl
  have hg2 : P.gs * (2 * Real.pi * ((N + N₁ : ℕ) : ℝ)) = 3 * P.LT := by
    rw [hgs, hmt, ← h23]
    have : P.L2 * P.L2 = 5 / 3 * ((N + N₁ : ℕ) : ℝ) * P.LT ^ 2 := by rw [← sq]; exact hL2
    field_simp
    nlinarith [this]
  have hrc : Scales.rc P = P.LT / 8 := rfl
  rw [hrc] at h
  have h1 : P.LT / 16 * (2 * Real.pi * ((N + N₁ : ℕ) : ℝ)) ≤ P.gs * r * (2 * Real.pi * ((N + N₁ : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : P.gs * r * (2 * Real.pi * ((N + N₁ : ℕ) : ℝ)) = 3 * P.LT * r := by
    rw [mul_assoc, mul_comm r, ← mul_assoc, hg2]
  rw [h2] at h1
  have h3 : Real.pi * ((N + N₁ : ℕ) : ℝ) ≤ 24 * r := by
    have : P.LT * (Real.pi * ((N + N₁ : ℕ) : ℝ)) ≤ P.LT * (24 * r) := by nlinarith
    exact le_of_mul_le_mul_left this hLT
  have hN : (N : ℝ) ≤ ((N + N₁ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N N₁
  nlinarith [mul_le_mul_of_nonneg_right hpi3 (Nat.cast_nonneg (α := ℝ) N)]

theorem matching_refReading_proof {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (N₀ A₀ : ℝ), ∀ N : ℕ, N₀ ≤ N →
      ∀ WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) (Is N).AH.Y ℝ 2, IsTNTriple (Is N).AH WT →
      ∃ (φh : TauCeti.RoughForm 𝓘₇ (E3 × (Is N).AH.Y) ℝ 3) (omh : TauCeti.RoughForm 𝓘₇ (E3 × (Is N).AH.Y) ℝ 3),
        (∀ q : CoreCover (Is N).P (Is N).AH, φh q.1 = phiProd (Is N).P (Is N).AH q) ∧
        (∀ q : CoreCover (Is N).P (Is N).AH, omh q.1 =
          (atPoint (phiProd (Is N).P (Is N).AH) q - atPoint (phiProdTN (Is N).P (Is N).AH WT) q : Alt 3)) ∧
        ∀ (q : CoreCover (Is N).P (Is N).AH) (s : ℝ), 0 < s →
          Scales.rc (Is N).P / 2 ≤ (Is N).P.gs * (Is N).AH.r q.1.2 →
          (Is N).P.gs * (Is N).AH.r q.1.2 ≤ 2 * Scales.rc (Is N).P →
          s ≤ max (Is N).P.gs ((Is N).P.gs * (Is N).AH.r q.1.2) →
          RefReading φh omh (refChart' (Is N).P (Is N).AH q.1 s) s A₀
            (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * Scales.ε (Is N).P) 3 := by
  obtain ⟨A₀, R₀, hA, hR1, hR3, hmain⟩ := Phi1RR2.matching_end_main (Is 0).AH
  have hgen : ∀ (AH : AtiyahHitchinData), AH = (Is 0).AH → ∀ (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3)
      (ψ₀ s : ℝ) (WT : Fin 3 → TauCeti.RoughForm 𝓘₄ AH.Y ℝ 2), IsTNTriple AH WT →
      P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → GHPt P AH north x₀ s (2 * Scales.rc P) → R₀ ≤ ‖x₀‖ →
      Scales.rc P / 2 ≤ P.gs * ‖x₀‖ →
      RefReading (phiProdX P AH) (phiProdX P AH - Phi1RR2.phiProdTNX P AH WT) (endChartU P AH n₀ north x₀ ψ₀ s) s A₀
        (|Scales.τ₀ P| * Scales.rc P * Scales.ε P) 3 := by
    intro AH hAH
    subst hAH
    exact hmain
  refine ⟨8 * R₀, A₀, fun N hN WT hWT ↦ ⟨phiProdX (Is N).P (Is N).AH, phiProdX (Is N).P (Is N).AH -
    Phi1RR2.phiProdTNX (Is N).P (Is N).AH WT, fun q ↦ (phiProd_eq_X _ _ q).symm, fun q ↦ ?_,
    fun q s hs hlo hhi hsle ↦ ?_⟩⟩
  · show phiProdX (Is N).P (Is N).AH q.1 - Phi1RR2.phiProdTNX (Is N).P (Is N).AH WT q.1 = _
    rw [← phiProd_eq_X, ← phiProdTN_eq_X]
    rfl
  · have hR := (Is 0).AH.two_lt_R₁
    have hR1eq : (Is N).AH.R₁ = (Is 0).AH.R₁ := by rw [hY N]
    have hrY : R₀ ≤ (Is N).AH.r q.1.2 := by
      have := matching_r_lower hI N _ hlo
      have h8 : 8 * R₀ ≤ N := hN
      linarith
    have hend : 2 * (Is N).AH.R₁ < (Is N).AH.r q.1.2 := by rw [hR1eq]; linarith
    obtain ⟨nb, x₀, ψ₀, hz, hG, hnorm, -⟩ := refChart'_endU (Is N).P (Is N).AH q.1 hs hend hsle hhi
    rw [hz]
    refine hgen (Is N).AH (hY N) (Is N).P q.1.1 nb x₀ ψ₀ s WT hWT (hI.gs_eq N) hG ?_ ?_
    · rw [hnorm]; exact hrY
    · rw [hnorm]; exact hlo

end Approx
end EinsteinSmallDiameter
