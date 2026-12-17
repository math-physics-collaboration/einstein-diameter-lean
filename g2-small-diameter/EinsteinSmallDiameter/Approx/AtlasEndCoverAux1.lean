import EinsteinSmallDiameter.Approx.AtlasEndAux1
import EinsteinSmallDiameter.Approx.AtlasCptAux11
import EinsteinSmallDiameter.Approx.ReducedFarMid

/-!
# Core end pieces: the finite cover, part 1: surjectivity of the parametrisation

`aec_decomp`: every centre `x` with `3R/2 ≤ r ≤ 3r_c/2` is `coreMap F (n, endMap (ghZ b x' ψ))` with `n` in the box,
`ψ ∈ [0, 2π]`, `|x'| g_s = r`, and the sign `b` of the Dirac section matching `x'³`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models

/-- The angle can be reduced to `[0, 2π]` (the `Q₈`-relation `z ~ iz`). -/
theorem aec_psi_reduce (AH : AtiyahHitchinData) (n : Bool) (x : E3) (ψ0 : ℝ) (hR : AH.R₁ < ‖x‖)
    (hd : if n then 0 < ‖x‖ + x 2 else 0 < ‖x‖ - x 2) :
    ∃ ψ ∈ Set.Icc 0 (2 * Real.pi), AH.endMap (ghZ n x ψ) = AH.endMap (ghZ n x ψ0) := by
  have hp : 0 < 2 * Real.pi := by positivity
  set ψ := toIcoMod hp 0 ψ0 with hψdef
  set m := toIcoDiv hp 0 ψ0 with hmdef
  have hψ : ψ + m • (2 * Real.pi) = ψ0 := toIcoMod_add_toIcoDiv_zsmul hp 0 ψ0
  rw [zsmul_eq_mul] at hψ
  have hmem := toIcoMod_mem_Ico' hp ψ0
  refine ⟨ψ, ⟨hmem.1, hmem.2.le⟩, ?_⟩
  have hs : ∀ t, sqNorm (ghZ n x t) = ‖x‖ := fun t => (u1_ghZ_spec n x t hd).1
  rw [AH.endMap_eq_iff _ _ (by rw [hs]; exact hR) (by rw [hs]; exact hR)]
  set k : ℕ := (m % 4).toNat with hk
  have hk' : (k : ℤ) = m % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  refine ⟨k, Or.inl ?_⟩
  unfold ghZ
  rw [smul_smul]
  congr 1
  have e1 : (m : ℤ) = 4 * (m / 4) + k := by rw [hk']; exact (Int.mul_ediv_add_emod m 4).symm
  have e2 : Complex.I * ((ψ0 / 4 : ℝ) : ℂ) =
      Complex.I * ((ψ / 4 : ℝ) : ℂ) + ((m / 4 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
        (k : ℂ) * (Real.pi / 2 * Complex.I) := by
    have h1 : (ψ0 : ℂ) = ψ + m * (2 * Real.pi) := by rw [← hψ]; push_cast; ring
    have h2 : (m : ℂ) = 4 * ((m / 4 : ℤ) : ℂ) + k := by exact_mod_cast e1
    push_cast
    rw [h1, h2]
    ring
  rw [e2, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_natCast_mul,
    Complex.exp_pi_div_two_mul_I]
  ring

theorem aec_decomp (I : ConstructionInput) (hr1 : I.P.r1 = I.P.LT / 4) (x : I.sevenManifold.M)
    (h1 : 3 * I.P.R / 2 ≤ I.rM x) (h2 : I.rM x ≤ 3 * Scales.rc I.P / 2) :
    ∃ (F : Fam) (q' : CoreCover I.P I.AH) (b : Bool) (x' : E3) (ψ : ℝ), coreMap I F q' = x ∧
      q'.1.1 ∈ volBox3G ∧ ψ ∈ Set.Icc 0 (2 * Real.pi) ∧ I.AH.endMap (ghZ b x' ψ) = q'.1.2 ∧
      I.P.gs * ‖x'‖ = I.rM x ∧ (if b then 0 ≤ x' 2 else x' 2 ≤ 0) := by
  have hgs : 0 < I.P.gs := I.P.gs_pos
  have hRpos : 0 < I.P.R := I.P.R_pos
  have hLT : 0 < I.P.LT := I.P.LT_pos
  have hrc : Scales.rc I.P = I.P.LT / 8 := rfl
  have hr1x : I.rM x < I.P.r1 := by rw [hr1]; rw [hrc] at h2; linarith
  obtain ⟨F, q, hq⟩ := coreMap_onto I x hr1x
  obtain ⟨g, hg⟩ := vb_box3_cover' q.1.1
  set q' : CoreCover I.P I.AH := g • q with hq'def
  have hq' : coreMap I F q' = x := (coreMap_invariant I F g q).trans hq
  have hn' : q'.1.1 ∈ volBox3G := hg
  have hrad : I.P.gs * I.AH.r q'.1.2 = I.rM x := by rw [← coreMap_radius I F q', hq']
  have hR1 : I.AH.R₁ < I.AH.r q'.1.2 := by
    have := I.hR
    refine lt_of_mul_lt_mul_left ?_ hgs.le
    linarith
  obtain ⟨z, hz, hzy⟩ := I.AH.endMap_surj _ hR1
  have hzr : sqNorm z = I.AH.r q'.1.2 := by rw [← hzy, I.AH.r_endMap z hz]
  have hpos : 0 < sqNorm z := by linarith [I.AH.two_lt_R₁]
  have hcen := u1_ghZ_centre z hpos
  have hnorm : ‖ghX0 z‖ = sqNorm z := u1_norm_ghX0 z
  have hsp := ghN0_spec z
  have hd : (if ghN0 z then 0 < ‖ghX0 z‖ + ghX0 z 2 else 0 < ‖ghX0 z‖ - ghX0 z 2) := by
    generalize ghN0 z = b at hsp ⊢
    cases b <;> simp at hsp ⊢ <;> linarith
  obtain ⟨ψ, hψ, he⟩ := aec_psi_reduce I.AH (ghN0 z) (ghX0 z) (ghψ0 z) (by rw [hnorm]; linarith) hd
  refine ⟨F, q', ghN0 z, ghX0 z, ψ, hq', hn', hψ, ?_, ?_, hsp⟩
  · rw [he, hcen]; exact hzy
  · rw [hnorm, hzr]; exact hrad

end Approx
end EinsteinSmallDiameter
