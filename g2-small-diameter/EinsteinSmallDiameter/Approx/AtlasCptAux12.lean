import EinsteinSmallDiameter.Approx.AtlasCptAux11

/-!
# Core compact pieces: the finite cover of one member

`acpt_member_cover`: from `CptYData` for the package and `R = R₁ g_s`, finitely many valid pieces covering the centres with `r ≤ 3R/2`,
for every `c₀` with `8 c₀ R₁ ≤ δmin`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Phi1RR2

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem acpt_member_cover (I : ConstructionInput) {R₁ : ℝ} (hR₁ : I.P.R = R₁ * I.P.gs)
    (hr1 : I.P.r1 = I.P.LT / 4) {δmin C c₀ : ℝ} (hδmin : 0 < δmin) (hc₀ : 0 < c₀)
    (hc : 8 * c₀ * R₁ ≤ δmin) (hdata : CptYData I.AH (3 * R₁ / 2) (R₁ / 4) δmin C) :
    ∃ (ι : Type) (_ : Fintype ι) (B : ι → CoreCptPiece I), (∀ j, CoreCptPieceOK I c₀ C (B j)) ∧
      ∀ x : I.sevenManifold.M, I.rM x ≤ 3 * I.P.R / 2 →
        ∃ j, ∃ q ∈ coreCptKp I c₀ (B j), coreCptPsi I c₀ (B j) q 0 = x := by
  classical
  have hgs : 0 < I.P.gs := I.P.gs_pos
  have hRpos : 0 < I.P.R := I.P.R_pos
  have hR₁pos : 0 < R₁ := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have hRLT : 16 * I.P.R < I.P.LT := I.P.R_lt_LT
  have hLT : 0 < I.P.LT := I.P.LT_pos
  obtain ⟨ι, hι, yc, A, δ, hδ, hgood, hcov⟩ := hdata
  obtain ⟨ms, s1, s2, hs, hscov⟩ := acpt_scales (g := I.P.gs) (R := I.P.R) hgs (rfm_two_gs_lt_R I)
  obtain ⟨S, hS⟩ := acpt_box_net
  -- centres of the pieces are inside the cover
  have hrc : ∀ i, I.P.gs * I.AH.r (yc i) < I.P.r1 := by
    intro i
    have h0 : (0 : E4) ∈ closedBall (0 : E4) (3 * δ i) := mem_closedBall_self (by linarith [hδ i])
    have h1 := (hgood i 0 h0).2.1
    have h2 : cptF I.AH (yc i) (A i) 0 = yc i := by
      show (extChartAt 𝓘₄ (yc i)).symm (extChartAt 𝓘₄ (yc i) (yc i) + A i 0) = yc i
      rw [map_zero, add_zero]
      exact (extChartAt 𝓘₄ (yc i)).left_inv (mem_extChartAt_source _)
    rw [h2] at h1
    rw [hr1]
    have h3 : I.P.gs * I.AH.r (yc i) < I.P.gs * (3 * R₁ / 2 + R₁ / 4) := mul_lt_mul_of_pos_left h1 hgs
    have h4 : I.P.gs * (3 * R₁ / 2 + R₁ / 4) = 7 * I.P.R / 4 := by rw [hR₁]; ring
    linarith
  let dpt : ι → CoreCover I.P I.AH := fun i => ⟨(0, yc i), hrc i⟩
  let Bf : Fin 4 × ι × S × Fin ms → CoreCptPiece I := fun idx =>
    { F := acptFam idx.1, yc := yc idx.2.1, A := (A idx.2.1 : E4 →L[ℝ] E4),
      zc := extChartAt 𝓘₄ (yc idx.2.1) (yc idx.2.1), nc := (idx.2.2.1 : E3), δn := 1, δz := δ idx.2.1,
      s₁ := s1 idx.2.2.2, s₂ := s2 idx.2.2.2, d := dpt idx.2.1 }
  refine ⟨Fin 4 × ι × S × Fin ms, inferInstance, Bf, ?_, ?_⟩
  · -- validity
    rintro ⟨a, i, c, j⟩
    obtain ⟨hs1, hs12, hs2, hs3⟩ := hs j
    have hδi : δmin ≤ δ i := hδ i
    refine ⟨⟨hc₀, one_pos, by linarith, hs1, hs12.le, hs2, fun z hz => ?_⟩, ?_, hs12, hs3⟩
    · have hz' : z ∈ closedBall (0 : E4) (3 * δ i) := by
        refine closedBall_subset_closedBall ?_ hz
        have h1 : 4 * c₀ * s2 j / I.P.gs ≤ δ i := by
          rw [div_le_iff₀ hgs]
          have : 4 * c₀ * s2 j ≤ 4 * c₀ * (2 * I.P.R) := by gcongr
          have h8 : 4 * c₀ * (2 * I.P.R) = 8 * c₀ * R₁ * I.P.gs := by rw [hR₁]; ring
          nlinarith
        show 2 * δ i + 4 * c₀ * s2 j / I.P.gs ≤ 3 * δ i
        linarith
      obtain ⟨h1, h2, h3, h4⟩ := hgood i z hz'
      refine ⟨h1, ?_, h3, fun l k hk => h4 l k hk⟩
      have h5 : I.P.gs * I.AH.r (cptF I.AH (yc i) (A i) z) < I.P.gs * (3 * R₁ / 2 + R₁ / 4) :=
        mul_lt_mul_of_pos_left h2 hgs
      have h6 : I.P.gs * (3 * R₁ / 2 + R₁ / 4) = 7 * I.P.R / 4 := by rw [hR₁]; ring
      have h7 : Scales.rc I.P = I.P.LT / 8 := rfl
      show I.P.gs * I.AH.r (cptF I.AH (yc i) (A i) z) < Scales.rc I.P
      linarith
    · show Scales.rc I.P ≤ I.P.r1
      rw [hr1]; show I.P.LT / 8 ≤ I.P.LT / 4
      linarith
  · -- covering
    intro x hx
    have hr1x : I.rM x < I.P.r1 := by rw [hr1]; linarith
    obtain ⟨F, q, hq⟩ := coreMap_onto I x hr1x
    obtain ⟨g, hg⟩ := vb_box3_cover' q.1.1
    set q' : CoreCover I.P I.AH := g • q with hq'def
    have hq' : coreMap I F q' = x := (coreMap_invariant I F g q).trans hq
    have hn' : q'.1.1 ∈ volBox3G := hg
    have hrad : I.P.gs * I.AH.r q'.1.2 = I.rM x := by rw [← coreMap_radius I F q', hq']
    have hrY : I.AH.r q'.1.2 ≤ 3 * R₁ / 2 := by
      have : I.P.gs * I.AH.r q'.1.2 ≤ I.P.gs * (3 * R₁ / 2) := by
        rw [hrad]; calc I.rM x ≤ 3 * I.P.R / 2 := hx
          _ = I.P.gs * (3 * R₁ / 2) := by rw [hR₁]; ring
      exact le_of_mul_le_mul_left this hgs
    obtain ⟨i, z, hz, hzf⟩ := hcov q'.1.2 hrY
    obtain ⟨c, hcS, hnc⟩ := hS _ hn'
    set sc : ℝ := max (I.rM x) I.P.gs with hsc
    have hsc1 : I.P.gs ≤ sc := le_max_right _ _
    have hsc2 : sc ≤ 3 * I.P.R / 2 := max_le hx (by linarith [rfm_two_gs_lt_R I])
    obtain ⟨j, hj⟩ := hscov sc ⟨hsc1, hsc2⟩
    obtain ⟨a, ha⟩ := acptFam_surj F
    have hδpos : 0 < δ i := by linarith [hδ i]
    have hscI : sqIcc (s1 j) (s2 j) sc = sc := acpt_sqIcc_eq_le (hj.1.trans hj.2) ⟨hj.1, hj.2⟩
    have hΨ : coreCptPsi I c₀ (Bf (a, i, ⟨c, hcS⟩, j)) (acptMk (q'.1.1 - c) z sc) 0 = x := by
      have e1 : coreCptPsi I c₀ (Bf (a, i, ⟨c, hcS⟩, j)) (acptMk (q'.1.1 - c) z sc) 0 =
          coreMap I F (toCoreCover I (dpt i)
            (nMul (c + sqBall 1 (q03 (acptMk (q'.1.1 - c) z sc)))
              (nScale I.P (sqIcc (s1 j) (s2 j) (acptMk (q'.1.1 - c) z sc 7)) (v03 (sqBall c₀ 0))),
             cptF I.AH (yc i) (A i) (sqBall (δ i) (q37 (acptMk (q'.1.1 - c) z sc)) +
               (sqIcc (s1 j) (s2 j) (acptMk (q'.1.1 - c) z sc 7) / I.P.gs) • v37 (sqBall c₀ 0)))) := by
        rw [← ha]; rfl
      rw [e1, acptMk_q03, acptMk_q37, acptMk_7, acpt_sqBall_zero, acpt_v03_zero, acpt_v37_zero,
        acpt_nScale_zero, acpt_nMul_zero, smul_zero, add_zero,
        acpt_sqBall_eq one_pos (by simpa using hnc), acpt_sqBall_eq hδpos hz.le, add_sub_cancel, hzf]
      have : toCoreCover I (dpt i) (q'.1.1, q'.1.2) = q' := by
        unfold toCoreCover
        rw [dif_pos q'.2]
      rw [this, hq']
    refine ⟨(a, i, ⟨c, hcS⟩, j), acptMk (q'.1.1 - c) z sc, ?_, hΨ⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ‖q03 (acptMk (q'.1.1 - c) z sc)‖ ≤ 1
      rw [acptMk_q03]; exact hnc
    · show ‖q37 (acptMk (q'.1.1 - c) z sc)‖ ≤ δ i
      rw [acptMk_q37]; exact hz.le
    · show acptMk (q'.1.1 - c) z sc 7 ∈ Icc (s1 j) (s2 j)
      rw [acptMk_7]; exact hj
    · rw [hΨ, acptMk_7]
      show sc = min (max (I.rM x) I.P.gs) (Scales.Lb I.P)
      rw [← hsc]
      symm
      refine min_eq_left ?_
      have hL : 4 * I.P.LT ≤ Scales.Lb I.P := by
        show 4 * I.P.LT ≤ Real.sqrt (I.P.L2 * I.P.L3)
        apply Real.le_sqrt_of_sq_le
        nlinarith [I.P.L2_ge, I.P.L3_ge]
      linarith

end Approx
end EinsteinSmallDiameter
