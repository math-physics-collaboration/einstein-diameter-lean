import EinsteinSmallDiameter.Approx.VolumeFamilyAux1
import EinsteinSmallDiameter.Approx.VolumeCore
import EinsteinSmallDiameter.Approx.VolumeBaseAux1
import EinsteinSmallDiameter.Approx.VolumeDefs
import EinsteinSmallDiameter.Approx.ShellBoundsDiam

/-!
# Helpers for `VolumeFamily`: the strict core tubes
-/

open MeasureTheory Set Filter
open scoped ENNReal Manifold Topology ContDiff

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

variable {Is : ℕ → ConstructionInput}

theorem vfa_measurable_box3 : MeasurableSet volBox3G := by
  have : IsClosed volBox3G := by
    unfold volBox3G
    simp only [setOf_and]
    repeat' apply IsClosed.inter
    all_goals exact isClosed_le (by fun_prop) (by fun_prop)
  exact this.measurableSet

theorem vfa_vol_box3 : volume volBox3G ≤ ENNReal.ofReal 32 := by
  have hsub : volBox3G ⊆ ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm) ⁻¹'
      (Set.pi univ (fun k : Fin 3 => Icc (0 : ℝ) (![4, 4, 2] k))) := by
    intro n hn
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hn
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies]
    intro k
    fin_cases k
    · exact ⟨h0, h1⟩
    · exact ⟨h2, h3⟩
    · exact ⟨h4, h5⟩
  refine (measure_mono hsub).trans ?_
  rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage_equiv, volume_pi_pi]
  simp only [Real.volume_Icc, Fin.prod_univ_three]
  simp
  norm_num

/-- Volume of a sublevel set of the radius, transported along `AH = Yc.ah`. -/
theorem vfa_volY_le (Yc : CoreY) (AH : AtiyahHitchinData) (h : AH = Yc.ah) (c : ℝ) (hc : 1 ≤ c) :
    TauCeti.riemannianVolume 𝓘₄ AH.Y {y | AH.r y ≤ c} ≤ ENNReal.ofReal (Yc.Cvol * c ^ 3) := by
  subst h
  exact Yc.vol_le c hc

/-- `vol{r < t} ≤ C g_s t³ L_T L_b²` (proof of `vol_core_strict`). -/
theorem vfa_vol_core_strict (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) : VolCoreSpec' hI Sf := by
  obtain ⟨δ, hδ, happ⟩ := app_prod_core
  have hε : Tendsto (fun k ↦ Scales.ε (Is (k + Sf.N₀)).P) atTop (nhds 0) :=
    (fam_scales hI Sf).gs_LT
  have htend := dbf_xlog_tendsto Sf.C hε
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((tendsto_order.1 htend).2 δ hδ)
  set M : ℝ := max Yc.Cvol 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  refine ⟨128 * Real.sqrt 2 ^ 7 * M, k₀, fun k hk t hgt htT => ?_⟩
  set I := Is (k + Sf.N₀) with hIdef
  have hgs := fam_gs_lt hI (k + Sf.N₀)
  have hLb := fam_LT_lt hI (k + Sf.N₀)
  have hτ := fam_τ₀_ne (Is := Is) (k + Sf.N₀)
  have hLT := I.P.LT_pos
  have hL2 := I.P.L2_pos
  have hL3 := I.P.L3_pos
  have hgs0 := I.P.gs_pos
  have hgD : (Sf.datum hI k).gs = I.P.gs := rfl
  have hLD : (Sf.datum hI k).LT = I.P.LT := rfl
  have hLbD : (Sf.datum hI k).Lb = Scales.Lb I.P := rfl
  have hLb2 : Scales.Lb I.P ^ 2 = I.P.L2 * I.P.L3 := Real.sq_sqrt (by positivity)
  rw [hgD] at hgt
  rw [hLD] at htT
  have hS : (Sf.S k).err ≤ δ := by
    rw [Sf.err_eq]
    have := hk₀ k hk
    exact this.le
  have ht0 : 0 < t := hgs0.trans_le hgt
  set Bt : Set I.AH.Y := {y | I.P.gs * I.AH.r y < t} with hBt
  have hBtm : MeasurableSet Bt :=
    (isOpen_lt (continuous_const.mul I.AH.r_continuous) continuous_const).measurableSet
  set P : Fam → Set (TauCeti.WithMetric (Assembly.formMetric (Sf.datum hI k))) := fun F =>
    {z | z.ofWithMetric ∈ coreMap I F '' {q | q.1.1 ∈ volBox3G ∧ q.1.2 ∈ Bt}} with hP
  set X : ℝ := Real.sqrt 2 ^ 7 * (I.P.LT * I.P.L2 * I.P.L3 * I.P.gs ^ 4) * 32 * (M * (t / I.P.gs) ^ 3) with hX
  have hX0 : 0 ≤ X := by positivity
  have hpiece : ∀ F, rvol (Sf.datum hI k) (P F) ≤ ENNReal.ofReal X := by
    intro F
    have hcmp : ∀ q : CoreCover I.P I.AH, q.1.1 ∈ volBox3G → q.1.2 ∈ Bt → ∀ w : E7,
        Assembly.formInner (atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap I F) (Sf.S k).φ) q) w w ≤
          2 * Assembly.formInner (atPoint (phiProd I.P I.AH) q) w w := fun q _ hq w =>
      (happ I Sf.K (Sf.S k) hS F q (by simp only [Scales.rc]; have : I.P.gs * I.AH.r q.1.2 < t := hq; linarith) w).2
    have hup := coreVol_upper' (Sf.S k) hgs hLb hτ Yc (hY (k + Sf.N₀)).symm F volBox3G vfa_measurable_box3 Bt hBtm 2
      (by norm_num) hcmp
    refine hup.trans ?_
    have hv : TauCeti.riemannianVolume 𝓘₄ I.AH.Y Bt ≤ ENNReal.ofReal (M * (t / I.P.gs) ^ 3) := by
      refine le_trans (measure_mono ?_) ((vfa_volY_le Yc I.AH (hY (k + Sf.N₀)) (t / I.P.gs)
        (by rw [le_div_iff₀ hgs0]; linarith)).trans (ENNReal.ofReal_le_ofReal ?_))
      · intro y hy
        have : I.P.gs * I.AH.r y < t := hy
        show I.AH.r y ≤ t / I.P.gs
        rw [le_div_iff₀ hgs0]; linarith
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    calc ENNReal.ofReal (Real.sqrt 2 ^ 7 * (I.P.LT * I.P.L2 * I.P.L3 * I.P.gs ^ 4)) * volume volBox3G *
          TauCeti.riemannianVolume 𝓘₄ I.AH.Y Bt
        ≤ ENNReal.ofReal (Real.sqrt 2 ^ 7 * (I.P.LT * I.P.L2 * I.P.L3 * I.P.gs ^ 4)) * ENNReal.ofReal 32 *
          ENNReal.ofReal (M * (t / I.P.gs) ^ 3) := by gcongr; exact vfa_vol_box3
      _ = ENNReal.ofReal X := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have hsub : {z : TauCeti.WithMetric (Assembly.formMetric (Sf.datum hI k)) |
      (Sf.datum hI k).r z.ofWithMetric < t} ⊆ P Fam.F0 ∪ P Fam.F3 ∪ P Fam.F1 ∪ P Fam.F2 := by
    intro z hz
    have hz' : I.rM z.ofWithMetric < t := hz
    have hr1 : I.rM z.ofWithMetric < I.P.r1 := by rw [hI.r1_eq]; linarith
    obtain ⟨F, q, hq⟩ := coreMap_onto I z.ofWithMetric hr1
    obtain ⟨g, hg⟩ := vb_box3_cover' q.1.1
    have hmem : z ∈ P F := by
      refine ⟨g • q, ⟨hg, ?_⟩, (coreMap_invariant I F g q).trans hq⟩
      show I.P.gs * I.AH.r (I.AH.rot (rho g) q.1.2) < t
      rw [I.AH.r_rot, ← coreMap_radius I F q, hq]
      exact hz'
    cases F
    · exact Or.inl (Or.inl (Or.inl hmem))
    · exact Or.inl (Or.inl (Or.inr hmem))
    · exact Or.inl (Or.inr hmem)
    · exact Or.inr hmem
  have hU : rvol (Sf.datum hI k) (P Fam.F0 ∪ P Fam.F3 ∪ P Fam.F1 ∪ P Fam.F2) ≤
      ENNReal.ofReal X + ENNReal.ofReal X + ENNReal.ofReal X + ENNReal.ofReal X :=
    (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add (hpiece _) (hpiece _))) (hpiece _))) (hpiece _))
  refine (measure_mono hsub).trans (hU.trans ?_)
  rw [← ENNReal.ofReal_add hX0 hX0, ← ENNReal.ofReal_add (by positivity) hX0,
    ← ENNReal.ofReal_add (by positivity) hX0]
  apply ENNReal.ofReal_le_ofReal
  rw [hgD, hLD, hLbD, hLb2]
  apply le_of_eq
  simp only [hX]
  field_simp
  ring

end Approx
end EinsteinSmallDiameter
