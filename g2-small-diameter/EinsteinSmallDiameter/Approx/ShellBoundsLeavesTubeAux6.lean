import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTubeAux5
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTubeAux1
import EinsteinSmallDiameter.Approx.ReducedMid1

/-!
# Aux6 of `ShellBoundsLeavesTube`: the proof of `sblu_tube_pointRef'`

`sbluD_pointRef`: far case (`sbluC_far`) and near case (`sbluA_bulk_ref` + `sbluC_near_phi` + `sbluC_om_part`), then
`sbluB_pointRef_pt`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models BulkTorsion ShellReduceAux ShellReduceAux7 ShellReduceAux5

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem sbluC_admB_mono {I : ConstructionInput} {lo lo' hi : ℝ} {Ψ : E7 → CoreCover I.P I.AH} {t A : ℝ}
    (h : CoreAdmB I lo hi Ψ t A) (hlo : lo' ≤ lo) : CoreAdmB I lo' hi Ψ t A := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact ⟨h0, h1, fun p hp ↦ ⟨hlo.trans (h2 p hp).1, (h2 p hp).2.1, (h2 p hp).2.2⟩, h3, h4, h5⟩

theorem sbluD_pointRef {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (A₀ Ke : ℝ → ℝ) (N₀ : ℝ), (∀ A, 0 ≤ Ke A) ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S →
      ∀ (GM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 2)
        (EM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 3),
      TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ GM → TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ EM →
      (∀ p : BulkCover (Is N).D, 3 * Scales.rc (Is N).P / 2 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
          (bulkProj (Is N).D p) →
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) GM) p = 0 ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) EM) p = 0) →
      (∀ F q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) GM) q = atPoint (shellG S F) q ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) EM) q = atPoint (shellE S F) q) →
      ∀ (Φ : E7 → BulkCover (Is N).D) (s A : ℝ), 0 < s → ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ →
      (∀ p ∈ ball (0 : E7) 1, Scales.rc (Is N).P ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D (Φ p)) ∧
        s ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D (Φ p))) →
      holderENormOn 3 0 (ball 0 1) (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) p) ≤ ENNReal.ofReal A →
      (∀ p ∈ ball (0 : E7) 1, ∀ v : E7,
        A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) p) v‖ ^ 2) →
      (∀ p ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) p)) →
      PointRef (phiAdd (Is N)) (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) GM) Φ s (A₀ A)
          (Ke A * (Scales.rc (Is N).P * S.err)) 3 ∧
        PointRef (phiAdd (Is N)) (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) EM) Φ s (A₀ A)
          (Ke A * (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err)) 3 
:= by
  obtain ⟨Aref, N₁, hbulk⟩ := sbluA_bulk_ref hI hY
  obtain ⟨Kχ, N₂, hKχ0, hχ⟩ := sblc_chi_chart hI hY
  obtain ⟨KE, hKE0, hKE⟩ := sbluC_E_small hI K C hC
  obtain ⟨ε', hε', C', hC'0, hth⟩ := AtlasCpt25.adm_thicken (max Aref (Aref ^ 4))
  have hC0 : 0 < C := by linarith
  obtain ⟨N₃, hN₃⟩ := bt_eps_small hI (ε' / ((|KE Aref| + 1) * C)) (by positivity)
  set cχ : ℝ := max 1 (2 * Kχ Aref) with hcχ
  set CstG : ℝ := (3 + 3) * (|((7 : ℝ) / 8) ^ 2| * ((3 + 3) * (2 ^ 3 * (1 + cχ)))) with hCstG
  set CstE : ℝ := (3 + 3) * (|((7 : ℝ) / 8) ^ 3| * ((3 + 3) * (2 ^ 3 * (1 + cχ)))) with hCstE
  set Hc : ℝ := (3 + 3) * (|((7 : ℝ) / 8) ^ 3| * ((3 + 3) * (max Aref 0 + ε'))) with hHc
  have hcχ1 : 1 ≤ cχ := le_max_left _ _
  have hCstG0 : 0 ≤ CstG := by positivity
  have hCstE0 : 0 ≤ CstE := by positivity
  refine ⟨fun A ↦ max A (max Hc (2 * C')), fun _ ↦ max CstG CstE * |K Aref|,
    max N₁ (max N₂ N₃), fun _ ↦ by positivity, ?_⟩
  intro N hN S herr hL GM EM hGs hEs hz hc Φ s A hs hΦ hr hA1 hA2 hA3
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN₂ : N₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN₃' : N₃ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hε := fam_epsLog_nonneg hI N
  have herr0 : 0 ≤ S.err := by
    rw [herr, mul_assoc]; exact mul_nonneg (by linarith) hε
  have hrc := sr_rc_pos (Is N)
  have hτ := sbluC_tau_rc_le hI N
  have hτ0 : 0 ≤ |Scales.τ₀ (Is N).P| := abs_nonneg _
  have e1 : 0 ≤ Scales.rc (Is N).P * S.err := mul_nonneg hrc.le herr0
  have e2 : 0 ≤ |Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err := mul_nonneg (mul_nonneg hτ0 hrc.le) herr0
  have hKc0 : 0 ≤ max CstG CstE * |K Aref| := by positivity
  have hφs := phiAdd_smooth hI N
  -- smallness of `|KE| err`
  have hbε : |KE Aref| * S.err ≤ ε' := by
    obtain ⟨-, -, hεδ⟩ := hN₃ N hN₃'
    have hS' : S.err = C * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) := by rw [herr]; ring
    have h1 : S.err ≤ C * (ε' / ((|KE Aref| + 1) * C)) := by
      rw [hS']; exact mul_le_mul_of_nonneg_left hεδ hC0.le
    have h2 : C * (ε' / ((|KE Aref| + 1) * C)) = ε' / (|KE Aref| + 1) := by field_simp
    rw [h2] at h1
    calc |KE Aref| * S.err ≤ |KE Aref| * (ε' / (|KE Aref| + 1)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ ε' := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg (KE Aref)]
  have hreading : ContDiffOn ℝ 3 (fun y ↦ s⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) y) (ball 0 1) :=
    ((sbluB_reading_contDiffOn _ hφs Φ hΦ.contMDiffOn).of_le (by simp)).const_smul _
  have hQ : IsOpen {x : BulkCover (Is N).D | 3 * Scales.rc (Is N).P / 2 <
      rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D x)} :=
    isOpen_lt continuous_const ((continuous_rmin (Is N).P.L2_pos (Is N).P.L3_pos (Is N).P.LT_pos).comp
      (bt_bulkProj_smooth (Is N).D).continuous)
  -- the near case, at a point
  have near : ∀ p ∈ ball (0 : E7) 1, rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D (Φ p)) ≤
      3 * Scales.rc (Is N).P / 2 → ∃ ΨB : E7 → BulkCover (Is N).D,
      ContMDiffOn 𝓘₇ 𝓘₇ ∞ ΨB (ball 0 1) ∧ ΨB 0 = Φ p ∧ (mfderiv 𝓘₇ 𝓘₇ ΨB 0).IsInvertible ∧
      RefReading (phiAdd (Is N)) (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap (Is N)) GM) ΨB s
        (max A (max Hc (2 * C'))) (max CstG CstE * |K Aref| * (Scales.rc (Is N).P * S.err)) 3 ∧
      RefReading (phiAdd (Is N)) (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap (Is N)) EM) ΨB s
        (max A (max Hc (2 * C'))) (max CstG CstE * |K Aref| *
          (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err)) 3 := by
    intro p hp hnear
    obtain ⟨hrcp, hsr⟩ := hr p hp
    obtain ⟨F, Ψc, ΨB, hadm, hΨB, hΨB0, hinv, hcomm⟩ := hbulk N hN₁ (Φ p) s hrcp (by linarith) hs hsr
    refine ⟨ΨB, hΨB, hΨB0, hinv, ?_⟩
    have hΨc := hadm.2.1
    have ht2 : 7 * s / 8 ≤ 2 * Scales.rc (Is N).P := by linarith
    have hadm0 : CoreAdmB (Is N) 0 (2 * Scales.rc (Is N).P) Ψc (7 * s / 8) Aref :=
      sbluC_admB_mono hadm (by linarith)
    have hadm1 : CoreAdmB (Is N) (3 * Scales.rc (Is N).P / 4) (2 * Scales.rc (Is N).P) Ψc (7 * s / 8) Aref :=
      sbluC_admB_mono hadm (by linarith)
    -- the cut-off jets
    have hχall := hχ N hN₂ Ψc (7 * s / 8) Aref hadm0
    have hχ0 : ∀ p ∈ ball (0 : E7) 1, ‖shellChi (Is N) (Ψc p)‖ ≤ 1 := fun p hp ↦ (hχall p hp).1
    have hχJ : JB 3 (ball (0 : E7) 1) (fun v ↦ shellChi (Is N) (Ψc v)) cχ := by
      have := sbluC_chi_JB (shellChi (Is N)) (sblc_chi_smooth (Is N) (sblc_gsR1_lt (Is N))) Ψc hΨc hχ0
        (B := Kχ Aref * ((7 * s / 8) / Scales.rc (Is N).P)) (fun p hp m h1 h4 ↦ (hχall p hp).2 m h1 h4)
      refine this.mono le_rfl (max_le_max le_rfl ?_)
      have : (7 * s / 8) / Scales.rc (Is N).P ≤ 2 := by
        rw [div_le_iff₀ hrc]; linarith
      nlinarith [hKχ0 Aref]
    -- the two `om` parts
    have hbd : ∀ {x e0 : ℝ}, 0 ≤ e0 → x ≤ |x| → ENNReal.ofReal (x * e0) ≤ ENNReal.ofReal (|x| * e0) :=
      fun he hx ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hx he)
    have omG := sbluC_om_part (I := Is N) F (S.Γ F) (S.Γ_smooth F) (shellChi (Is N)) GM
      (fun q ↦ (hc F q).1) Ψc ΨB s cχ (|K Aref| * (Scales.rc (Is N).P * S.err)) hs (by linarith)
      (by positivity) hΨc hΨB hcomm hχJ
      ((sblo_ccs_ball (Is N) (hL.Γ_small F) Ψc (7 * s / 8) Aref hadm1).trans
        (hbd e1 (le_abs_self _)))
    have omE := sbluC_om_part (I := Is N) F (S.D F) (S.D_smooth F) (shellChi (Is N)) EM
      (fun q ↦ (hc F q).2) Ψc ΨB s cχ (|K Aref| * (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err)) hs
      (by linarith) (by positivity) hΨc hΨB hcomm hχJ
      ((sblo_ccs_ball (Is N) (hL.D_small F) Ψc (7 * s / 8) Aref hadm1).trans
        (hbd e2 (le_abs_self _)))
    -- the `φ_add` part
    have hEb := (sblo_ccs_ball (Is N) (hKE N S herr hL F) Ψc (7 * s / 8) Aref hadm1).trans
      (hbd herr0 (le_abs_self _))
    obtain ⟨ph1, ph2, ph3⟩ := sbluC_near_phi S hL F Ψc ΨB s Aref (|KE Aref| * S.err) ε' C' hs hadm hΨB hcomm hφs
      (sbluC_E_smooth hI N S F) hEb (by positivity) hbε hth hC'0
    have hH : ENNReal.ofReal Hc ≤ ENNReal.ofReal (max A (max Hc (2 * C'))) :=
      ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _))
    have hmetric : ∀ y ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading ΨB (phiAdd (Is N)) y) ∧
        ∀ v : E7, (max A (max Hc (2 * C')))⁻¹ * ‖v‖ ^ 2 ≤
          ‖frame (s⁻¹ ^ 3 • chartReading ΨB (phiAdd (Is N)) y) v‖ ^ 2 := by
      intro y hy
      obtain ⟨hp1, hp2⟩ := ph3 y hy
      refine ⟨hp1, fun v ↦ le_trans ?_ (hp2 v)⟩
      refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) (by positivity)
      exact (le_max_right _ _).trans (le_max_right _ _)
    have hbG : ENNReal.ofReal ((3 + 3) * (|((7 : ℝ) / 8) ^ 2| * ((3 + 3) * (2 ^ 3 * (1 + cχ) *
        (|K Aref| * (Scales.rc (Is N).P * S.err)))))) ≤
        ENNReal.ofReal (max CstG CstE * |K Aref| * (Scales.rc (Is N).P * S.err)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have : (3 + 3) * (|((7 : ℝ) / 8) ^ 2| * ((3 + 3) * (2 ^ 3 * (1 + cχ) *
          (|K Aref| * (Scales.rc (Is N).P * S.err))))) = CstG * (|K Aref| * (Scales.rc (Is N).P * S.err)) := by
        rw [hCstG]; ring
      rw [this]
      calc CstG * (|K Aref| * (Scales.rc (Is N).P * S.err)) ≤
            max CstG CstE * (|K Aref| * (Scales.rc (Is N).P * S.err)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (abs_nonneg _) e1)
        _ = _ := by ring
    have hbE : ENNReal.ofReal ((3 + 3) * (|((7 : ℝ) / 8) ^ 3| * ((3 + 3) * (2 ^ 3 * (1 + cχ) *
        (|K Aref| * (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err)))))) ≤
        ENNReal.ofReal (max CstG CstE * |K Aref| * (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have : (3 + 3) * (|((7 : ℝ) / 8) ^ 3| * ((3 + 3) * (2 ^ 3 * (1 + cχ) *
          (|K Aref| * (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err))))) =
          CstE * (|K Aref| * (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err)) := by
        rw [hCstE]; ring
      rw [this]
      calc CstE * (|K Aref| * (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err)) ≤
            max CstG CstE * (|K Aref| * (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (abs_nonneg _) e2)
        _ = _ := by ring
    exact ⟨⟨ph1, omG.1, ph2.trans hH, hmetric, omG.2.trans hbG⟩,
      ⟨ph1, omE.1, ph2.trans hH, hmetric, omE.2.trans hbE⟩⟩
  -- assembly
  have hApos : True := trivial
  constructor
  · intro p hp
    by_cases hfar : 3 * Scales.rc (Is N).P / 2 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D (Φ p))
    · exact sbluC_far _ _ Φ s A _ _ 3 hΦ _ hQ (fun x hx ↦ (hz x hx).1) p hp hfar
        (mul_nonneg hKc0 e1) (le_max_left _ _) hreading hA1 hA2 hA3
    · obtain ⟨ΨB, hΨB, hΨB0, hinv, hRG, -⟩ := near p hp (not_lt.mp hfar)
      exact sbluB_pointRef_pt _ _ Φ s _ _ 3 hΦ p hp ΨB hΨB hΨB0 hinv hRG
  · intro p hp
    by_cases hfar : 3 * Scales.rc (Is N).P / 2 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D (Φ p))
    · exact sbluC_far _ _ Φ s A _ _ 3 hΦ _ hQ (fun x hx ↦ (hz x hx).2) p hp hfar
        (mul_nonneg hKc0 e2) (le_max_left _ _) hreading hA1 hA2 hA3
    · obtain ⟨ΨB, hΨB, hΨB0, hinv, -, hRE⟩ := near p hp (not_lt.mp hfar)
      exact sbluB_pointRef_pt _ _ Φ s _ _ 3 hΦ p hp ΨB hΨB hΨB0 hinv hRE

end Approx
end EinsteinSmallDiameter
