import EinsteinSmallDiameter.Approx.ACoreRefReading4
import EinsteinSmallDiameter.Approx.Phi1RefReading
import EinsteinSmallDiameter.Approx.Phi1RefReadingCpt

/-!
# ACoreRefReading5: the form half `RefOm (aCore • λ¹²³)` in the reference charts (U3)

`aOmX I F = a_F(n)·λ¹²³` on `ℝ³ × Y`. In every `rawChart n₀ (chartT P n₀ s) f` the scaled reading is
`a_F(n₀·(sΛ⁻¹ tProj p))·(λ-wedge of the constant forms)` (`reading_aOm`): the `Y`-chart `f` plays no role, so end and compact
charts are treated at once. The `C³` bound of the scalar factor is `Atil_jets_pt` (`ACoreRefReading4`).
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace ACoreRR

open Construction Existence Nil AHEndModel Models ShellReduceAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- `λ¹²³` on `ℝ³ × Y`. -/
noncomputable def lam123X (P : Params) (AH : AtiyahHitchinData) : TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ 3 :=
  TauCeti.RoughForm.wedge (LamX P AH 0) (TauCeti.RoughForm.wedge (LamX P AH 1) (LamX P AH 2))

/-- `a_F(n) = c_F(Φ_F(n,0)) − 1`. -/
noncomputable def aN (P : Params) (F : Fam) (n : E3) : ℝ := cF P F (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩) - 1

/-- `a_F λ¹²³` on `ℝ³ × Y`. -/
noncomputable def aOmX (I : ConstructionInput) (F : Fam) : TauCeti.RoughForm 𝓘₇ (E3 × I.AH.Y) ℝ 3 :=
  fun q ↦ aN I.P F q.1 • lam123X I.P I.AH q

theorem aOmX_eq (I : ConstructionInput) (F : Fam) (q : CoreCover I.P I.AH) :
    aOmX I F q.1 = (aCore I F q • w12 (lam I.P I.AH 0 q) (w11 (lam I.P I.AH 1 q) (lam I.P I.AH 2 q)) : Alt 3) := by
  show aN I.P F q.1.1 • lam123X I.P I.AH q.1 = _
  have h : ∀ i, lam I.P I.AH i q = LamX I.P I.AH i q.1 := fun i ↦ LamC_eq I.P I.AH i q
  rw [h 0, h 1, h 2]
  unfold lam123X
  have e1 := Phi1RR2.rough_wedge_apply (LamX I.P I.AH 1) (LamX I.P I.AH 2) q.1
  have e2 := Phi1RR2.rough_wedge_apply (LamX I.P I.AH 0)
    (TauCeti.RoughForm.wedge (LamX I.P I.AH 1) (LamX I.P I.AH 2)) q.1
  simp only [atPoint] at e1 e2
  rw [e2, e1]
  rfl

/-- every reference chart is a `rawChart` over the translation `chartT`. -/
theorem refChart'_raw (P : Params) (AH : AtiyahHitchinData) (q : E3 × AH.Y) (s : ℝ) :
    ∃ f : E4 → AH.Y, refChart' P AH q s = rawChart AH q.1 (chartT P q.1 s) f := by
  unfold refChart' refChart
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem reading_LamX_md (P : Params) (AH : AtiyahHitchinData) (a : E3) (T : E7 →L[ℝ] E3) (f : E4 → AH.Y)
    (p : E7) (hΦ : MDifferentiableAt 𝓘₇ 𝓘₇ (rawChart AH a T f) p) (j : Fin 3) :
    chartReading (rawChart AH a T f) (LamX P AH j) p =
      (lamN P j (a + T p)).compContinuousLinearMap T := by
  have hsn : MDifferentiableAt 𝓘₇ 𝓘(ℝ, E3) (Prod.fst : E3 × AH.Y → E3) (rawChart AH a T f p) :=
    ((pr2_contMDiff_fst AH).mdifferentiable (by simp)) _
  have hc : mfderiv 𝓘₇ 𝓘(ℝ, E3) (Prod.fst ∘ rawChart AH a T f) p = T := by
    have e : (Prod.fst ∘ rawChart AH a T f : E7 → E3) = fun v ↦ a + T v := rfl
    rw [e, mfderiv_eq_fderiv]
    exact (T.hasFDerivAt.const_add a).fderiv
  have hc2 := mfderiv_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := 𝓘(ℝ, E3)) p hsn hΦ
  unfold chartReading LamX
  ext v
  show (TauCeti.mpullback 𝓘₇ 𝓘(ℝ, E3) (Prod.fst : E3 × AH.Y → E3) (lamN P j) (rawChart AH a T f p))
    (fun i => mfderiv 𝓘₇ 𝓘₇ (rawChart AH a T f) p (v i)) = (lamN P j (a + T p)) (fun i => T (v i))
  rw [TauCeti.mpullback_apply]
  congr 1
  funext i
  have := congrArg (fun L => L (v i)) (hc2.symm.trans hc)
  exact this

/-- the scaled reading of `a_F λ¹²³` in a `rawChart`. -/
theorem reading_aOm (I : ConstructionInput) (F : Fam) (n₀ : E3) {s : ℝ} (hs : s ≠ 0) (f : E4 → I.AH.Y) (p : E7)
    (hΦ : MDifferentiableAt 𝓘₇ 𝓘₇ (rawChart I.AH n₀ (chartT I.P n₀ s) f) p) :
    s⁻¹ ^ 3 • chartReading (rawChart I.AH n₀ (chartT I.P n₀ s) f) (aOmX I F) p =
      aN I.P F (n₀ + chartT I.P n₀ s p) •
        ContinuousAlternatingMap.wedge (Phi1RR2.lamS (s * I.P.LT / (I.P.L2 * I.P.L3)) 0 p)
          (ContinuousAlternatingMap.wedge (Phi1RR2.lamS (s * I.P.LT / (I.P.L2 * I.P.L3)) 1 p)
            (Phi1RR2.lamS (s * I.P.LT / (I.P.L2 * I.P.L3)) 2 p)) := by
  have h1 : chartReading (rawChart I.AH n₀ (chartT I.P n₀ s) f) (aOmX I F) p =
      aN I.P F (n₀ + chartT I.P n₀ s p) •
        chartReading (rawChart I.AH n₀ (chartT I.P n₀ s) f) (lam123X I.P I.AH) p := by
    unfold chartReading
    ext v
    rfl
  have hL := fun j ↦ reading_LamX_md I.P I.AH n₀ (chartT I.P n₀ s) f p hΦ j
  have h2 : chartReading (rawChart I.AH n₀ (chartT I.P n₀ s) f) (lam123X I.P I.AH) p =
      s ^ 3 • ContinuousAlternatingMap.wedge (Phi1RR2.lamS (s * I.P.LT / (I.P.L2 * I.P.L3)) 0 p)
          (ContinuousAlternatingMap.wedge (Phi1RR2.lamS (s * I.P.LT / (I.P.L2 * I.P.L3)) 1 p)
            (Phi1RR2.lamS (s * I.P.LT / (I.P.L2 * I.P.L3)) 2 p)) := by
    unfold lam123X
    rw [Phi1RR2.chartReading_wedge, Phi1RR2.chartReading_wedge, hL 0, hL 1, hL 2, Phi1RR2.reading_lam_cpt,
      Phi1RR2.reading_lam_cpt, Phi1RR2.reading_lam_cpt]
    simp only [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right]
    rw [smul_smul, smul_smul]
    ring_nf
  rw [h1, h2, smul_smul, smul_smul]
  congr 1
  field_simp

theorem c_bound (P : Params) (s E : ℝ) (hs : 0 ≤ s) (hsE : s ≤ E * P.LT) :
    |s * P.LT / (P.L2 * P.L3)| ≤ E := by
  have hT := P.LT_pos
  have h2 := P.L2_ge
  have h3 := P.L3_ge
  have hp : 0 < P.L2 * P.L3 := by have := P.L2_pos; have := P.L3_pos; positivity
  have hc0 : 0 ≤ s * P.LT / (P.L2 * P.L3) := by positivity
  rw [abs_of_nonneg hc0, div_le_iff₀ hp]
  have hE : 0 ≤ E := by
    by_contra h
    push_neg at h
    nlinarith
  have : P.LT * P.LT ≤ P.L2 * P.L3 := by nlinarith
  calc s * P.LT ≤ E * P.LT * P.LT := by nlinarith
    _ ≤ E * (P.L2 * P.L3) := by nlinarith

theorem jb_T1 (c0 : ℝ) (hc0 : 0 ≤ c0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, |c| ≤ c0 →
    JB 3 (ball (0 : E7) 1) (fun p ↦ ContinuousAlternatingMap.wedge (Phi1RR2.lamS c 0 p)
      (ContinuousAlternatingMap.wedge (Phi1RR2.lamS c 1 p) (Phi1RR2.lamS c 2 p))) C := by
  set Ck := c0 * ‖E7.coord 2‖ with hCk
  have hCk0 : 0 ≤ Ck := by positivity
  refine ⟨‖Phi1RR2.A0‖ + ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Alt 3 →L[ℝ] Alt 3)‖ * 2 ^ 3 * Ck * ‖Phi1RR2.A1‖,
    by positivity, fun c hc ↦ ?_⟩
  have hk := Phi1RR2.jb_kfun c0 c hc
  have tA0 := JB.const (n := 3) (ball (0 : E7) 1) Phi1RR2.A0
  have tA1 := Phi1RR2.jb_smulfun (m := 3) (X := fun _ ↦ Phi1RR2.A1) hCk0 (norm_nonneg _) hk
    (JB.const (n := 3) (ball (0 : E7) 1) Phi1RR2.A1)
  have tot := JB.add isOpen_ball tA0 tA1
  refine tot.congr isOpen_ball (fun p _ ↦ ?_)
  simp only [Phi1RR2.A0, Phi1RR2.A1, Phi1RR2.W23, Phi1RR2.lamS, ContinuousAlternatingMap.wedge_add_left,
    ContinuousAlternatingMap.wedge_smul_left]

set_option maxHeartbeats 800000 in
/-- **Form half**: `RefOm (a_F λ¹²³)` in every reference chart of the region, bound `C ε log(1/ε)`. -/
theorem aOm_refOm {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (F : Fam) (q : E3 × (Is N).AH.Y) (s : ℝ), ShellPt (Is N) q s →
      RefOm (aOmX (Is N) F) (refChart' (Is N).P (Is N).AH q s) s
        (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) 3 := by
  obtain ⟨Eb, hEb, hEbN⟩ := cpt_gs_le hI
  set E : ℝ := max Eb (1 / 4) with hE
  have hE0 : 0 ≤ E := hEb.trans (le_max_left _ _)
  set R : ℝ := ‖(tProj : E7 →L[ℝ] E3)‖ with hR
  have hR0 : 0 ≤ R := norm_nonneg _
  obtain ⟨K, hK0, hK⟩ := Atil_jets_pt E R hE0 hR0
  obtain ⟨CT, hCT0, hCT⟩ := jb_T1 E hE0
  set Tn : ℝ := (max 1 R) ^ 3 with hTn
  have hTn0 : 0 ≤ Tn := by positivity
  set Ls : ℝ := ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Alt 3 →L[ℝ] Alt 3)‖ with hLs
  refine ⟨(3 + 3) * (Ls * 2 ^ 3 * (K * Tn) * CT), by positivity, fun N F q s hsp ↦ ?_⟩
  obtain ⟨hs0, h1, h2⟩ := hsp
  have hLT := (Is N).P.LT_pos
  have hε : 0 < Scales.ε (Is N).P := div_pos (Is N).P.gs_pos hLT
  obtain ⟨hf1, -⟩ := BulkTorsion.eps_log_facts (Is N).P (hI.L2_eq_L3 N) (hI.gs_eq N)
  have hlog : 0 ≤ Real.log (1 / Scales.ε (Is N).P) := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans hf1
  set X : ℝ := Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) with hX
  have hX0 : 0 ≤ X := by positivity
  have hsE : s ≤ E * (Is N).P.LT := by
    refine h2.trans (max_le ?_ ?_)
    · exact (hEbN N).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hLT.le)
    · have : (Is N).P.gs * (Is N).AH.r q.2 ≤ (Is N).P.LT / 4 := by
        have h1' : (Is N).P.gs * (Is N).AH.r q.2 ≤ 2 * ((Is N).P.LT / 8) := by simpa [Scales.rc] using h1
        linarith
      exact this.trans (by nlinarith [le_max_right Eb (1 / 4 : ℝ)])
  obtain ⟨f, hf⟩ := refChart'_raw (Is N).P (Is N).AH q s
  obtain ⟨-, hsm, -⟩ := refChart'_props (Is N).P (Is N).AH q hs0 h2
  -- the scalar factor
  set k : E7 → ℝ := fun p ↦ Atil (Is N).P F q.1 s (tProj p) with hk
  have hkS : ContDiff ℝ ∞ k := (contDiff_Atil (Is N).P (hI.L2_eq_L3 N) F q.1 s).comp tProj.contDiff
  have hkJ : JB 3 (ball (0 : E7) 1) k (K * Tn * X) := by
    refine ⟨contDiffOn_of_top hkS.contDiffOn 3, fun j hj p hp ↦ ?_⟩
    have hp1 : ‖p‖ < 1 := by simpa using hp
    have ht : ‖tProj p‖ ≤ R := by
      calc ‖tProj p‖ ≤ ‖(tProj : E7 →L[ℝ] E3)‖ * ‖p‖ := (tProj : E7 →L[ℝ] E3).le_opNorm p
        _ ≤ R * 1 := by gcongr
        _ = R := mul_one _
    have h1 := BulkTorsion.cfb_iter_comp_right (Atil (Is N).P F q.1 s) Set.univ isOpen_univ
      ((contDiff_Atil (Is N).P (hI.L2_eq_L3 N) F q.1 s).contDiffOn) (tProj : E7 →L[ℝ] E3) p (Set.mem_univ _) j
    have h2' := hK (Is N).P (hI.L2_eq_L3 N) (hI.gs_eq N) F q.1 s hs0.le hsE (tProj p) ht j hj
    refine h1.trans ?_
    have hn : ‖(tProj : E7 →L[ℝ] E3)‖ ^ j ≤ Tn := by
      calc ‖(tProj : E7 →L[ℝ] E3)‖ ^ j ≤ (max 1 R) ^ j := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
        _ ≤ (max 1 R) ^ 3 := pow_le_pow_right₀ (le_max_left _ _) hj
    calc ‖iteratedFDeriv ℝ j (Atil (Is N).P F q.1 s) (tProj p)‖ * ‖(tProj : E7 →L[ℝ] E3)‖ ^ j
        ≤ (K * X) * Tn := mul_le_mul h2' hn (by positivity) (by positivity)
      _ = K * Tn * X := by ring
  have hc := c_bound (Is N).P s E hs0.le hsE
  obtain ⟨hT1S, hT1B⟩ := hCT _ hc
  have hprod := Phi1RR2.jb_smulfun (m := 3) (k := k)
    (X := fun p ↦ ContinuousAlternatingMap.wedge (Phi1RR2.lamS (s * (Is N).P.LT / ((Is N).P.L2 * (Is N).P.L3)) 0 p)
      (ContinuousAlternatingMap.wedge (Phi1RR2.lamS (s * (Is N).P.LT / ((Is N).P.L2 * (Is N).P.L3)) 1 p)
        (Phi1RR2.lamS (s * (Is N).P.LT / ((Is N).P.L2 * (Is N).P.L3)) 2 p)))
    (by positivity) hCT0 hkJ ⟨hT1S, hT1B⟩
  have hfun : ∀ p ∈ ball (0 : E7) 1, s⁻¹ ^ 3 • chartReading (refChart' (Is N).P (Is N).AH q s) (aOmX (Is N) F) p =
      k p • ContinuousAlternatingMap.wedge (Phi1RR2.lamS (s * (Is N).P.LT / ((Is N).P.L2 * (Is N).P.L3)) 0 p)
        (ContinuousAlternatingMap.wedge (Phi1RR2.lamS (s * (Is N).P.LT / ((Is N).P.L2 * (Is N).P.L3)) 1 p)
          (Phi1RR2.lamS (s * (Is N).P.LT / ((Is N).P.L2 * (Is N).P.L3)) 2 p)) := by
    intro p hp
    rw [hf]
    have hmd : MDifferentiableAt 𝓘₇ 𝓘₇ (rawChart (Is N).AH q.1 (chartT (Is N).P q.1 s) f) p := by
      rw [← hf]
      exact (hsm.contMDiffAt (isOpen_ball.mem_nhds hp)).mdifferentiableAt (by simp)
    rw [reading_aOm (Is N) F q.1 hs0.ne' f p hmd]
    rfl
  have hJB := hprod.congr isOpen_ball (fun p hp ↦ (hfun p hp).symm)
  refine ⟨hJB.1, ?_⟩
  have := ShellReduceAux7.holder_of_jets (j := 3) (s := ball (0 : E7) 1)
    (f := fun y ↦ s⁻¹ ^ 3 • chartReading (refChart' (Is N).P (Is N).AH q s) (aOmX (Is N) F) y)
    (B := Ls * 2 ^ 3 * (K * Tn * X) * CT) (by positivity) hJB.2
  refine this.trans (le_of_eq ?_)
  congr 1
  push_cast
  ring

end ACoreRR

open Construction Existence Nil AHEndModel Models ShellReduceAux
local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **`aCore_refReading`** (statement of the lemma of `PointRefLeaves.lean`): `φ`-half from `phiProdX_refPhi`, form half from
`ACoreRR.aOm_refOm`. -/
theorem aCore_refReading_proof {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (C A₀ : ℝ), 0 ≤ C ∧ ∀ (N : ℕ) (F : Fam),
      ∃ (φh : TauCeti.RoughForm 𝓘₇ (E3 × (Is N).AH.Y) ℝ 3) (omh : TauCeti.RoughForm 𝓘₇ (E3 × (Is N).AH.Y) ℝ 3),
        (∀ q : CoreCover (Is N).P (Is N).AH, φh q.1 = phiProd (Is N).P (Is N).AH q) ∧
        (∀ q : CoreCover (Is N).P (Is N).AH, omh q.1 =
          (aCore (Is N) F q • w12 (lam (Is N).P (Is N).AH 0 q)
            (w11 (lam (Is N).P (Is N).AH 1 q) (lam (Is N).P (Is N).AH 2 q)) : Alt 3)) ∧
        ∀ (q : CoreCover (Is N).P (Is N).AH) (s : ℝ), 0 < s →
          (Is N).P.gs * (Is N).AH.r q.1.2 ≤ 2 * Scales.rc (Is N).P →
          s ≤ max (Is N).P.gs ((Is N).P.gs * (Is N).AH.r q.1.2) →
          RefReading φh omh (refChart' (Is N).P (Is N).AH q.1 s) s A₀
            (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) 3 := by
  obtain ⟨A₀, hA, hφ⟩ := phiProdX_refPhi hI hY
  obtain ⟨C, hC, hω⟩ := ACoreRR.aOm_refOm hI
  refine ⟨C, A₀, hC, fun N F ↦ ⟨phiProdX (Is N).P (Is N).AH, ACoreRR.aOmX (Is N) F,
    fun q ↦ (phiProd_eq_X _ _ q).symm, fun q ↦ ACoreRR.aOmX_eq (Is N) F q, fun q s hs h1 h2 ↦ ?_⟩⟩
  exact (refReading_iff _ _ _ _ _ _ _).2 ⟨hφ N q.1 s ⟨hs, h1, h2⟩, hω N F q.1 s ⟨hs, h1, h2⟩⟩

end Approx
end EinsteinSmallDiameter
