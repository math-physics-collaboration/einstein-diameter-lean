import EinsteinSmallDiameter.Approx.AtlasModelsTransArrCorAuxA3

/-! Helpers for `AtlasModelsTransArrCor.lean`: K1 `tra_compat_gen`. -/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

variable {Is : ℕ → ConstructionInput}

theorem traC_rad (m : FlatModel) {R : ℝ} (hR : 1 ≤ R) {v : E7} (hv : v ∈ m.Adm R) :
    1 / (2 * R) ≤ m.rad v ∧ m.rad v ≤ 1 := by
  have h1 := hv.2
  have hR0 : 0 < R := by linarith
  refine ⟨le_min ?_ ?_, min_le_left _ _⟩
  · rw [div_le_one (by positivity)]; linarith
  · have e : 1 / (2 * R) = (1 / R) / 2 := by field_simp
    rw [e]; linarith

theorem traC_aff_coord0 (P : Params) (s : ℝ) (ξ : E7) (g : AllowedMap) (ε : Fin 7 → Bool) (hg : g.A = signIso ε)
    (κ : ℝ) (v w x : E7) :
    E7.coord 0 (traAff P s ξ g κ v w x) = E7.coord 0 (g.toFun x) + κ := by
  rw [traA_aff_eq P s ξ g ε hg κ v w x]
  simp [trh_B_coord, hg, GroupAux.coord_signIso]

theorem traC_aff_vv (P : Params) (s : ℝ) (ξ : E7) (g : AllowedMap) (ε : Fin 7 → Bool) (hg : g.A = signIso ε)
    (κ : ℝ) (v : E7) : traAff P s ξ g κ v (g.toFun v) v = g.toFun v + κ • E7.e 0 := by
  rw [traA_aff_eq P s ξ g ε hg κ v (g.toFun v) v, sub_self, map_zero, traA_B_self]
  simp

set_option maxHeartbeats 1600000 in
/-- **K1** `tra_compat_gen` (statement identical to `arr_compat'`). -/
theorem tra_compat_gen (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Ca : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      Ca * traE hI Sf k p₀ Rm ≤ 1 →
      ∀ E : ℝ, Ca * traE hI Sf k p₀ Rm ≤ E →
        ChartCompat (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) (arrM hI Sf k p₀ fr) Rm E := by
  obtain ⟨N₁, Kθ, hK, Htr⟩ := arr_transition hI hF Yc hY C K Kt Cp
  obtain ⟨N₂, htail⟩ := tra_tail' hI 32
  refine ⟨max N₁ N₂, 200 + 200 * Kθ, ?_⟩
  intro Sf hT k p₀ fr Rm hAH hCa E hE v hv w hw p hp
  have hT1 : TailHyp C K Kt Cp N₁ Sf := ⟨hT.1, hT.2.1, hT.2.2.1, (le_max_left _ _).trans hT.2.2.2⟩
  have hN2 : N₂ ≤ Sf.N₀ := (le_max_right _ _).trans hT.2.2.2
  obtain ⟨hXi, hX2, hX3⟩ := htail Sf hN2 k p₀ fr Rm hAH
  have hR2 : 2 ≤ Rm := hAH.2.1
  set P := (Is (k + Sf.N₀)).P with hP
  set s := hiS hI Sf k p₀ with hsdef
  set m := arrM hI Sf k p₀ fr with hmdef
  set tE := traE hI Sf k p₀ Rm with htE
  set Hp := hiErr Sf k with hHp
  set Lb := Scales.Lb P with hLb
  have hs0 : 0 < s := (hi_scale hI Sf k p₀).pos
  have hgs0 : 0 < P.gs := P.gs_pos
  have hHp0 : 0 ≤ Hp := hiErr_nonneg Sf k
  have hR0 : 0 < Rm := by linarith
  have hmt : 0 ≤ Scales.mt P := abx_mt_nonneg P
  have hLb0 : 0 ≤ Lb := by
    rw [hLb]; unfold Scales.Lb; exact Real.sqrt_nonneg _
  have htE0 : 0 ≤ tE := tra_traE_nonneg hI Sf k p₀ Rm
  have htEdef : tE = Hp + P.gs * Rm ^ 2 / s := rfl
  have hgR : P.gs * Rm ^ 2 / s ≤ tE := by
    rw [htEdef]; linarith
  have hCa0 : 0 ≤ Kθ := hK
  set Ca := 200 + 200 * Kθ with hCadef
  have hCa1 : 200 ≤ Ca := by rw [hCadef]; linarith
  have htE1 : tE ≤ 1 / Ca := by rw [le_div_iff₀ (by linarith)]; linarith
  have htEE : tE ≤ E := by nlinarith
  have hHpt : Hp ≤ tE := by rw [htEdef]; have : 0 ≤ P.gs * Rm ^ 2 / s := by positivity
                            linarith
  -- g/s smallness
  have hgs_s : P.gs / s ≤ tE / 4 := by
    have h1 : P.gs / s * Rm ^ 2 ≤ tE := by
      have : P.gs / s * Rm ^ 2 = P.gs * Rm ^ 2 / s := by ring
      rw [this]; exact hgR
    have h2 : P.gs / s * 4 ≤ P.gs / s * Rm ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  -- scale facts
  set Xt := Scales.mt P * (2 * Lb + s * (Rm + 2)) * (Rm + 2) with hXt
  have hXt0 : 0 ≤ Xt := by rw [hXt]; positivity
  have hX2' : 32 * Xt ≤ Hp := by
    have : 32 * Scales.mt P * (2 * Lb + s * (Rm + 2)) * (Rm + 2) = 32 * Xt := by rw [hXt]; ring
    rw [← this]; exact hX2
  have hX3' : Hp ≤ 1 / (32 * Rm) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [(le_div_iff₀ hR0).1 hX3]
  have hrv := traC_rad m (by linarith : (1:ℝ) ≤ Rm) hv
  have hrw := traC_rad m (by linarith : (1:ℝ) ≤ Rm) hw
  have hv0 : 0 < m.rad v := lt_of_lt_of_le (by positivity) hrv.1
  have hw0 : 0 < m.rad w := lt_of_lt_of_le (by positivity) hrw.1
  have hvR : ‖v‖ ≤ Rm := hv.1
  have hwR : ‖w‖ ≤ Rm := hw.1
  set rv := m.rad v with hrvdef
  set rw' := m.rad w with hrwdef
  set r := min rv rw' / 4 with hr
  have hr0 : 0 < r := div_pos (lt_min hv0 hw0) (by norm_num)
  have hrv4 : r ≤ rv / 4 := by have := min_le_left rv rw'; rw [hr]; linarith
  have hrw4 : r ≤ rw' / 4 := by have := min_le_right rv rw'; rw [hr]; linarith
  have hr1 : r ≤ 1 := by linarith [hrv.2]
  have hp1 : ‖p - v‖ < rv / 2 := by have := hp.1; rwa [mem_ball_iff_norm] at this
  have hp2 : ‖p - w‖ < rw' / 2 := by have := hp.2; rwa [mem_ball_iff_norm] at this
  have hxv : ∀ x ∈ ball p r, ‖x - v‖ ≤ 3 / 4 * rv := by
    intro x hx
    rw [mem_ball_iff_norm] at hx
    have := norm_sub_le_norm_sub_add_norm_sub x p v
    linarith
  have hxw : ∀ x ∈ ball p r, ‖x - w‖ ≤ 3 / 4 * rw' := by
    intro x hx
    rw [mem_ball_iff_norm] at hx
    have := norm_sub_le_norm_sub_add_norm_sub x p w
    linarith
  have hxR : ∀ x ∈ ball p r, ‖x‖ ≤ Rm + 1 := by
    intro x hx
    have h1 := hxv x hx
    have h2 : ‖x‖ ≤ ‖x - v‖ + ‖v‖ := by
      have := norm_add_le (x - v) v
      simpa using this
    linarith [hrv.2]
  -- the identity as an allowed map
  obtain ⟨g, -, hgA, hgb⟩ := arrAllowed_transl P fr s 0 (zero_mem _)
  have hg : g.A = signIso (fun _ => false) := by
    rw [hgA]; ext x; rw [k1_signIso_false]; rfl
  have hgfun : ∀ x, g.toFun x = x := fun x => by simp [AllowedMap.toFun, hgA, hgb]
  have hh : ∀ z : E7, ((1 : Pihat).1 : Equiv.Perm H) (arrPt P fr s z) = arrPt P fr s (g.toFun z) := by
    intro z; rw [hgfun]; simp
  have hA0 : ∀ ζ : E7, E7.coord 0 (g.A ζ) = (((wPihat (1 : Pihat) : ℤˣ) : ℤ) : ℝ) * E7.coord 0 ζ := by
    intro ζ; rw [hgA]; simp
  have hid : g.A.toContinuousLinearEquiv.toContinuousLinearMap = ContinuousLinearMap.id ℝ E7 := by
    ext x; rw [hgA]; rfl
  -- deviation bounds
  have hdev : ∀ x ∈ ball p r, ‖traAff P s (arrXi fr s) g 0 v w x - x‖ ≤ 32 * Xt := by
    intro x hx
    have h1 := (traA_aff_dev P s hs0.le (arrXi fr s) g (fun _ => false) hg 0 v w (2 * Lb / s) (by
      intro i; exact hXi i)).1 x
    rw [hgfun, zero_smul, add_zero] at h1
    refine h1.trans ?_
    have := traC_dev_arith (Scales.mt P) s Lb Rm ‖v‖ ‖w‖ ‖x - v‖ ‖x‖ hmt hs0 hLb0 hR2 (norm_nonneg _) hvR
      (norm_nonneg _) hwR (norm_nonneg _) (by linarith [hxv x hx, hrv.2]) (norm_nonneg _) (hxR x hx)
    simpa [hXt, mul_assoc] using this
  have hLdev : ‖traAffL P s (arrXi fr s) g v w - ContinuousLinearMap.id ℝ E7‖ ≤ 8 * Xt := by
    have h1 := (traA_aff_dev P s hs0.le (arrXi fr s) g (fun _ => false) hg 0 v w (2 * Lb / s) (by
      intro i; exact hXi i)).2
    rw [hid] at h1
    refine h1.trans ?_
    have := traC_L_arith (Scales.mt P) s Lb Rm ‖v‖ ‖w‖ hmt hs0 hLb0 hR2 (norm_nonneg _) hvR (norm_nonneg _) hwR
    simpa [hXt, mul_assoc] using this
  have hXtH : Xt ≤ Hp / 32 := by linarith
  have hq : 1 / (2 * Rm) ≤ rw' := hrw.1
  have hHq : Hp ≤ 1 / (2 * Rm) / 16 := by
    have : 1 / (2 * Rm) / 16 = 1 / (32 * Rm) := by field_simp; ring
    rw [this]; exact hX3'
  have hdevq : 32 * Xt ≤ rw' / 16 := by linarith
  have hLn : ‖traAffL P s (arrXi fr s) g v w‖ ≤ 2 := by
    have : ‖traAffL P s (arrXi fr s) g v w‖ ≤
        ‖traAffL P s (arrXi fr s) g v w - ContinuousLinearMap.id ℝ E7‖ + ‖ContinuousLinearMap.id ℝ E7‖ := by
      have := norm_add_le (traAffL P s (arrXi fr s) g v w - ContinuousLinearMap.id ℝ E7)
        (ContinuousLinearMap.id ℝ E7)
      simpa using this
    have h2 : ‖ContinuousLinearMap.id ℝ E7‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have : Hp ≤ 1 / 16 := by
      have h3 : 1 / (2 * Rm) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    linarith
  have hUv : ∀ x ∈ ball p r, x - v ∈ ball (0 : E7) (13 / 10 * rv) := by
    intro x hx
    rw [mem_ball_zero_iff]
    linarith [hxv x hx]
  have hUw : ∀ x ∈ ball p r, traAff P s (arrXi fr s) g 0 v w x - w ∈ ball (0 : E7) (13 / 10 * rw') := by
    intro x hx
    rw [mem_ball_zero_iff]
    have h1 := hdev x hx
    have h2 := hxw x hx
    have h3 := norm_sub_le_norm_sub_add_norm_sub (traAff P s (arrXi fr s) g 0 v w x) x w
    linarith
  obtain ⟨τ, hτc, hid', hoff, hcirc, hder⟩ := Htr Sf hT1 k p₀ fr Rm hAH v hv w hw 1 g hh hA0 0 (ball p r)
    isOpen_ball (convex_ball _ _) hUv hUw p (mem_ball_self hr0) (E7.coord 0 p)
  -- order 0 at p
  have hℓ0 : E7.coord 0 (traAff P s (arrXi fr s) g 0 v w p) = E7.coord 0 p := by
    rw [traC_aff_coord0 P s _ g _ hg, hgfun]; ring
  have ha : ‖τ p - traAff P s (arrXi fr s) g 0 v w p‖ ≤ Real.pi * P.gs / s := by
    rw [k1_norm_of_coord0]
    · have : E7.coord 0 (τ p - traAff P s (arrXi fr s) g 0 v w p) = E7.coord 0 (τ p) - E7.coord 0 p := by
        rw [map_sub, hℓ0]
      rw [this]
      exact hcirc
    · intro i hi
      rw [map_sub, hoff p i hi, sub_self]
  have hpg : Real.pi * P.gs / s ≤ 4 * (P.gs / s) := by
    have : Real.pi * P.gs / s = Real.pi * (P.gs / s) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right Real.pi_le_four (by positivity)
  have hgsq : P.gs / s * (128 * Rm) ≤ 1 := by
    have h1 : P.gs / s * Rm ^ 2 ≤ tE := by
      have : P.gs / s * Rm ^ 2 = P.gs * Rm ^ 2 / s := by ring
      rw [this]; exact hgR
    have h2 : P.gs / s * (128 * Rm) ≤ P.gs / s * (64 * Rm ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h3 : tE * 64 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right htE1 (by norm_num : (0:ℝ) ≤ 64)
      have h4 : 1 / Ca * 64 ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one (by linarith)]; linarith
      linarith
    nlinarith
  have haq : Real.pi * P.gs / s ≤ rw' / 16 := by
    have h1 : 4 * (P.gs / s) ≤ 1 / (32 * Rm) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have : 1 / (32 * Rm) = 1 / (2 * Rm) / 16 := by field_simp; ring
    linarith
  have hat : Real.pi * P.gs / s ≤ tE := by linarith
  have hder' : ∀ x ∈ ball p r, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (fun x => τ x -
      traAff P s (arrXi fr s) g 0 v w x) x‖ ≤ 9 * (Kθ * tE) := by
    intro x hx j hj1 hj2
    refine (hder x hx j hj1 hj2).trans ?_
    have h1 : 1 + ‖traAffL P s (arrXi fr s) g v w‖ ≤ 3 := by linarith
    have h2 : (1 + ‖traAffL P s (arrXi fr s) g v w‖) ^ 2 ≤ 9 := by nlinarith [norm_nonneg (traAffL P s (arrXi fr s) g v w)]
    exact mul_le_mul_of_nonneg_right h2 (mul_nonneg hK htE0)
  have hKt : 0 ≤ Kθ * tE := mul_nonneg hK htE0
  have hjets := k1_jets (ball p r) isOpen_ball (convex_ball _ _) τ (traAff P s (arrXi fr s) g 0 v w)
    (traAffL P s (arrXi fr s) g v w) (tra_aff_contDiff _ _ _ _ _ _ _) (tra_aff_hasFDerivAt _ _ _ _ _ _ _)
    hτc p (mem_ball_self hr0) r (Real.pi * P.gs / s) (9 * (Kθ * tE)) tE tE ((2 + 9 * Kθ) * tE)
    (fun x hx => by have := mem_ball_iff_norm.1 hx; linarith) (by positivity)
    hder' ha (fun x hx => (hdev x hx).trans (by linarith)) (by linarith)
    (by nlinarith [mul_nonneg hKt (sub_nonneg.2 hr1)]) (by nlinarith) (by nlinarith)
  obtain ⟨hGx, hJ⟩ := hjets
  have hτw : ∀ x ∈ ball p r, ‖τ x - w‖ ≤ 13 / 10 * rw' := by
    intro x hx
    have h1 := hGx x hx
    have h2 := hdev x hx
    have h3 := hxw x hx
    have h6 := norm_sub_le_norm_sub_add_norm_sub (τ x) (traAff P s (arrXi fr s) g 0 v w x) w
    have h7 := norm_sub_le_norm_sub_add_norm_sub (traAff P s (arrXi fr s) g 0 v w x) x w
    have ht3 : 9 * (Kθ * tE) * r ≤ rw' / 16 := by
      have h4 : Kθ * tE ≤ 1 / 200 := by
        have : Kθ * tE ≤ Kθ * (1 / Ca) := mul_le_mul_of_nonneg_left htE1 hK
        have h5 : Kθ * (1 / Ca) ≤ 1 / 200 := by
          rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
        linarith
      have h5 : 9 * (Kθ * tE) * r ≤ 9 * (1 / 200) * (rw' / 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h4 (by norm_num)) hrw4 hr0.le (by norm_num)
      nlinarith
    nlinarith
  refine ⟨τ, ?_, ?_, hτc⟩
  · intro x hx
    show arrPsi (Is (k + Sf.N₀)) p₀ fr s m Rm w (τ x) = arrPsi (Is (k + Sf.N₀)) p₀ fr s m Rm v x
    rw [tra_psi_eq _ _ _ _ _ _ hw hw0 (hτw x hx),
      tra_psi_eq _ _ _ _ _ _ hv hv0 ((hxv x hx).trans (by linarith)), hid' x hx]
    exact bulkMap_invariant _ 1 _
  · refine (ShellReduceAux7.holder_of_jets (j := 2) (B := (2 + 9 * Kθ) * tE) (by positivity)
      (fun i hi x hx => hJ i hi x hx)).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have : ((2 : ℕ) : ℝ) + 3 = 5 := by norm_num
    rw [this]
    nlinarith [mul_nonneg hK htE0]

end Approx
end EinsteinSmallDiameter
