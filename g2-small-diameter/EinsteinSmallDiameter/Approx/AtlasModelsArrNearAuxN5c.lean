import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN5n

/-!
# `arrN_theta`, part c: curvature jets along a bulk chart, near AND far from the planes

`n5_FF_jets`: at a chart point `q` (`‖q‖ < 1`, scale `ρ ≤ L_b`, `m̃ρ ≤ 1/4`) with `R < r` and `ρ/64 ≤ r`
(`r = rmin` of the base point), `FF ∘ abxBase ρ u` is smooth at `q` and
`‖Dʲ(FF ∘ abxBase ρ u)(q)‖ ≤ K (m̃ + E/ρ + g_s/ρ²)`, `j ≤ 3`, `E = ε log(1/ε)`.
Far points (`r ≥ L_T/16`): `hiB_FF_jets` on the open set `{L_T/32 < r, ρ/128 < r}` with `R := 64`; near points: `n5_FF_near`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNearN5

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

variable {Is : ℕ → ConstructionInput}

/-- Continuity of `q ↦ rmin` of the base point of a bulk chart. -/
theorem n5_rmin_cont (P : Params) (ρ : ℝ) (u : E6) :
    Continuous fun q : E7 => rmin P.L2 P.L3 P.LT (toE6.symm (abxBase P ρ u q)) :=
  (continuous_rmin P.L2_pos P.L3_pos P.LT_pos).comp
    (continuous_toE6_symm.comp (abx_base_contDiff P ρ u).continuous)

set_option maxHeartbeats 800000 in
/-- **Curvature jets along a bulk chart, at near and far points** (module docstring). -/
theorem n5_FF_jets (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (K : ℝ) (N₀ : ℕ), 0 ≤ K ∧ ∀ N : ℕ, N₀ ≤ N → ∀ ρ : ℝ, 0 < ρ → Scales.mt (Is N).P * ρ ≤ 1 / 4 →
      ρ ≤ Scales.Lb (Is N).P → ∀ (u : E6) (q : E7), ‖q‖ < 1 →
      (Is N).P.R < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (toE6.symm (abxBase (Is N).P ρ u q)) →
      ρ / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (toE6.symm (abxBase (Is N).P ρ u q)) →
      ContDiffAt ℝ ∞ (fun q => FF (Is N) (abxBase (Is N).P ρ u q)) q ∧
      ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun q => FF (Is N) (abxBase (Is N).P ρ u q)) q‖ ≤
        K * (Scales.mt (Is N).P + Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) / ρ +
          (Is N).P.gs / ρ ^ 2) := by
  obtain ⟨Kf, Nf, hKf, hf⟩ := hiB_FF_jets hI hF
  obtain ⟨Kn, Nn, hKn, hn⟩ := n5_FF_near hI hF
  obtain ⟨Ne, hε⟩ := bt_eps_small hI 1 one_pos
  refine ⟨Kf * 64 ^ 3 * 128 + Kn, max (max ⌈Nf⌉₊ Nn) ⌈Ne⌉₊, by positivity,
    fun N hN ρ hρ hmρ hρL u q hq hR hρr => ?_⟩
  have hNf : Nf ≤ (N : ℝ) := by
    have h1 := Nat.le_ceil Nf
    have h2 : (⌈Nf⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show ⌈Nf⌉₊ ≤ N by omega)
    linarith
  have hNn : Nn ≤ N := by omega
  have hNe : Ne ≤ (N : ℝ) := by
    have h1 := Nat.le_ceil Ne
    have h2 : (⌈Ne⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show ⌈Ne⌉₊ ≤ N by omega)
    linarith
  obtain ⟨hε0, hε3, hE1⟩ := hε N hNe
  set P := (Is N).P with hP
  set E := Scales.ε P * Real.log (1 / Scales.ε P) with hE
  set m := Scales.mt P with hm
  have hm0 : 0 ≤ m := abx_mt_nonneg P
  have hE0 : 0 ≤ E := by
    refine mul_nonneg hε0.le (Real.log_nonneg ?_)
    rw [le_div_iff₀ hε0]; linarith
  have hgs := P.gs_pos
  have hLT := P.LT_pos
  set f : E7 → Alt 2 := fun q => FF (Is N) (abxBase P ρ u q) with hfdef
  set r : E7 → ℝ := fun q => rmin P.L2 P.L3 P.LT (toE6.symm (abxBase P ρ u q)) with hrdef
  have hrc : Continuous r := n5_rmin_cont P ρ u
  have hsm : ContDiffAt ℝ ∞ f q := by
    have hpos : abxBase P ρ u q ∈ posSet P := by
      show 0 < rmin _ _ _ (toE6.symm (abxBase P ρ u q))
      exact lt_trans P.R_pos hR
    exact (FF_smooth (Is N) (hF N) (hI.L2_eq_L3 N) _ hpos).comp q (abx_base_contDiff P ρ u).contDiffAt
  refine ⟨hsm, fun j hj => ?_⟩
  have hB0 : 0 ≤ m + E / ρ + P.gs / ρ ^ 2 := by positivity
  by_cases hfar : P.LT / 16 ≤ r q
  · -- far point
    set U : Set E7 := {q' | ‖q'‖ < 1} ∩ ({q' | P.LT / 32 < r q'} ∩ {q' | ρ / 128 < r q'}) with hU
    have hUo : IsOpen U :=
      (isOpen_lt continuous_norm continuous_const).inter
        ((isOpen_lt continuous_const hrc).inter (isOpen_lt continuous_const hrc))
    have hqU : q ∈ U := ⟨hq, by show P.LT / 32 < r q; linarith, by show ρ / 128 < r q; linarith⟩
    obtain ⟨-, hjet⟩ := hf N hNf ρ hρ (by linarith) 64 (by norm_num) u hUo
      (fun q' hq' => hq'.1.le) (fun q' hq' => by have : P.LT / 32 < r q' := hq'.2.1; show P.LT / 64 ≤ r q'; linarith)
      (fun q' hq' => by
        have h1 : ρ / 128 < r q' := hq'.2.2
        show ρ / (2 * 64) ≤ min (r q') (Scales.Lb P)
        refine le_min (by show ρ / (2 * 64) ≤ r q'; linarith) ?_
        linarith)
    refine (hjet q hqU j hj).trans ?_
    have e : Kf * 64 ^ 3 * (m + E * (2 * 64 / ρ)) = Kf * 64 ^ 3 * 128 * (m + E / ρ) - Kf * 64 ^ 3 * 127 * m := by
      field_simp; ring
    rw [e]
    have h1 : 0 ≤ Kf * 64 ^ 3 * 127 * m := by positivity
    have h2 : Kf * 64 ^ 3 * 128 * (m + E / ρ) ≤ Kf * 64 ^ 3 * 128 * (m + E / ρ + P.gs / ρ ^ 2) := by
      have : 0 ≤ P.gs / ρ ^ 2 := by positivity
      have : 0 ≤ Kf * 64 ^ 3 * 128 := by positivity
      nlinarith
    have h3 : 0 ≤ Kn * (m + E / ρ + P.gs / ρ ^ 2) := by positivity
    nlinarith
  · -- near point
    push_neg at hfar
    have h := hn N hNn ρ hρ hmρ u q hq hR hρr hfar j hj
    refine h.trans ?_
    have h1 : Kn * (m + P.gs / ρ ^ 2) ≤ Kn * (m + E / ρ + P.gs / ρ ^ 2) := by
      have : 0 ≤ E / ρ := by positivity
      nlinarith
    have h2 : 0 ≤ Kf * 64 ^ 3 * 128 * (m + E / ρ + P.gs / ρ ^ 2) := by positivity
    nlinarith

end ArrNearN5
end Approx
end EinsteinSmallDiameter
