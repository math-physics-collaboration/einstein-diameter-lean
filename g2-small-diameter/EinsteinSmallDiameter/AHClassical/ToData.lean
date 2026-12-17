import EinsteinSmallDiameter.AHClassical.TransferLeaves
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# From the classical package to the present package: `AtiyahHitchinClassical.toData`

Every field of `Construction.AtiyahHitchinData` is either copied
from the classical package (AH1, the action, `r`, the end map `param` restricted to `{|z|² > 4}`) or
constructed and proved from the named lemmas of `CoeffLeaves.lean` (blocks B, C), `ModelLeaves.lean`
(block D) and `TransferLeaves.lean` (block E).

Constructed fields: `orientation := orient Q`, `W := Wcl Q` (`W_i = selfDualPart (dξ_i^♭)`),
`I i y := Iop (W_i y)`, `R₁ := 4`, `endMap := param`, `c := 1/2`, `C n :=` the larger of the constants of
lemmas D10, D11.
-/

open scoped ContDiff Manifold Topology
open Bundle

namespace EinsteinSmallDiameter.AHClassical

open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel TransferLeaves

local notation "𝓘₄" => 𝓘(ℝ, E4)

namespace AtiyahHitchinClassical

variable (Q : AtiyahHitchinClassical)

theorem four_imp_pi {z : C2} (hz : 4 < sqNorm z) : Real.pi < sqNorm z := lt_trans Real.pi_lt_four hz

/-- The set `{|z|² > π}` is open. -/
theorem isOpen_principal : IsOpen {z : C2 | Real.pi < sqNorm z} :=
  isOpen_lt continuous_const (by unfold sqNorm; fun_prop)

/-- The constant of order `n`: the larger of the constants of lemmas D10 and D11. -/
noncomputable def constC (n : ℕ) : ℝ :=
  max (ModelLeaves.metric_close n).choose (ModelLeaves.triple_close n).choose

theorem W_closed (i : Fin 3) : TauCeti.mextDerivₗ 𝓘₄ 2 (Wcl Q i) = 0 := by
  apply Subtype.ext
  exact eq_of_principal Q _ (0 : TauCeti.SmoothForm 𝓘₄ Q.Y ℝ (2 + 1)).val
    (TauCeti.SmoothForm.isSmoothForm (TauCeti.mextDerivₗ 𝓘₄ 2 (Wcl Q i)))
    (TauCeti.SmoothForm.isSmoothForm 0)
    (fun y hy ↦ by simpa using W_closed_principal Q i hy)

theorem W_wedge (i j : Fin 3) (y : Q.Y) :
    (TauCeti.SmoothForm.wedge (Wcl Q i) (Wcl Q j)).val y =
      (if i = j then (2 : ℝ) else 0) • TauCeti.riemannianVolumeForm (orient Q) y := by
  have h := eq_of_principal Q (TauCeti.SmoothForm.wedge (Wcl Q i) (Wcl Q j)).val
    ((if i = j then (2 : ℝ) else 0) • TauCeti.riemannianVolumeForm (orient Q))
    (TauCeti.SmoothForm.isSmoothForm (TauCeti.SmoothForm.wedge (Wcl Q i) (Wcl Q j)))
    ((TauCeti.isSmoothForm_riemannianVolumeForm (orient Q)).smul _)
    (fun y hy ↦ W_wedge_principal Q i j hy)
  exact congrFun h y

theorem W_rot (A : SO3) (k : Fin 3) :
    TauCeti.SmoothForm.mpullback (Q.rot A) (Q.rot_smooth A) (Wcl Q k) =
      ∑ l, (A : Matrix (Fin 3) (Fin 3) ℝ) k l • Wcl Q l := by
  apply Subtype.ext
  exact eq_of_principal Q _ _
    (TauCeti.SmoothForm.isSmoothForm (TauCeti.SmoothForm.mpullback (Q.rot A) (Q.rot_smooth A) (Wcl Q k)))
    (TauCeti.SmoothForm.isSmoothForm (∑ l, (A : Matrix (Fin 3) (Fin 3) ℝ) k l • Wcl Q l))
    (fun y hy ↦ W_rot_principal Q A k hy)

theorem metric_close (n : ℕ) (z : C2) (hz : 4 < sqNorm z) :
    ‖iteratedFDeriv ℝ n (fun z ↦ pullMetric Q.param z - fun a b ↦ gTN z (basis a) (basis b)) z‖ ≤
      constC n * Real.exp (-(1 / 2) * sqNorm z) := by
  have hev : (fun z ↦ pullMetric Q.param z - fun a b ↦ gTN z (basis a) (basis b)) =ᶠ[𝓝 z]
      (fun z ↦ gTmat z - gTNmat z) := by
    filter_upwards [isOpen_principal.mem_nhds (four_imp_pi hz)] with w hw
    rw [pullMetric_eq Q hw]
    rfl
  rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds]
  refine ((ModelLeaves.metric_close n).choose_spec z hz).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

theorem triple_close (i : Fin 3) (n : ℕ) (z : C2) (hz : 4 < sqNorm z) :
    ‖iteratedFDeriv ℝ n (fun z ↦ pullW (Wcl Q i) Q.param z - fun a b ↦ WTN i z (basis a) (basis b)) z‖ ≤
      constC n * Real.exp (-(1 / 2) * sqNorm z) := by
  have hev : (fun z ↦ pullW (Wcl Q i) Q.param z - fun a b ↦ WTN i z (basis a) (basis b)) =ᶠ[𝓝 z]
      (fun z ↦ WTmat i z - WTNmat i z) := by
    filter_upwards [isOpen_principal.mem_nhds (four_imp_pi hz)] with w hw
    rw [pullW_eq Q hw]
    rfl
  rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds]
  refine ((ModelLeaves.triple_close n).choose_spec i z hz).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

theorem noL2Harmonic' (β : TauCeti.SmoothForm 𝓘₄ Q.Y ℝ 2)
    (hd : TauCeti.mextDerivₗ 𝓘(ℝ, E4) 2 β = 0)
    (hδ : TauCeti.SmoothForm.codifferential (orient Q) (show 1 + 1 + 2 = 4 by norm_num) β = 0)
    (hL2 : letI : IsContinuousRiemannianBundle E4 (fun y : Q.Y ↦ TangentSpace 𝓘(ℝ, E4) y) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E4)) (n := ∞);
      MeasureTheory.Integrable
        (fun y ↦ TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E4) y) 2 (β.val y) (β.val y))
        (TauCeti.riemannianVolume 𝓘(ℝ, E4) Q.Y)) : β = 0 := by
  refine Q.noL2Harmonic β hd ?_ hL2
  unfold orient at hδ
  split_ifs at hδ
  · exact hδ
  · rwa [TauCeti.SmoothForm.codifferential_neg_orientation] at hδ

/-- **The construction.** The present hypothesis package `AtiyahHitchinData` from the classical one. -/
noncomputable def toData : AtiyahHitchinData where
  Y := Q.Y
  orientation := orient Q
  W := Wcl Q
  W_closed := W_closed Q
  W_wedge := W_wedge Q
  I := fun i y ↦ Iop Q ((Wcl Q i).val y)
  W_eq_inner := fun i y u v ↦ Iop_spec Q ((Wcl Q i).val y) u v
  I_quat := I_quat_of_principal Q (fun _ hy ↦ I_quat_principal Q hy)
  rot := Q.rot
  rot_one := Q.rot_one
  rot_mul := Q.rot_mul
  rot_continuous := Q.rot_continuous
  rot_isometry := Q.rot_isometry
  rot_smooth := Q.rot_smooth
  W_rot := W_rot Q
  rot_gen_smooth := Q.rot_gen_smooth
  r := Q.r
  r_continuous := Q.r_continuous
  r_nonneg := Q.r_nonneg
  r_tendsto := Q.r_tendsto
  r_rot := Q.r_rot
  R₁ := 4
  two_lt_R₁ := by norm_num
  endMap := Q.param
  endMap_smooth := Q.param_smooth.mono fun _ hz ↦ four_imp_pi hz
  endMap_localDiffeo := fun x ↦ Q.param_localDiffeo ⟨x.1, four_imp_pi x.2⟩
  r_endMap := fun z hz ↦ Q.r_param z (four_imp_pi hz)
  endMap_surj := fun y hy ↦ by
    obtain ⟨z, hz, rfl⟩ := Q.param_surj y (lt_trans Real.pi_lt_four hy)
    exact ⟨z, by rwa [Q.r_param z hz] at hy, rfl⟩
  endMap_eq_iff := fun z z' hz hz' ↦ Q.param_eq_iff z z' (four_imp_pi hz) (four_imp_pi hz')
  endMap_rot := fun L A hL hi hJ hA z hz ↦ Q.param_rot L A hL hi hJ hA z (four_imp_pi hz)
  C := constC
  c := 1 / 2
  c_pos := by norm_num
  metric_close := fun n z hz ↦ by simpa only [neg_mul] using (metric_close Q n z hz)
  triple_close := fun i n z hz ↦ by simpa only [neg_mul] using (triple_close Q i n z hz)
  noL2Harmonic := noL2Harmonic' Q

end AtiyahHitchinClassical

end EinsteinSmallDiameter.AHClassical
