import EinsteinSmallDiameter.Existence.SolvInstL2FormsAux6
open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal
open Bundle TauCeti MeasureTheory Filter Set
set_option warn.classDefReducibility false
namespace EinsteinSmallDiameter
namespace Existence
namespace L2FormsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

/-- Constants below and above a finite family of positive reals. -/
theorem exists_common_bounds {ι : Type*} [Fintype ι] (c C : ι → ℝ) (hc : ∀ i, 0 < c i)
    (hC : ∀ i, 0 < C i) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ i, c₀ ≤ c i ∧ C i ≤ C₀ := by
  refine ⟨(1 + ∑ i, (c i)⁻¹)⁻¹, 1 + ∑ i, C i, ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · have : 0 ≤ ∑ i, (c i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hc i)).le
    positivity
  · have : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => (hC i).le
    linarith
  · have h1 : (c i)⁻¹ ≤ ∑ j, (c j)⁻¹ :=
      Finset.single_le_sum (f := fun j => (c j)⁻¹) (fun j _ => (inv_pos.2 (hc j)).le) (Finset.mem_univ i)
    have h2 : (c i)⁻¹ ≤ 1 + ∑ j, (c j)⁻¹ := by linarith
    calc (1 + ∑ j, (c j)⁻¹)⁻¹ ≤ ((c i)⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 (hc i)) h2
      _ = c i := inv_inv _
  · have h1 : C i ≤ ∑ j, C j :=
      Finset.single_le_sum (f := fun j => C j) (fun j _ => (hC j).le) (Finset.mem_univ i)
    linarith


/-- **Two-sided comparison of the `H⁰` norm and the `g_φ`-`L²` norm on smooth `k`-forms.** -/
theorem l2form_comparison_aux (D : G2Datum) (k : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ k, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      c * ‖smH D.toSevenManifold k 0 w‖ ^ 2 ≤ ∫ z, pairK D w w z ∂Models.normVol D ∧
      ∫ z, pairK D w w z ∂Models.normVol D ≤ C * ‖smH D.toSevenManifold k 0 w‖ ^ 2 := by
  obtain ⟨m, A, hA⟩ := SolvOpsAux.exists_prefSCP (n := 7) (F₁ := FormFibre k)
    (V₁ := FormBundle D.toSevenManifold k) (M := D.M)
  choose α ht hcα using hA
  have hch := fun i => chart_comparison D k A (α := α i) i (ht i) (hcα i)
  choose c C hc hC hcmp using hch
  obtain ⟨c₀, C₀, hc₀, hC₀, hbd⟩ := exists_common_bounds c C hc hC
  obtain ⟨K₁, hK₁⟩ := A.exists_norm_ofMemSobolev_le (formSCP D.toSevenManifold k) 0
  obtain ⟨K₂, hK₂⟩ := (formSCP D.toSevenManifold k).exists_norm_ofMemSobolev_le A 0
  have hK₁p : 0 < |K₁| + 1 := by positivity
  have hK₂p : 0 < |K₂| + 1 := by positivity
  refine ⟨c₀ / (|K₁| + 1) ^ 2, C₀ * (|K₂| + 1) ^ 2, by positivity, by positivity, fun w hw => ?_⟩
  set u : (x : D.M) → FormBundle D.toSevenManifold k x := fun x => w x with hu_def
  have hu : u ∈ SolvOpsAux.SmoothSec 7 (FormFibre k) (FormBundle D.toSevenManifold k) := hw
  have hTF : (formSCP D.toSevenManifold k).MemSobolev 0 (distOf D.toSevenManifold w) :=
    memSobolev_ofSection D.toSevenManifold w hw 0
  have hTA : A.MemSobolev 0 (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace 7) (FormFibre k) u) :=
    ((formSCP D.toSevenManifold k).memSobolev_iff_memSobolev A).1 hTF
  have hsm : smH D.toSevenManifold k 0 w = (formSCP D.toSevenManifold k).ofMemSobolev 0 hTF := by
    unfold smH; rw [dif_pos hTF]
  have hf : ‖(formSCP D.toSevenManifold k).ofMemSobolev 0 hTF‖ ≤ (|K₁| + 1) * ‖A.ofMemSobolev 0 hTA‖ := by
    refine (hK₁ _ hTA hTF).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_abs_self K₁).trans (by linarith)) (norm_nonneg _)
  have ha : ‖A.ofMemSobolev 0 hTA‖ ≤ (|K₂| + 1) * ‖(formSCP D.toSevenManifold k).ofMemSobolev 0 hTF‖ := by
    refine (hK₂ _ hTF hTA).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_abs_self K₂).trans (by linarith)) (norm_nonneg _)
  have hnorm := SolvOpsAux.norm_ofMemSobolev_ofSection_sq' (V₁ := FormBundle D.toSevenManifold k) A α ht hcα hu hTA
  -- decomposition of the integral
  haveI := normVol_isProbability D
  have hq : Continuous (fun x : D.M => innerKφ (D.φ x) (w x) (w x)) :=
    continuous_innerKφ_section D.φ D.smooth D.positive hw hw
  have hint : ∀ i, Integrable (fun z : TauCeti.WithMetric (Assembly.formMetric D) =>
      (A.cutoff i z.ofWithMetric) ^ 2 * innerKφ (D.φ z.ofWithMetric) (w z.ofWithMetric)
        (w z.ofWithMetric)) (Models.normVol D) := fun i => by
    have hc' : Continuous (fun z : TauCeti.WithMetric (Assembly.formMetric D) =>
        (A.cutoff i z.ofWithMetric) ^ 2 * innerKφ (D.φ z.ofWithMetric) (w z.ofWithMetric)
          (w z.ofWithMetric)) :=
      ((((A.cutoff i).contMDiff.continuous).pow 2).mul hq).comp
        (TauCeti.WithMetric.homeomorph (Assembly.formMetric D)).continuous
    exact hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : ∫ z, pairK D w w z ∂Models.normVol D = ∑ i, ∫ z, (A.cutoff i z.ofWithMetric) ^ 2 *
      innerKφ (D.φ z.ofWithMetric) (w z.ofWithMetric) (w z.ofWithMetric) ∂Models.normVol D := by
    rw [← integral_finsetSum _ fun i _ => hint i]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show innerKφ (D.φ z.ofWithMetric) (w z.ofWithMetric) (w z.ofWithMetric) =
      ∑ i, (A.cutoff i z.ofWithMetric) ^ 2 * innerKφ (D.φ z.ofWithMetric) (w z.ofWithMetric)
        (w z.ofWithMetric)
    rw [← Finset.sum_mul, A.sum_sq_cutoff, one_mul]
  have hSnn : ∀ i, 0 ≤ ∫ y, SolvOpsAux.sIntegrandG (V₁ := FormBundle D.toSevenManifold k) A (α i) i u y ∂volume :=
    fun i => integral_nonneg fun y => SolvOpsAux.sIntegrandG_nonneg A (α i) i u y
  set S := ∑ i, ∫ y, SolvOpsAux.sIntegrandG (V₁ := FormBundle D.toSevenManifold k) A (α i) i u y ∂volume with hS
  have hlow : c₀ * S ≤ ∫ z, pairK D w w z ∂Models.normVol D := by
    rw [hsum, hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact le_trans (mul_le_mul_of_nonneg_right (hbd i).1 (hSnn i)) (hcmp i w hw).1
  have hupp : ∫ z, pairK D w w z ∂Models.normVol D ≤ C₀ * S := by
    rw [hsum, hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact le_trans (hcmp i w hw).2 (mul_le_mul_of_nonneg_right (hbd i).2 (hSnn i))
  rw [hsm]
  set a := ‖A.ofMemSobolev 0 hTA‖
  set f := ‖(formSCP D.toSevenManifold k).ofMemSobolev 0 hTF‖
  have hS' : S = a ^ 2 := hnorm.symm
  constructor
  · have h1 : f ^ 2 ≤ (|K₁| + 1) ^ 2 * a ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hf 2
    calc c₀ / (|K₁| + 1) ^ 2 * f ^ 2 = c₀ * (f ^ 2 / (|K₁| + 1) ^ 2) := by ring
      _ ≤ c₀ * a ^ 2 := by
        gcongr
        rw [div_le_iff₀ (by positivity)]; linarith
      _ = c₀ * S := by rw [hS']
      _ ≤ _ := hlow
  · have h1 : a ^ 2 ≤ (|K₂| + 1) ^ 2 * f ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ha 2
    calc ∫ z, pairK D w w z ∂Models.normVol D ≤ C₀ * S := hupp
      _ = C₀ * a ^ 2 := by rw [hS']
      _ ≤ C₀ * ((|K₂| + 1) ^ 2 * f ^ 2) := by gcongr
      _ = _ := by ring

end L2FormsAux
end Existence
end EinsteinSmallDiameter
