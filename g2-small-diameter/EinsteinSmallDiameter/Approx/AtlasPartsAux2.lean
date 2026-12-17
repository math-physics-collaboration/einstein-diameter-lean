import EinsteinSmallDiameter.Approx.Verify
import EinsteinSmallDiameter.Approx.AtlasPartsAux

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil Existence.AtlasPartsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Pure algebra of readings. -/
theorem apa_key_alg (D : E7 →L[ℝ] E7) (a0 a1 a2 : Alt 1) (t ρ : ℝ) :
    ρ⁻¹ ^ 3 • (t • (ContinuousAlternatingMap.wedge a0
        (ContinuousAlternatingMap.wedge a1 a2 : Alt 2) : Alt 3)).compContinuousLinearMap D =
      t • (ContinuousAlternatingMap.wedge (ρ⁻¹ • a0.compContinuousLinearMap D)
        (ContinuousAlternatingMap.wedge (ρ⁻¹ • a1.compContinuousLinearMap D)
          (ρ⁻¹ • a2.compContinuousLinearMap D) : Alt 2) : Alt 3) := by
  have hs : ∀ (t : ℝ) (w : Alt 3) (B : E7 →L[ℝ] E7),
      (t • w).compContinuousLinearMap B = t • w.compContinuousLinearMap B := fun t w B => by
    ext v; rfl
  rw [hs, ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
    ← ContinuousAlternatingMap.wedge_compContinuousLinearMap]
  simp only [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right,
    smul_smul]
  congr 1
  ring

section Gen
variable {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] [IsManifold 𝓘₇ ∞ N]

/-- The reading of a smooth form in a smooth chart is `C²` on `ℝ⁷`. -/
theorem apa_reading_cd (Φ : E7 → N) (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) {k : ℕ}
    (u : TauCeti.RoughForm 𝓘₇ N ℝ k) (hu : TauCeti.IsSmoothForm 𝓘₇ ∞ u) :
    ContDiff ℝ 2 (chartReading Φ u) := by
  have hpull : TauCeti.IsSmoothForm 𝓘₇ 2 (TauCeti.mpullback 𝓘₇ 𝓘₇ Φ u) :=
    (hu.of_le (by simp)).mpullback (hΦ.of_le (by simp))
  have hmp : TauCeti.mpullback 𝓘₇ 𝓘₇ Φ u = chartReading Φ u := by
    funext q; ext v; exact TauCeti.mpullback_apply _ _ q v
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have h := hpull.contDiffWithinAt_inChartAt_self z
  rw [hmp] at h
  have : TauCeti.RoughForm.inChartAt (I := 𝓘₇) (M := E7) (F := ℝ) (k := k)
      (chartReading Φ u) z = chartReading Φ u := by
    funext w; exact model_inChartAt_k (chartReading Φ u) z w
  rw [this] at h
  simp at h
  exact contDiffWithinAt_univ.1 h

/-- The reading through `f ∘ Φ` is the reading through `Φ` of the pull-back by `f`, and with the shape
of the pulled-back form it is a wedge product of readings. -/
theorem apa_read_pull (X : SevenManifold) (f : N → X.M) (hf : ContMDiff 𝓘₇ 𝓘₇ ∞ f) (Φ : E7 → N) (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ)
    (κ : TauCeti.RoughForm 𝓘₇ X.M ℝ 3) (chart : E7 → X.M) {b : Set E7} (hb : IsOpen b)
    (hch : ∀ p ∈ b, chart p = f (Φ p)) (c : N → ℝ) (kF : N → Alt 3)
    (hk : ∀ y, atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ f κ) y = c y • kF y)
    (u0 u1 u2 : TauCeti.RoughForm 𝓘₇ N ℝ 1)
    (hshape : ∀ y, kF y = w12 (atPoint u0 y) (w11 (atPoint u1 y) (atPoint u2 y))) (ρ : ℝ) :
    ∀ p ∈ b, ρ⁻¹ ^ 3 • chartReading chart κ p =
      c (Φ p) • (ContinuousAlternatingMap.wedge (ρ⁻¹ • chartReading Φ u0 p)
        (ContinuousAlternatingMap.wedge (ρ⁻¹ • chartReading Φ u1 p) (ρ⁻¹ • chartReading Φ u2 p) :
          Alt 2) : Alt 3) := by
  intro p hp
  have hev : chart =ᶠ[nhds p] f ∘ Φ :=
    Filter.eventually_of_mem (hb.mem_nhds hp) fun y hy => hch y hy
  have h1 : chartReading chart κ p = chartReading (f ∘ Φ) κ p := by
    unfold chartReading
    rw [hev.mfderiv_eq, hev.eq_of_nhds]
    rfl
  have h2 : MDifferentiableAt 𝓘₇ 𝓘₇ f (Φ p) := (hf.mdifferentiable (by simp)) _
  have h3 : MDifferentiableAt 𝓘₇ 𝓘₇ Φ p := (hΦ.mdifferentiable (by simp)) _
  have h4 : chartReading (f ∘ Φ) κ p =
      (atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ f κ) (Φ p)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ p) := by
    unfold chartReading
    rw [mfderiv_comp p h2 h3]
    ext v
    rfl
  rw [h1, h4, hk, hshape]
  unfold w12 w11
  exact apa_key_alg _ _ _ _ _ _

end Gen


/-- Locality of the Hölder norm on an open set. -/
theorem apa_holder_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (α : ℝ≥0)
    {s : Set E7} (hs : IsOpen s) {f g : E7 → F} (h : ∀ p ∈ s, f p = g p) :
    holderENormOn k α s f = holderENormOn k α s g := by
  have hit : ∀ j, ∀ p ∈ s, iteratedFDeriv ℝ j f p = iteratedFDeriv ℝ j g p := fun j p hp =>
    (Filter.EventuallyEq.eq_of_nhds
      (Filter.EventuallyEq.iteratedFDeriv ℝ (Filter.eventually_of_mem (hs.mem_nhds hp)
        fun y hy => h y hy) j))
  unfold holderENormOn
  congr 1
  · refine Finset.sum_congr rfl fun j _ => iSup_congr fun p => iSup_congr fun hp => ?_
    rw [hit j p hp]
  · have : s.domRestrict (iteratedFDeriv ℝ k f) = s.domRestrict (iteratedFDeriv ℝ k g) := by
      funext p; exact hit k p.1 p.2
    rw [this]

theorem apa_holder_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (α : ℝ≥0)
    (s : Set E7) : holderENormOn k α s (fun _ : E7 => (0 : F)) = 0 := by
  unfold holderENormOn
  have h0 : ∀ j, iteratedFDeriv ℝ j (fun _ : E7 => (0 : F)) = 0 := fun j => by
    exact iteratedFDeriv_fun_zero
  simp only [h0, Pi.zero_apply]
  have e : ∀ j : ℕ, ‖(0 : E7 [×j]→L[ℝ] F)‖ₑ = 0 := fun _ => by first | exact enorm_zero | simp | exact enorm_eq_zero.2 rfl | (rw [← ofReal_norm_eq_enorm]; simp)
  simp only [e, ciSup_const, iSup_const, Finset.sum_const_zero, zero_add]
  have hz : s.domRestrict (0 : E7 → E7 [×k]→L[ℝ] F) = (0 : ↥s → E7 [×k]→L[ℝ] F) := rfl
  rw [hz, eHolderNorm_zero]
  simp


section KernelMain

/-- The shape of `k_a`: a wedge of three of the forms `θ`, `eⁱ`. -/
theorem apa_kform_shape (I : ConstructionInput) (a : Fin 7) :
    ∃ u0 u1 u2 : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 1,
      (∀ u ∈ ({u0, u1, u2} : Set (TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 1)),
        u = (thetaCover I.D).val ∨ ∃ i : Fin 6, u = coframeCover I.D i) ∧
      ∀ p, kForm I a p = w12 (atPoint u0 p) (w11 (atPoint u1 p) (atPoint u2 p)) := by
  fin_cases a
  · exact ⟨(thetaCover I.D).val, coframeCover I.D 0, coframeCover I.D 5, by
      intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inr ⟨5, rfl⟩, fun p => rfl⟩
  · exact ⟨(thetaCover I.D).val, coframeCover I.D 1, coframeCover I.D 3, by
      intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨1, rfl⟩
      · exact Or.inr ⟨3, rfl⟩, fun p => rfl⟩
  · exact ⟨(thetaCover I.D).val, coframeCover I.D 2, coframeCover I.D 4, by
      intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨2, rfl⟩
      · exact Or.inr ⟨4, rfl⟩, fun p => rfl⟩
  · exact ⟨coframeCover I.D 0, coframeCover I.D 1, coframeCover I.D 2, by
      intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inr ⟨1, rfl⟩
      · exact Or.inr ⟨2, rfl⟩, fun p => rfl⟩
  · exact ⟨coframeCover I.D 0, coframeCover I.D 3, coframeCover I.D 4, by
      intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inr ⟨3, rfl⟩
      · exact Or.inr ⟨4, rfl⟩, fun p => rfl⟩
  · exact ⟨coframeCover I.D 2, coframeCover I.D 3, coframeCover I.D 5, by
      intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inr ⟨2, rfl⟩
      · exact Or.inr ⟨3, rfl⟩
      · exact Or.inr ⟨5, rfl⟩, fun p => rfl⟩
  · exact ⟨coframeCover I.D 1, coframeCover I.D 4, coframeCover I.D 5, by
      intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inr ⟨1, rfl⟩
      · exact Or.inr ⟨4, rfl⟩
      · exact Or.inr ⟨5, rfl⟩, fun p => rfl⟩


end KernelMain

end Approx
end EinsteinSmallDiameter
