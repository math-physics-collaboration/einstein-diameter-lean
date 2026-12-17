import EinsteinSmallDiameter.Construction.PrequantumAnalyticAux0
import EinsteinSmallDiameter.Construction.Prequantum
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-!
# Auxiliary facts for `PrequantumAnalytic`: smooth forms on `H°` in the global chart

The charts of the open set `H°` all coincide with `toE6` (restricted), so the coordinate expression of a
smooth 2-form is its value on constant vectors; in particular the coefficients are continuous on
`toE6 '' H°`.
-/

open scoped ContDiff Manifold
open EinsteinSmallDiameter.Nil

namespace EinsteinSmallDiameter.Construction

theorem extChartOpens_const (α β : HcircOpens) :
    extChartAt 𝓘(ℝ, E6) α = extChartAt 𝓘(ℝ, E6) β := rfl

theorem target_opens (α : HcircOpens) :
    (extChartAt 𝓘(ℝ, E6) α).target = toE6 '' Hcirc := by
  ext z
  constructor
  · intro hz
    refine ⟨((extChartAt 𝓘(ℝ, E6) α).symm z).1, ?_, ?_⟩
    · exact ((extChartAt 𝓘(ℝ, E6) α).symm z).2
    · have := (extChartAt 𝓘(ℝ, E6) α).right_inv hz
      rwa [extChartOpens] at this
  · rintro ⟨y, hy, rfl⟩
    have h1 : (⟨y, hy⟩ : HcircOpens) ∈ (extChartAt 𝓘(ℝ, E6) α).source := by
      rw [extChartOpens_const α ⟨y, hy⟩]; exact mem_extChartAt_source _
    have := (extChartAt 𝓘(ℝ, E6) α).map_source h1
    rwa [extChartOpens] at this

theorem inChartAt_opens (φ : TauCeti.RoughForm 𝓘(ℝ, E6) HcircOpens ℝ 2) (α : HcircOpens) {z : E6}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E6) α).target) (v : Fin 2 → E6) :
    φ.inChartAt α z v = φ ((extChartAt 𝓘(ℝ, E6) α).symm z) v := by
  obtain ⟨β, hβ⟩ : ∃ β : HcircOpens, extChartAt 𝓘(ℝ, E6) β β = z :=
    ⟨(extChartAt 𝓘(ℝ, E6) α).symm z, by
      have := (extChartAt 𝓘(ℝ, E6) α).right_inv hz
      rw [extChartOpens_const α _] at this; exact this⟩
  subst hβ
  rw [TauCeti.RoughForm.inChartAt_apply, extChartOpens_const α β]
  have hd : mfderivWithin 𝓘(ℝ, E6) 𝓘(ℝ, E6) (extChartAt 𝓘(ℝ, E6) β).symm (Set.range 𝓘(ℝ, E6))
      (extChartAt 𝓘(ℝ, E6) β β) = ContinuousLinearMap.id ℝ _ := mfderivWithin_range_extChartAt_symm
  rw [hd]
  rfl

open Classical in
/-- Continuity of the coefficients of a smooth form on `H°` in the global chart. -/
theorem smoothForm_continuousOn (φ : TauCeti.SmoothForm 𝓘(ℝ, E6) HcircOpens ℝ 2) (v : Fin 2 → E6) :
    ContinuousOn (fun z : E6 => if h : toE6.symm z ∈ Hcirc then φ.val ⟨toE6.symm z, h⟩ v else 0)
      (toE6 '' Hcirc) := by
  by_cases hne : Nonempty HcircOpens
  swap
  · have : toE6 '' Hcirc = ∅ := by
      ext z; simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro y hy _; exact hne ⟨⟨y, hy⟩⟩
    rw [this]; exact continuousOn_empty _
  obtain ⟨α⟩ := hne
  have h1 := (φ.isSmoothForm.contDiffOn_inChartAt_interior_target α)
  have ht : IsOpen (extChartAt 𝓘(ℝ, E6) α).target := isOpen_extChartAt_target α
  rw [ht.interior_eq] at h1
  have h2 : ContinuousOn (fun z => TauCeti.RoughForm.inChartAt φ.val α z v) (extChartAt 𝓘(ℝ, E6) α).target :=
    (ContinuousAlternatingMap.apply ℝ E6 ℝ v).continuous.comp_continuousOn h1.continuousOn
  rw [← target_opens α]
  refine h2.congr fun z hz => ?_
  show _ = TauCeti.RoughForm.inChartAt φ.val α z v
  rw [inChartAt_opens _ α hz]
  have hz' := hz
  rw [target_opens α] at hz'
  obtain ⟨y, hy, rfl⟩ := hz'
  have hy' : toE6.symm (toE6 y) ∈ Hcirc := by rw [Equiv.symm_apply_apply]; exact hy
  rw [dif_pos hy']
  have e : (⟨toE6.symm (toE6 y), hy'⟩ : HcircOpens) = (extChartAt 𝓘(ℝ, E6) α).symm (toE6 y) := by
    apply Subtype.ext
    have := (extChartAt 𝓘(ℝ, E6) α).right_inv hz
    rw [extChartOpens] at this
    exact toE6.injective (by simpa using this.symm)
  rw [e]

/-- A rough form on `H°` whose value on constant vectors does not depend on the base point has zero
exterior derivative (it is constant in the global chart). -/
theorem mextDeriv_opens_const (φ : TauCeti.RoughForm 𝓘(ℝ, E6) HcircOpens ℝ 2)
    (hφ : ∀ (y y' : HcircOpens) (v : Fin 2 → E6), φ y v = φ y' v) (x : HcircOpens) :
    TauCeti.mextDeriv φ x = 0 := by
  rw [TauCeti.mextDeriv_eq_extDeriv_inChartAt]
  have hev : φ.inChartAt x =ᶠ[nhds (extChartAt 𝓘(ℝ, E6) x x)]
      fun _ => φ.inChartAt x (extChartAt 𝓘(ℝ, E6) x x) := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds (by
      exact (extChartAt 𝓘(ℝ, E6) x).map_source (mem_extChartAt_source x))] with w hw
    ext v
    rw [inChartAt_opens φ x hw, inChartAt_opens φ x (by
      exact (extChartAt 𝓘(ℝ, E6) x).map_source (mem_extChartAt_source x))]
    exact hφ _ _ v
  unfold extDeriv
  rw [hev.fderiv_eq]
  simp
  rw [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply (𝕜 := ℝ)]
  exact map_zero _

end EinsteinSmallDiameter.Construction
