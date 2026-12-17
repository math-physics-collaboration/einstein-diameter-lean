import EinsteinSmallDiameter.AHBuild.Stereo
import EinsteinSmallDiameter.AHBuild.Equivariance
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Lemmas F3, F4, F5: continuity and smoothness of the action (helpers)

The statements are about any map `f` into `AHY` whose underlying point of `E4` is
`stereo (A Sinv(y) Aᵀ)`; the lemmas are obtained with `f = rotY`, `hf := fun _ => rfl`.
-/

open scoped ContDiff Manifold
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel
  EinsteinSmallDiameter.AHClassical TopologicalSpace

namespace EinsteinSmallDiameter.AHBuild.FieldsF3

variable {X : Type*}

/-- `rotE4` unfolded (it is irreducible). -/
theorem rotE4_eq (A : SO3) (y : E4) :
    rotE4 A y = stereo (mmul (mmul (ofSO3 A) (Sinv y)) (mT (ofSO3 A))) := by
  unfold rotE4
  rfl

/-! ### Continuity -/

theorem continuous_mmul' [TopologicalSpace X] {f g : X → M3} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => mmul (f x) (g x)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [mmul]
  refine continuous_finsetSum _ fun k _ => ?_
  exact ((continuous_apply k).comp ((continuous_apply i).comp hf)).mul
    ((continuous_apply j).comp ((continuous_apply k).comp hg))

theorem continuous_mT' [TopologicalSpace X] {f : X → M3} (hf : Continuous f) :
    Continuous (fun x => mT (f x)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (continuous_apply i).comp ((continuous_apply j).comp hf)

theorem continuous_ofSO3 : Continuous ofSO3 := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal)

/-! ### Smoothness -/

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem contDiff_mmul' {f g : X → M3} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => mmul (f x) (g x)) := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
  simp only [mmul]
  refine ContDiff.sum fun k _ => ?_
  exact (contDiff_pi.1 (contDiff_pi.1 hf i) k).mul (contDiff_pi.1 (contDiff_pi.1 hg k) j)

theorem contDiff_mT' {f : X → M3} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun x => mT (f x)) :=
  contDiff_pi.2 fun i => contDiff_pi.2 fun j => contDiff_pi.1 (contDiff_pi.1 hf j) i

/-- At a point `S ∈ S⁴` of `Y`, conjugation by `A ∈ SO(3)` stays in the domain of `stereo`. -/
theorem conj_mtr_ne (A : SO3) {y : E4} (hy : -1 / (3 * Real.sqrt 6) < mdet (Sinv y)) :
    mtr (mmul (mmul (mmul (ofSO3 A) (Sinv y)) (mT (ofSO3 A))) pole) ≠ 1 := by
  have hd : mdet (mmul (mmul (ofSO3 A) (Sinv y)) (mT (ofSO3 A))) ≠ -1 / (3 * Real.sqrt 6) := by
    have h := mdet_cjg (isOrth_ofSO3 A) (Sinv y)
    have h' : mdet (mmul (mmul (ofSO3 A) (Sinv y)) (mT (ofSO3 A))) = mdet (Sinv y) := h
    rw [h']
    exact hy.ne'
  exact (mtr_pole_lt_of_mdet_ne (onS4_conj A (onS4_Sinv y)) hd).ne

theorem contDiffAt_rot {A : X → SO3} (hA : ContDiff ℝ ∞ fun x => ofSO3 (A x)) (p : X × E4)
    (hy : -1 / (3 * Real.sqrt 6) < mdet (Sinv p.2)) :
    ContDiffAt ℝ ∞ (fun q : X × E4 =>
      stereo (mmul (mmul (ofSO3 (A q.1)) (Sinv q.2)) (mT (ofSO3 (A q.1))))) p := by
  have hA' : ContDiff ℝ ∞ fun q : X × E4 => ofSO3 (A q.1) := hA.comp contDiff_fst
  have hS : ContDiff ℝ ∞ fun q : X × E4 => Sinv q.2 := contDiff_Sinv.comp contDiff_snd
  have hin : ContDiff ℝ ∞ fun q : X × E4 =>
      mmul (mmul (ofSO3 (A q.1)) (Sinv q.2)) (mT (ofSO3 (A q.1))) :=
    contDiff_mmul' (contDiff_mmul' hA' hS) (contDiff_mT' hA')
  exact (contDiffAt_stereo (conj_mtr_ne (A p.1) hy)).comp p hin.contDiffAt

theorem contDiffAt_rot_fixed (A : SO3) {y : E4}
    (hy : -1 / (3 * Real.sqrt 6) < mdet (Sinv y)) :
    ContDiffAt ℝ ∞ (fun z : E4 =>
      stereo (mmul (mmul (ofSO3 A) (Sinv z)) (mT (ofSO3 A)))) y := by
  have h := contDiffAt_rot (X := E4) (A := fun _ => A) contDiff_const (y, y) hy
  exact h.comp y (contDiffAt_const.prodMk contDiffAt_id)

/-! ### Continuity of the action on `SO3 × AHY` -/

theorem continuous_rot_aux (f : SO3 × AHY → AHY)
    (hf : ∀ p, toE4 (f p) =
      stereo (mmul (mmul (ofSO3 p.1) (Sinv (toE4 p.2))) (mT (ofSO3 p.1)))) : Continuous f := by
  have hv : Continuous (fun y : AHY => toE4 y) :=
    show Continuous (Subtype.val : ↥Yset → E4) from continuous_subtypeVal
  have hin : Continuous fun p : SO3 × AHY =>
      mmul (mmul (ofSO3 p.1) (Sinv (toE4 p.2))) (mT (ofSO3 p.1)) :=
    continuous_mmul' (continuous_mmul' (continuous_ofSO3.comp continuous_fst)
      (contDiff_Sinv.continuous.comp (hv.comp continuous_snd)))
      (continuous_mT' (continuous_ofSO3.comp continuous_fst))
  have hc : Continuous fun p : SO3 × AHY => toE4 (f p) := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have hy : -1 / (3 * Real.sqrt 6) < mdet (Sinv (toE4 p.2)) := (show ↥Yset from p.2).2
    have := ContinuousAt.comp (g := stereo) (x := p)
      (f := fun p : SO3 × AHY => mmul (mmul (ofSO3 p.1) (Sinv (toE4 p.2))) (mT (ofSO3 p.1)))
      (continuousAt_stereo (conj_mtr_ne p.1 hy)) hin.continuousAt
    simpa only [Function.comp_def, hf] using this
  exact continuous_induced_rng.2 hc

/-! ### Smoothness of the action -/

theorem contMDiff_rot_joint (A : ℝ → SO3) (hA : ContDiff ℝ ∞ fun x => ofSO3 (A x))
    (f : ℝ × AHY → AHY)
    (hf : ∀ p, toE4 (f p) =
      stereo (mmul (mmul (ofSO3 (A p.1)) (Sinv (toE4 p.2))) (mT (ofSO3 (A p.1))))) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E4)) 𝓘(ℝ, E4) ∞ f := by
  refine (TauCeti.ContMDiff.subtypeVal_comp_iff (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E4))
    (I' := 𝓘(ℝ, E4)) (n := ∞) Yset f).1 ?_
  intro p
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E4)) 𝓘(ℝ, E4) ∞ (fun q : ℝ × AHY => toE4 q.2) :=
    (contMDiff_subtypeVal (U := Yset)).comp contMDiff_snd
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E4)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E4)) ∞
      (fun q : ℝ × AHY => (q.1, toE4 q.2)) p :=
    contMDiffAt_fst.prodMk (h1 p)
  have hy : -1 / (3 * Real.sqrt 6) < mdet (Sinv (toE4 p.2)) := (show ↥Yset from p.2).2
  have h3 := (contDiffAt_rot hA (p.1, toE4 p.2) hy).contMDiffAt
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h3
  have e : (Subtype.val ∘ f) = (fun q : ℝ × E4 =>
      stereo (mmul (mmul (ofSO3 (A q.1)) (Sinv q.2)) (mT (ofSO3 (A q.1))))) ∘
      (fun q : ℝ × AHY => (q.1, toE4 q.2)) := funext fun q => hf q
  rw [e]
  exact h3.comp p h2

theorem contMDiff_rot_fixed (A : SO3) (f : AHY → AHY)
    (hf : ∀ y, toE4 (f y) =
      stereo (mmul (mmul (ofSO3 A) (Sinv (toE4 y))) (mT (ofSO3 A)))) :
    ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ f := by
  refine (TauCeti.ContMDiff.subtypeVal_comp_iff (I := 𝓘(ℝ, E4))
    (I' := 𝓘(ℝ, E4)) (n := ∞) Yset f).1 ?_
  intro y
  have h1 : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ (fun q : AHY => toE4 q) :=
    contMDiff_subtypeVal (U := Yset)
  have hy : -1 / (3 * Real.sqrt 6) < mdet (Sinv (toE4 y)) := (show ↥Yset from y).2
  have h3 := (contDiffAt_rot_fixed A hy).contMDiffAt
  have e : (Subtype.val ∘ f) = (fun z : E4 =>
      stereo (mmul (mmul (ofSO3 A) (Sinv z)) (mT (ofSO3 A)))) ∘ (fun q : AHY => toE4 q) :=
    funext fun q => hf q
  rw [e]
  exact h3.comp y (h1 y)

theorem contDiff_ofSO3_rotSO3 (j : Fin 3) : ContDiff ℝ ∞ fun s : ℝ => ofSO3 (rotSO3 j s) := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun k => ?_
  fin_cases j <;> fin_cases i <;> fin_cases k <;> simp [ofSO3, rotSO3, rotAxis] <;>
    first
    | exact contDiff_const
    | exact Real.contDiff_cos
    | exact Real.contDiff_sin
    | exact Real.contDiff_sin.neg

end EinsteinSmallDiameter.AHBuild.FieldsF3
