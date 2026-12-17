import EinsteinSmallDiameter.Construction.AtiyahHitchinXiAux3
import EinsteinSmallDiameter.Construction.AHRicciFlat

open Bundle CovariantDerivative Filter Set TauCeti.Manifold
open scoped Manifold ContDiff Topology
namespace EinsteinSmallDiameter.Construction.AHXiAux4
open EinsteinSmallDiameter.Construction AHEndModel AHXiAux2 AHXiAux3 Existence

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (AH : AtiyahHitchinData)

/-- Leibniz rule for the parallel form `W_i`. -/
theorem W_leibniz (i : Fin 3) {x : AH.Y} {Y Z : Π y : AH.Y, TangentSpace 𝓘₄ y}
    (hY : MDifferentiableAt 𝓘₄ (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘₄) y (Y y)) x)
    (hZ : MDifferentiableAt 𝓘₄ (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘₄) y (Z y)) x)
    (v : TangentSpace 𝓘₄ x) :
    mvfderiv 𝓘₄ (fun y ↦ (AH.W i).val y ![Y y, Z y]) x v =
      (AH.W i).val x ![leviCivitaConnection 𝓘₄ AH.Y Y x v, Z x] +
        (AH.W i).val x ![Y x, leviCivitaConnection 𝓘₄ AH.Y Z x v] := by
  classical
  have hA := (Form4.contMDiff_toMult (AH.W i)).mdifferentiableAt (x := x) (by simp)
  have hs : ∀ k : Fin 2, MDifferentiableAt 𝓘₄ (𝓘(ℝ, E4).prod 𝓘(ℝ, E4))
      (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘₄) y ((![Y, Z] : Fin 2 → Π y : AH.Y, TangentSpace 𝓘₄ y) k y)) x := by
    intro k; fin_cases k
    · exact hY
    · exact hZ
  have h := CovariantDerivative.covariantDerivative_continuousMultilinearMap_apply
    (leviCivitaConnection 𝓘₄ AH.Y) (CovariantDerivative.trivial (I := 𝓘₄) (M := AH.Y) ℝ)
    hA hs v
  have hpar := AHRicciFlat.W_parallel AH i x v
  have e1 : (fun k : Fin 2 => (![Y, Z] : Fin 2 → Π y : AH.Y, TangentSpace 𝓘₄ y) k x) = ![Y x, Z x] := by
    funext k; fin_cases k <;> rfl
  rw [e1] at h
  have h0 : ((CovariantDerivative.continuousMultilinearMap (Fin 2) (leviCivitaConnection 𝓘₄ AH.Y)
      (CovariantDerivative.trivial (I := 𝓘₄) (M := AH.Y) ℝ)) (Form4.toMult (AH.W i).val) x v) ![Y x, Z x] = 0 := by
    have := congrArg (fun L => L ![Y x, Z x]) hpar
    exact this
  rw [h0, zero_add, Fin.sum_univ_two] at h
  have u0 : Function.update ![Y x, Z x] 0 ((leviCivitaConnection 𝓘₄ AH.Y) (![Y, Z] 0) x v) =
      ![(leviCivitaConnection 𝓘₄ AH.Y) Y x v, Z x] := by
    funext k; fin_cases k <;> simp
  have u1 : Function.update ![Y x, Z x] 1 ((leviCivitaConnection 𝓘₄ AH.Y) (![Y, Z] 1) x v) =
      ![Y x, (leviCivitaConnection 𝓘₄ AH.Y) Z x v] := by
    funext k; fin_cases k <;> simp
  rw [u0, u1] at h
  have e2 : (fun y => (AH.W i).val y ![Y y, Z y]) =
      (fun y => (Form4.toMult (AH.W i).val y) fun k => (![Y, Z] : Fin 2 → Π y : AH.Y, TangentSpace 𝓘₄ y) k y) := by
    funext y
    show _ = (AH.W i).val y (fun k => _)
    congr 1; funext k; fin_cases k <;> rfl
  rw [e2]
  simp only [CovariantDerivative.trivial_apply] at h
  exact h

/-- Differentiability of `W_i(Y, Z)`. -/
theorem W_mdiff (i : Fin 3) {x : AH.Y} {Y Z : Π y : AH.Y, TangentSpace 𝓘₄ y}
    (hY : MDifferentiableAt 𝓘₄ (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘₄) y (Y y)) x)
    (hZ : MDifferentiableAt 𝓘₄ (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘₄) y (Z y)) x) :
    MDifferentiableAt 𝓘₄ 𝓘(ℝ) (fun y ↦ (AH.W i).val y ![Y y, Z y]) x := by
  have hs : ∀ k : Fin 2, MDifferentiableAt 𝓘₄ (𝓘(ℝ, E4).prod 𝓘(ℝ, E4))
      (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘₄) y ((![Y, Z] : Fin 2 → Π y : AH.Y, TangentSpace 𝓘₄ y) k y)) x := by
    intro k; fin_cases k
    · exact hY
    · exact hZ
  have := (AH.W i).mdifferentiableAt_apply_vectorField hs
  simpa only [AHRicciFlat.vecfun2] using this

/-- The bilinear form `b y = W_i(·, ·)` as a continuous bilinear map, `b y a c = ⟪I_i a, c⟫`. -/
noncomputable def bW (i : Fin 3) (y : AH.Y) : TangentSpace 𝓘₄ y →L[ℝ] TangentSpace 𝓘₄ y →L[ℝ] ℝ :=
  (innerSL ℝ).comp (AH.I i y)

theorem bW_apply (i : Fin 3) (y : AH.Y) (a c : TangentSpace 𝓘₄ y) :
    bW AH i y a c = (AH.W i).val y ![a, c] := by
  rw [AH.W_eq_inner]
  simp [bW]

variable (j : Fin 3)

/-- `D_q` of the variation field along the curve is `∇_u ξ_j`. -/
theorem Dq_gen (γ : ℝ → AH.Y) (hγ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘₄ 2 γ 0)
    (u : TangentSpace 𝓘₄ (γ 0)) (hvel : curveVelocity 𝓘₄ γ 0 = u) :
    (leviCivitaConnection 𝓘₄ AH.Y).alongCurve (Fv AH j γ 0) (variationField 𝓘₄ (Fv AH j γ)) 0 =
      leviCivitaConnection 𝓘₄ AH.Y (gen AH j) (γ 0) u := by
  have main : ∀ (G : ℝ → AH.Y) (_ : G = γ) (V : ∀ q, TangentSpace 𝓘₄ (G q))
      (_ : ∀ q, V q = gen AH j (γ q)),
      (leviCivitaConnection 𝓘₄ AH.Y).alongCurve G V 0 =
        leviCivitaConnection 𝓘₄ AH.Y (gen AH j) (γ 0) u := by
    intro G hG V hV
    subst hG
    have hV' : V = fun q => gen AH j (G q) := funext hV
    subst hV'
    have hh := hasMFDerivAt_curveVelocity (I := 𝓘₄) (hγ.mdifferentiableAt (by norm_num))
    rw [hvel] at hh
    exact alongCurve_pullback (leviCivitaConnection 𝓘₄ AH.Y) G (gen AH j) hh
      ((xi_smooth' AH j).mdifferentiableAt (by simp) (x := G 0))
  refine main (Fv AH j γ 0) (Fv_zero AH j γ) (variationField 𝓘₄ (Fv AH j γ)) ?_
  intro q
  show curveVelocity 𝓘₄ (fun s => Fv AH j γ s q) 0 = gen AH j (γ q)
  simp only [curveVelocity, curveVelocityWithin, gen, Fv, mfderivWithin_univ]
  rfl

/-- `D_s` of the transported vector along the orbit is `∇_u ξ_j`. -/
theorem Ds_gen (γ : ℝ → AH.Y) (hγ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘₄ 2 γ 0)
    (u : TangentSpace 𝓘₄ (γ 0)) (hvel : curveVelocity 𝓘₄ γ 0 = u) :
    (leviCivitaConnection 𝓘₄ AH.Y).alongCurve (fun s => Fv AH j γ s 0)
      (fun s => curveVelocity 𝓘₄ (Fv AH j γ s) 0) 0 =
      leviCivitaConnection 𝓘₄ AH.Y (gen AH j) (γ 0) u := by
  have : IsManifold 𝓘₄ (minSmoothness ℝ 2) AH.Y := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hswap := alongCurve_curveVelocity_comm (leviCivitaConnection 𝓘₄ AH.Y)
    ((isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero 𝓘₄))
    (f := Fv AH j γ) (u := 0) (v := 0) ((Fv_smooth AH j γ hγ).of_le (by simp))
  rw [← Dq_gen AH j γ hγ u hvel, variationField_def]
  exact hswap.symm

/-- The transported vector `d(rot_s) u` along the orbit of `p`. -/
noncomputable def transp (p : AH.Y) (u : TangentSpace 𝓘₄ p) (s : ℝ) :
    TangentSpace 𝓘₄ (AH.rot (rotSO3 j s) p) :=
  mfderiv 𝓘₄ 𝓘₄ (AH.rot (rotSO3 j s)) p u

/-- A curve through `p` with velocity `u`, with `ContMDiffAt` regularity, as a generalisation device. -/
theorem exists_curve (p : AH.Y) (u : TangentSpace 𝓘₄ p) :
    ∃ γ : ℝ → AH.Y, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘₄ 2 γ 0 ∧ γ 0 = p ∧ curveVelocity 𝓘₄ γ 0 = u := by
  refine ⟨fun q ↦ riemannianExp 𝓘₄ AH.Y p (q • u),
    (contMDiffAt_riemannianExp_smul_zero (I := 𝓘₄) p u).of_le (by simp), by simp,
    curveVelocity_riemannianExp_smul_zero (I := 𝓘₄) p u⟩

theorem Ds_gen_at (p : AH.Y) (u : TangentSpace 𝓘₄ p) :
    (leviCivitaConnection 𝓘₄ AH.Y).alongCurve (fun s => AH.rot (rotSO3 j s) p) (transp AH j p u) 0 =
      leviCivitaConnection 𝓘₄ AH.Y (gen AH j) p u ∧
    DifferentiableAt ℝ (sectionCoord ℝ (F := E4) (fun s => AH.rot (rotSO3 j s) p) (transp AH j p u)
      (AH.rot (rotSO3 j 0) p)) 0 := by
  obtain ⟨γ, hγ, h0, hvel⟩ := exists_curve AH p u
  subst h0
  have hV : transp AH j (γ 0) u = fun s => curveVelocity 𝓘₄ (Fv AH j γ s) 0 := by
    funext s
    rw [curveVel_Fv AH j γ hγ s, hvel]
    rfl
  rw [hV]
  refine ⟨Ds_gen AH j γ hγ u hvel, ?_⟩
  have : IsManifold 𝓘₄ 2 AH.Y := inferInstance
  exact (Fv_smooth AH j γ hγ).differentiableAt_sectionCoord_curveVelocity_snd (f := Fv AH j γ) (u := 0)
    (v := 0) (x := Fv AH j γ 0 0) (FiberBundle.mem_baseSet_trivializationAt E4 (TangentSpace 𝓘₄) _)

theorem W_rot_apply (A : SO3) (k : Fin 3) (p : AH.Y) (u v : TangentSpace 𝓘₄ p) :
    (AH.W k).val (AH.rot A p) ![mfderiv 𝓘₄ 𝓘₄ (AH.rot A) p u, mfderiv 𝓘₄ 𝓘₄ (AH.rot A) p v] =
      ∑ l, (A : Matrix (Fin 3) (Fin 3) ℝ) k l * (AH.W l).val p ![u, v] := by
  have h := congrArg (fun w : TauCeti.SmoothForm 𝓘₄ AH.Y ℝ 2 => w.val p ![u, v]) (AH.W_rot A k)
  have e1 : (TauCeti.SmoothForm.mpullback (AH.rot A) (AH.rot_smooth A) (AH.W k)).val p ![u, v] =
      (AH.W k).val (AH.rot A p) ![mfderiv 𝓘₄ 𝓘₄ (AH.rot A) p u, mfderiv 𝓘₄ 𝓘₄ (AH.rot A) p v] :=
    TauCeti.mpullback_apply_pair (AH.rot A) (AH.W k).val p u v
  rw [e1] at h
  rw [h]
  simp

theorem W_rot_axis0 (s : ℝ) (p : AH.Y) (u v : TangentSpace 𝓘₄ p) :
    (AH.W 1).val (AH.rot (rotSO3 0 s) p)
        ![mfderiv 𝓘₄ 𝓘₄ (AH.rot (rotSO3 0 s)) p u, mfderiv 𝓘₄ 𝓘₄ (AH.rot (rotSO3 0 s)) p v] =
      Real.cos s * (AH.W 1).val p ![u, v] + Real.sin s * (AH.W 2).val p ![u, v] := by
  rw [W_rot_apply, Fin.sum_univ_three]
  have h10 : ((rotSO3 0 s : SO3) : Matrix (Fin 3) (Fin 3) ℝ) 1 0 = 0 := by simp [rotSO3, rotAxis]
  have h11 : ((rotSO3 0 s : SO3) : Matrix (Fin 3) (Fin 3) ℝ) 1 1 = Real.cos s := by simp [rotSO3, rotAxis]
  have h12 : ((rotSO3 0 s : SO3) : Matrix (Fin 3) (Fin 3) ℝ) 1 2 = Real.sin s := by simp [rotSO3, rotAxis]
  rw [h10, h11, h12]
  ring

theorem W_val_congr (i : Fin 3) {x x' : AH.Y} (h : x = x') (a b : E4) :
    (AH.W i).val x ![a, b] = (AH.W i).val x' ![a, b] := by
  subst h; rfl

theorem orbit_mdiff (p : AH.Y) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘₄ (fun s : ℝ => AH.rot (rotSO3 0 s) p) 0 := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘₄ ∞ (fun s : ℝ => AH.rot (rotSO3 0 s) p) := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘₄) ∞ (fun s : ℝ => (s, p)) :=
      contMDiff_id.prodMk contMDiff_const
    have h2 := ContMDiff.comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘₄) (I'' := 𝓘₄)
      (g := fun q : ℝ × AH.Y => AH.rot (rotSO3 0 q.1) q.2) (f := fun s : ℝ => (s, p))
      (AH.rot_gen_smooth 0) h1
    exact h2
  exact (h 0).mdifferentiableAt (by simp)

theorem transp_zero (p : AH.Y) (u : TangentSpace 𝓘₄ p) : transp AH 0 p u 0 = u := by
  have h : AH.rot (rotSO3 0 0) = id := by
    funext y; rw [rotSO3_zero, AH.rot_one]; rfl
  unfold transp
  rw [h]
  exact congrArg (fun L => L u) (mfderiv_id (I := 𝓘₄) (x := p))

theorem xi0_core (p : AH.Y) (u v : TangentSpace 𝓘₄ p) :
    (AH.W 1).val p ![leviCivitaConnection 𝓘₄ AH.Y (gen AH 0) p u, v] +
      (AH.W 1).val p ![u, leviCivitaConnection 𝓘₄ AH.Y (gen AH 0) p v] =
      (AH.W 2).val p ![u, v] := by
  obtain ⟨hu, hud⟩ := Ds_gen_at AH 0 p u
  obtain ⟨hv, hvd⟩ := Ds_gen_at AH 0 p v
  set c : ℝ → AH.Y := fun s => AH.rot (rotSO3 0 s) p with hc
  have hprod := CovariantDerivative.hasDerivWithinAt_apply_alongCurveWithin
    (cov := leviCivitaConnection 𝓘₄ AH.Y) (b := bW AH 1) (γ := c) (s := Set.univ) (t := 0)
    (fun Y Z hY hZ => by
      have := W_mdiff AH 1 hY hZ
      simpa only [bW_apply] using this)
    (fun Y Z hY hZ w => by
      simp only [bW_apply]
      exact W_leibniz AH 1 (x := c 0) hY hZ w)
    (orbit_mdiff AH p).mdifferentiableWithinAt (V := transp AH 0 p u) (W := transp AH 0 p v)
    hud.differentiableWithinAt hvd.differentiableWithinAt
  rw [hasDerivWithinAt_univ] at hprod
  simp only [alongCurveWithin_univ, bW_apply] at hprod
  have hf : (fun r => (AH.W 1).val (c r) ![transp AH 0 p u r, transp AH 0 p v r]) =
      fun r => Real.cos r * (AH.W 1).val p ![u, v] + Real.sin r * (AH.W 2).val p ![u, v] := by
    funext r
    exact W_rot_axis0 AH r p u v
  rw [hf] at hprod
  have hder : HasDerivAt (fun r : ℝ => Real.cos r * (AH.W 1).val p ![u, v] +
      Real.sin r * (AH.W 2).val p ![u, v])
      (-Real.sin 0 * (AH.W 1).val p ![u, v] + Real.cos 0 * (AH.W 2).val p ![u, v]) 0 :=
    ((Real.hasDerivAt_cos 0).mul_const _).add ((Real.hasDerivAt_sin 0).mul_const _)
  have h1 := hprod.unique hder
  have hc0 : c 0 = p := by
    show AH.rot (rotSO3 0 0) p = p
    rw [rotSO3_zero, AH.rot_one]
  rw [hu, hv, transp_zero, transp_zero] at h1
  rw [W_val_congr AH 1 hc0 ((leviCivitaConnection 𝓘₄ AH.Y (gen AH 0) p) u) v,
    W_val_congr AH 1 hc0 u ((leviCivitaConnection 𝓘₄ AH.Y (gen AH 0) p) v)] at h1
  simp only [Real.sin_zero, Real.cos_zero] at h1
  linarith

end EinsteinSmallDiameter.Construction.AHXiAux4
