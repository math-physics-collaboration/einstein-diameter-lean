import EinsteinSmallDiameter.AHClassical.ToDataDefs
import EinsteinSmallDiameter.AHClassical.ModelLeaves
import EinsteinSmallDiameter.AHClassical.TransferEaAux4
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-!
# Lemma E12 (`W_rot_principal`)

`(rot A)^* W_k = ∑_l A_kl W_l` at principal points `y = param z`. With a lift `L` of `A` (D8),
`rot A ∘ param = param ∘ L` near `z` (`param_rot`), so `d(rot A) (d param_z v) = d param_{Lz} (L v)`;
the bilinear form of E8 (`W_i(param z)(d param_z v, d param_z w) = W̃_i(z)(v, w)`) and D7 give the identity on
vectors `d param_z v`, which exhaust `T_y Y` (`param` is a local diffeomorphism). Lemma E8 is taken as a
hypothesis (sibling lemma of the same file).
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter.AHClassical.TransferE12Aux1

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-! ### Bilinearity of the explicit triple -/

open TransferEaAux4 in
lemma omegaT_add_left (l : Fin 3) (z u v w : C2) :
    omegaT l z (u + v) w = omegaT l z u w + omegaT l z v w := by
  fin_cases l <;> simp [omegaT, wedge11, dtF_add, sigma1_add, sigma2_add, sigma3_add] <;> ring

open TransferEaAux4 in
lemma omegaT_add_right (l : Fin 3) (z u v w : C2) :
    omegaT l z u (v + w) = omegaT l z u v + omegaT l z u w := by
  fin_cases l <;> simp [omegaT, wedge11, dtF_add, sigma1_add, sigma2_add, sigma3_add] <;> ring

open TransferEaAux4 in
lemma omegaT_smul_left (l : Fin 3) (z : C2) (r : ℝ) (v w : C2) :
    omegaT l z (r • v) w = r * omegaT l z v w := by
  fin_cases l <;> simp [omegaT, wedge11, dtF_smul, sigma1_smul, sigma2_smul, sigma3_smul] <;> ring

open TransferEaAux4 in
lemma omegaT_smul_right (l : Fin 3) (z : C2) (r : ℝ) (v w : C2) :
    omegaT l z v (r • w) = r * omegaT l z v w := by
  fin_cases l <;> simp [omegaT, wedge11, dtF_smul, sigma1_smul, sigma2_smul, sigma3_smul] <;> ring

lemma WT_add_left (j : Fin 3) (z u v w : C2) : WT j z (u + v) w = WT j z u w + WT j z v w := by
  simp only [WT, omegaT_add_left, mul_add, Finset.sum_add_distrib]

lemma WT_add_right (j : Fin 3) (z u v w : C2) : WT j z u (v + w) = WT j z u v + WT j z u w := by
  simp only [WT, omegaT_add_right, mul_add, Finset.sum_add_distrib]

lemma WT_smul_left (j : Fin 3) (z : C2) (r : ℝ) (v w : C2) : WT j z (r • v) w = r * WT j z v w := by
  simp only [WT, omegaT_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

lemma WT_smul_right (j : Fin 3) (z : C2) (r : ℝ) (v w : C2) : WT j z v (r • w) = r * WT j z v w := by
  simp only [WT, omegaT_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-! ### Bilinearity of an alternating 2-form -/

section Alt

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma alt_add_left (β : V [⋀^Fin 2]→L[ℝ] ℝ) (a b c : V) : β ![a + b, c] = β ![a, c] + β ![b, c] := by
  have h := β.map_update_add ![a, c] 0 a b
  have e1 : Function.update ![a, c] 0 (a + b) = ![a + b, c] := by funext i; fin_cases i <;> simp
  have e2 : Function.update ![a, c] 0 a = ![a, c] := by funext i; fin_cases i <;> simp
  have e3 : Function.update ![a, c] 0 b = ![b, c] := by funext i; fin_cases i <;> simp
  rwa [e1, e2, e3] at h

lemma alt_add_right (β : V [⋀^Fin 2]→L[ℝ] ℝ) (a b c : V) : β ![a, b + c] = β ![a, b] + β ![a, c] := by
  have h := β.map_update_add ![a, b] 1 b c
  have e1 : Function.update ![a, b] 1 (b + c) = ![a, b + c] := by funext i; fin_cases i <;> simp
  have e2 : Function.update ![a, b] 1 b = ![a, b] := by funext i; fin_cases i <;> simp
  have e3 : Function.update ![a, b] 1 c = ![a, c] := by funext i; fin_cases i <;> simp
  rwa [e1, e2, e3] at h

lemma alt_smul_left (β : V [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ) (a c : V) : β ![r • a, c] = r * β ![a, c] := by
  have h := β.map_update_smul ![a, c] 0 r a
  have e1 : Function.update ![a, c] 0 (r • a) = ![r • a, c] := by funext i; fin_cases i <;> simp
  have e2 : Function.update ![a, c] 0 a = ![a, c] := by funext i; fin_cases i <;> simp
  rwa [e1, e2, smul_eq_mul] at h

lemma alt_smul_right (β : V [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ) (a b : V) : β ![a, r • b] = r * β ![a, b] := by
  have h := β.map_update_smul ![a, b] 1 r b
  have e1 : Function.update ![a, b] 1 (r • b) = ![a, r • b] := by funext i; fin_cases i <;> simp
  have e2 : Function.update ![a, b] 1 b = ![a, b] := by funext i; fin_cases i <;> simp
  rwa [e1, e2, smul_eq_mul] at h

end Alt

variable (Q : AtiyahHitchinClassical)

/-- The statement of lemma E8 (`TransferLeaves.pullW_eq`), taken as a hypothesis. -/
def E8Stmt : Prop := ∀ {z : C2}, Real.pi < sqNorm z → ∀ i : Fin 3, pullW (Wcl Q i) Q.param z = WTmat i z

/-- E8 in bilinear form: `W_i(param z)(d param_z v, d param_z w) = W̃_i(z)(v, w)` for all `v, w`. -/
theorem W_dparam (hE8 : E8Stmt Q) {z : C2} (hz : Real.pi < sqNorm z) (i : Fin 3) (v w : C2) :
    (Wcl Q i).val (Q.param z) ![mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z v, mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z w] =
      WT i z v w := by
  set D : C2 →L[ℝ] TangentSpace 𝓘₄ (Q.param z) := mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z with hD
  set β : TangentSpace 𝓘₄ (Q.param z) [⋀^Fin 2]→L[ℝ] ℝ := (Wcl Q i).val (Q.param z) with hβ
  have hb : ∀ c d : Fin 4, β ![D (basis c), D (basis d)] = WT i z (basis c) (basis d) :=
    fun c d ↦ congrFun (congrFun (hE8 hz i) c) d
  have hadd : ∀ a b : C2, D (a + b) = D a + D b := fun a b ↦ D.map_add a b
  have hsm : ∀ (r : ℝ) (a : C2), D (r • a) = r • D a := fun r a ↦ D.map_smul r a
  show β ![D v, D w] = WT i z v w
  rw [TransferEaAux4.decomp v, TransferEaAux4.decomp w]
  simp only [hadd, hsm, alt_add_left, alt_add_right, alt_smul_left, alt_smul_right, WT_add_left,
    WT_add_right, WT_smul_left, WT_smul_right, hb]

lemma isOpen_principal : IsOpen {z : C2 | Real.pi < sqNorm z} := by
  have : Continuous sqNorm := by
    unfold sqNorm
    fun_prop
  exact isOpen_lt continuous_const this

lemma mdiff_param {z : C2} (hz : Real.pi < sqNorm z) : MDifferentiableAt 𝓘(ℝ, C2) 𝓘₄ Q.param z :=
  (Q.param_smooth.contMDiffAt (isOpen_principal.mem_nhds hz)).mdifferentiableAt (by simp)

/-- The chain rule: `d(rot A)(d param_z v) = d param_{Lz}(L v)` when `param ∘ L = rot A ∘ param` on the
principal set. -/
theorem dRot_dparam (A : SO3) (L : C2 →L[ℝ] C2)
    (hrot : ∀ z', Real.pi < sqNorm z' → Q.param (L z') = Q.rot A (Q.param z'))
    {z : C2} (hz : Real.pi < sqNorm z) (hLz : Real.pi < sqNorm (L z)) (v : C2) :
    (mfderiv 𝓘₄ 𝓘₄ (Q.rot A) (Q.param z) (mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z v) : E4) =
      mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param (L z) (L v) := by
  have hrd : MDifferentiableAt 𝓘₄ 𝓘₄ (Q.rot A) (Q.param z) :=
    ((Q.rot_smooth A).contMDiffAt).mdifferentiableAt (by simp)
  have heq : (Q.rot A ∘ Q.param) =ᶠ[nhds z] (Q.param ∘ L) := by
    filter_upwards [isOpen_principal.mem_nhds hz] with z' hz'
    exact (hrot z' hz').symm
  have h1 := mfderiv_comp z hrd (mdiff_param Q hz)
  have h2 := ((mdiff_param Q hLz).hasMFDerivAt.comp z
    (hasMFDerivAt_iff_hasFDerivAt.mpr L.hasFDerivAt)).mfderiv
  have e1 : (mfderiv 𝓘(ℝ, C2) 𝓘₄ (Q.rot A ∘ Q.param) z v : E4) =
      mfderiv 𝓘₄ 𝓘₄ (Q.rot A) (Q.param z) (mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z v) := by rw [h1]; rfl
  have e2 : (mfderiv 𝓘(ℝ, C2) 𝓘₄ (Q.rot A ∘ Q.param) z v : E4) =
      (mfderiv 𝓘(ℝ, C2) 𝓘₄ (Q.param ∘ L) z v : E4) := by rw [heq.mfderiv_eq]; rfl
  have e3 : (mfderiv 𝓘(ℝ, C2) 𝓘₄ (Q.param ∘ L) z v : E4) =
      mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param (L z) (L v) := by rw [h2]; rfl
  exact e1.symm.trans (e2.trans e3)

lemma val_congr_pt (F : TauCeti.SmoothForm 𝓘₄ Q.Y ℝ 2) {y₁ y₂ : Q.Y} (h : y₁ = y₂) (a b : E4) :
    F.val y₁ ![a, b] = F.val y₂ ![a, b] := by
  subst h; rfl

/-- **Lemma E12**, with lemma E8 as hypothesis. -/
theorem W_rot_principal' (hE8 : E8Stmt Q) (A : SO3) (k : Fin 3) {y : Q.Y} (hy : Real.pi < Q.r y) :
    (TauCeti.SmoothForm.mpullback (Q.rot A) (Q.rot_smooth A) (Wcl Q k)).val y =
      (∑ l, (A : Matrix (Fin 3) (Fin 3) ℝ) k l • Wcl Q l).val y := by
  obtain ⟨z, hz, rfl⟩ := Q.param_surj y hy
  obtain ⟨L, h1, h2, h3, h4⟩ := ModelLeaves.exists_su2_lift A
  have hrot : ∀ z', Real.pi < sqNorm z' → Q.param (L z') = Q.rot A (Q.param z') :=
    fun z' hz' ↦ Q.param_rot L A h1 h2 h3 h4 z' hz'
  have hLz : Real.pi < sqNorm (L z) := by rw [h1]; exact hz
  have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z) := by
    have hd := Q.param_localDiffeo ⟨z, hz⟩
    have := (hd.mfderivToContinuousLinearEquiv (by simp)).surjective
    exact fun w ↦ this w
  ext v
  obtain ⟨u₀, hu₀⟩ : ∃ u : C2, mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z u = v 0 := hsurj (v 0)
  obtain ⟨u₁, hu₁⟩ : ∃ u : C2, mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z u = v 1 := hsurj (v 1)
  have hv : v = ![mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z u₀, mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z u₁] := by
    funext i; fin_cases i <;> simp [hu₀, hu₁]
  rw [hv, TauCeti.SmoothForm.mpullback_apply]
  have hvec : (fun i ↦ mfderiv 𝓘₄ 𝓘₄ (Q.rot A) (Q.param z)
      (![mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z u₀, mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z u₁] i)) =
      ![(mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param (L z) (L u₀) : E4), mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param (L z) (L u₁)] := by
    funext i; fin_cases i
    · exact dRot_dparam Q A L hrot hz hLz u₀
    · exact dRot_dparam Q A L hrot hz hLz u₁
  rw [hvec]
  refine (val_congr_pt Q (Wcl Q k) (hrot z hz).symm _ _).trans ?_
  rw [W_dparam Q hE8 hLz, (ModelLeaves.su2_equivariant L A h1 h2 h3 h4 hz u₀ u₁).2 k]
  simp only [← W_dparam Q hE8 hz]
  rw [Submodule.coe_sum, Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Submodule.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

end EinsteinSmallDiameter.AHClassical.TransferE12Aux1
