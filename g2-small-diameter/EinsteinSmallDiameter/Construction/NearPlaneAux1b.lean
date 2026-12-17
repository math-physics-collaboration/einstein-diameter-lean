import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Gluing local solutions over a simply connected base (étalé space of germs)

Helper for `NearPlaneAux1.pu_glue`: the space of germs is a covering map `E → B` (via
`IsOpen.trivializationDiscrete`), and `IsCoveringMap.existsUnique_continuousMap_lifts` lifts `id`.
-/

open Set Topology Bundle

namespace EinsteinSmallDiameter.Construction.NearPlaneAux1b

variable {B X Y : Type} [TopologicalSpace B]

/-- The hypotheses of the gluing statement (everything except the topology of `B`). -/
structure GlueHyp (pr₁ : X → B) (pr₂ : Y → B) (rot : ℝ → Y → Y)
    (Sol : Set B → (X → Y) → Prop) : Prop where
  rot_zero : ∀ y, rot 0 y = y
  rot_add : ∀ s t y, rot (s + t) y = rot s (rot t y)
  rot_two_pi : ∀ y, rot (2 * Real.pi) y = y
  rot_free : ∀ t y, rot t y = y → ∃ n : ℤ, t = 2 * Real.pi * n
  pr₂_rot : ∀ t y, pr₂ (rot t y) = pr₂ y
  hpr₁ : Function.Surjective pr₁
  hmono : ∀ U V Ψ, V ⊆ U → IsOpen V → Sol U Ψ → Sol V Ψ
  hrot : ∀ U Ψ c, Sol U Ψ → Sol U (fun x => rot c (Ψ x))
  hproj : ∀ U Ψ x, Sol U Ψ → pr₁ x ∈ U → pr₂ (Ψ x) = pr₁ x
  hloc : ∀ b, ∃ U, IsOpen U ∧ b ∈ U ∧ IsPreconnected U ∧ ∃ Ψ, Sol U Ψ
  huniq : ∀ U Ψ Ψ', IsOpen U → IsPreconnected U → Sol U Ψ → Sol U Ψ' →
      ∃ c, ∀ x, pr₁ x ∈ U → Ψ' x = rot c (Ψ x)

section
variable {pr₁ : X → B} {pr₂ : Y → B} {rot : ℝ → Y → Y} {Sol : Set B → (X → Y) → Prop}

theorem rot_int (H : GlueHyp pr₁ pr₂ rot Sol) (n : ℤ) (y : Y) : rot (2 * Real.pi * n) y = y := by
  induction n using Int.induction_on with
  | zero => simp [H.rot_zero]
  | succ k ih =>
    have : 2 * Real.pi * (((k:ℤ) + 1 : ℤ) : ℝ) = 2 * Real.pi * ((k:ℤ):ℝ) + 2 * Real.pi := by
      push_cast; ring
    rw [this, H.rot_add, H.rot_two_pi, ih]
  | pred k ih =>
    have : 2 * Real.pi * ((-(k:ℤ) - 1 : ℤ) : ℝ) + 2 * Real.pi = 2 * Real.pi * ((-(k:ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    have h2 := H.rot_add (2 * Real.pi * ((-(k:ℤ) - 1 : ℤ) : ℝ)) (2 * Real.pi) y
    rw [this, H.rot_two_pi, ih] at h2
    exact h2.symm

theorem rot_eq_of_fix (H : GlueHyp pr₁ pr₂ rot Sol) {a b : ℝ} {w : Y} (h : rot a w = rot b w)
    (u : Y) : rot a u = rot b u := by
  have h1 : rot b w = rot (b - a) (rot a w) := by rw [← H.rot_add]; congr 1; ring
  obtain ⟨n, hn⟩ := H.rot_free (b - a) (rot a w) (h1.symm.trans h.symm)
  have hb : b = 2 * Real.pi * n + a := by linarith
  rw [hb, H.rot_add, rot_int H]

/-- Two solutions over open sets containing `b` differ by a constant rotation on a preconnected open
neighbourhood of `b`. -/
theorem rot_on (H : GlueHyp pr₁ pr₂ rot Sol) [LocallyPathConnectedSpace B] {U U' : Set B}
    {Ψ Ψ' : X → Y} {b : B} (hU : IsOpen U) (hU' : IsOpen U') (hb : b ∈ U) (hb' : b ∈ U')
    (h : Sol U Ψ) (h' : Sol U' Ψ') :
    ∃ W, IsOpen W ∧ b ∈ W ∧ W ⊆ U ∧ W ⊆ U' ∧ ∃ c, ∀ x, pr₁ x ∈ W → Ψ' x = rot c (Ψ x) := by
  obtain ⟨W, ⟨hWo, hbW, hWpc⟩, hWsub⟩ :=
    (isOpen_isPathConnected_basis b).mem_iff.mp (Filter.inter_mem (hU.mem_nhds hb) (hU'.mem_nhds hb'))
  have h1 : W ⊆ U := fun x hx => (hWsub hx).1
  have h2 : W ⊆ U' := fun x hx => (hWsub hx).2
  obtain ⟨c, hc⟩ := H.huniq W Ψ Ψ' hWo hWpc.isConnected.isPreconnected (H.hmono U W Ψ h1 hWo h)
    (H.hmono U' W Ψ' h2 hWo h')
  exact ⟨W, hWo, hbW, h1, h2, c, hc⟩

theorem agree (H : GlueHyp pr₁ pr₂ rot Sol) [LocallyPathConnectedSpace B] (s : B → X)
    (hs : ∀ b, pr₁ (s b) = b) {U U' : Set B}
    {Ψ Ψ' : X → Y} {b : B} (hU : IsOpen U) (hU' : IsOpen U') (hb : b ∈ U) (hb' : b ∈ U')
    (h : Sol U Ψ) (h' : Sol U' Ψ') (he : Ψ (s b) = Ψ' (s b)) :
    ∃ W, IsOpen W ∧ b ∈ W ∧ W ⊆ U ∧ W ⊆ U' ∧ ∀ x, pr₁ x ∈ W → Ψ x = Ψ' x := by
  obtain ⟨W, hWo, hbW, h1, h2, c, hc⟩ := rot_on H hU hU' hb hb' h h'
  have hcs := hc (s b) (by rw [hs]; exact hbW)
  have : rot c (Ψ (s b)) = rot 0 (Ψ (s b)) := by rw [← hcs, ← he, H.rot_zero]
  refine ⟨W, hWo, hbW, h1, h2, fun x hx => ?_⟩
  rw [hc x hx, rot_eq_of_fix H this, H.rot_zero]

end

/-! ### The étalé space of germs -/

section Etale
variable (pr₂ : Y → B) (Sol : Set B → (X → Y) → Prop) (s : B → X)

/-- Values `Ψ (s b)` of solutions `Ψ` over open neighbourhoods of `b` (a germ at `b` is determined by this
value). -/
def Ep : Set Y := {y | ∃ U Ψ, IsOpen U ∧ pr₂ y ∈ U ∧ Sol U Ψ ∧ Ψ (s (pr₂ y)) = y}

/-- Type synonym carrying the étalé topology. -/
def Et : Type := ↥(Ep pr₂ Sol s)

/-- Basic open set of the germs of `Ψ` over `U`. -/
def Nb (U : Set B) (Ψ : X → Y) : Set (Et pr₂ Sol s) :=
  {z | pr₂ z.1 ∈ U ∧ z.1 = Ψ (s (pr₂ z.1))}

def etBasis : Set (Set (Et pr₂ Sol s)) := {N | ∃ U Ψ, IsOpen U ∧ Sol U Ψ ∧ N = Nb pr₂ Sol s U Ψ}

instance : TopologicalSpace (Et pr₂ Sol s) := TopologicalSpace.generateFrom (etBasis pr₂ Sol s)

/-- The projection of the étalé space. -/
def etP (z : Et pr₂ Sol s) : B := pr₂ z.1

variable {pr₂ Sol s}
variable {pr₁ : X → B} {rot : ℝ → Y → Y}

theorem mem_Ep (H : GlueHyp pr₁ pr₂ rot Sol) (hs : ∀ b, pr₁ (s b) = b) {U : Set B} {Ψ : X → Y}
    {b : B} (hU : IsOpen U) (hb : b ∈ U) (h : Sol U Ψ) : Ψ (s b) ∈ Ep pr₂ Sol s := by
  have hp : pr₂ (Ψ (s b)) = b := by rw [H.hproj U Ψ (s b) h (by rw [hs]; exact hb), hs]
  exact ⟨U, Ψ, hU, by rw [hp]; exact hb, h, by rw [hp]⟩

theorem Nb_open {U : Set B} {Ψ : X → Y} (hU : IsOpen U) (h : Sol U Ψ) :
    IsOpen (Nb pr₂ Sol s U Ψ) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, Ψ, hU, h, rfl⟩

theorem etP_image_Nb (H : GlueHyp pr₁ pr₂ rot Sol) (hs : ∀ b, pr₁ (s b) = b) {U : Set B}
    {Ψ : X → Y} (hU : IsOpen U) (h : Sol U Ψ) :
    etP pr₂ Sol s '' Nb pr₂ Sol s U Ψ = U := by
  ext b
  constructor
  · rintro ⟨z, hz, rfl⟩; exact hz.1
  · intro hb
    refine ⟨⟨Ψ (s b), mem_Ep H hs hU hb h⟩, ⟨?_, ?_⟩, ?_⟩
    · show pr₂ (Ψ (s b)) ∈ U
      rw [H.hproj U Ψ (s b) h (by rw [hs]; exact hb), hs]; exact hb
    · show Ψ (s b) = Ψ (s (pr₂ (Ψ (s b))))
      rw [H.hproj U Ψ (s b) h (by rw [hs]; exact hb), hs]
    · show pr₂ (Ψ (s b)) = b
      rw [H.hproj U Ψ (s b) h (by rw [hs]; exact hb), hs]

theorem etBasis_isBasis (H : GlueHyp pr₁ pr₂ rot Sol) [LocallyPathConnectedSpace B]
    (hs : ∀ b, pr₁ (s b) = b) : TopologicalSpace.IsTopologicalBasis (etBasis pr₂ Sol s) where
  exists_subset_inter := by
    rintro _ ⟨U, Ψ, hU, h, rfl⟩ _ ⟨U', Ψ', hU', h', rfl⟩ z ⟨hz1, hz2⟩
    have hb : etP pr₂ Sol s z ∈ U := hz1.1
    have hb' : etP pr₂ Sol s z ∈ U' := hz2.1
    have he : Ψ (s (pr₂ z.1)) = Ψ' (s (pr₂ z.1)) := hz1.2.symm.trans hz2.2
    obtain ⟨W, hWo, hbW, h1, h2, hc⟩ := agree H s hs hU hU' hb hb' h h' he
    refine ⟨Nb pr₂ Sol s W Ψ, ⟨W, Ψ, hWo, H.hmono U W Ψ h1 hWo h, rfl⟩, ⟨hbW, hz1.2⟩, ?_⟩
    rintro z' ⟨hz'1, hz'2⟩
    exact ⟨⟨h1 hz'1, hz'2⟩, h2 hz'1,
      hz'2.trans (hc (s (pr₂ z'.1)) (by rw [hs]; exact hz'1))⟩
  sUnion_eq := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨U, Ψ, hU, hz, h, he⟩ := z.2
    exact ⟨Nb pr₂ Sol s U Ψ, ⟨U, Ψ, hU, h, rfl⟩, hz, he.symm⟩
  eq_generateFrom := rfl

theorem etP_openMap (H : GlueHyp pr₁ pr₂ rot Sol) [LocallyPathConnectedSpace B]
    (hs : ∀ b, pr₁ (s b) = b) : IsOpenMap (etP pr₂ Sol s) := by
  rw [(etBasis_isBasis H hs).isOpenMap_iff]
  rintro _ ⟨U, Ψ, hU, h, rfl⟩
  rw [etP_image_Nb H hs hU h]; exact hU

theorem etP_continuous (H : GlueHyp pr₁ pr₂ rot Sol) : Continuous (etP pr₂ Sol s) := by
  rw [continuous_def]
  intro V hV
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨U, Ψ, hU, hzU, h, he⟩ := z.2
  refine ⟨Nb pr₂ Sol s (U ∩ V) Ψ, ?_, Nb_open (hU.inter hV) (H.hmono U _ Ψ inter_subset_left
    (hU.inter hV) h), ⟨⟨hzU, hz⟩, he.symm⟩⟩
  rintro z' ⟨hz', -⟩
  exact hz'.2

/-- Index type of the sheets over `V`: the sets `Nb V (rot c ∘ Ψ)`, with the discrete topology. -/
def Sheets (rot : ℝ → Y → Y) (V : Set B) (Ψ : X → Y) : Type :=
  {S : Set (Et pr₂ Sol s) // ∃ c, S = Nb pr₂ Sol s V (fun x => rot c (Ψ x))}

instance : TopologicalSpace (Sheets (pr₂ := pr₂) (Sol := Sol) (s := s) rot V Ψ) := ⊥

instance : DiscreteTopology (Sheets (pr₂ := pr₂) (Sol := Sol) (s := s) rot V Ψ) := ⟨rfl⟩

theorem exists_triv (H : GlueHyp pr₁ pr₂ rot Sol) [LocallyPathConnectedSpace B]
    (hs : ∀ b, pr₁ (s b) = b) (b₀ : B) :
    ∃ (V : Set B) (Ψ : X → Y) (t : Trivialization (Sheets (pr₂ := pr₂) (Sol := Sol) (s := s) rot V Ψ)
      (etP pr₂ Sol s)), b₀ ∈ t.baseSet := by
  obtain ⟨V, hVo, hbV, hVpc, Ψ, hΨ⟩ := H.hloc b₀
  have hne : Nonempty (B → Et pr₂ Sol s) :=
    ⟨fun _ => ⟨Ψ (s b₀), mem_Ep H hs hVo hbV hΨ⟩⟩
  have hSol : ∀ c, Sol V (fun x => rot c (Ψ x)) := fun c => H.hrot V Ψ c hΨ
  have hnonempty : Nonempty (Sheets (pr₂ := pr₂) (Sol := Sol) (s := s) rot V Ψ) :=
    ⟨⟨Nb pr₂ Sol s V (fun x => rot 0 (Ψ x)), 0, rfl⟩⟩
  have himg : ∀ i : Sheets (pr₂ := pr₂) (Sol := Sol) (s := s) rot V Ψ,
      etP pr₂ Sol s '' i.1 = V := by
    rintro ⟨S, c, rfl⟩; exact etP_image_Nb H hs hVo (hSol c)
  refine ⟨V, Ψ, IsOpen.trivializationDiscrete (f := etP pr₂ Sol s)
    (fun i : Sheets (pr₂ := pr₂) (Sol := Sol) (s := s) rot V Ψ => i.1) V hVo ?_ ?_ ?_ ?_ ?_,
    ?_⟩
  · intro i W hW
    obtain ⟨S, c, rfl⟩ := i
    have hN : IsOpen (Nb pr₂ Sol s V (fun x => rot c (Ψ x))) := Nb_open hVo (hSol c)
    constructor
    · intro hWo; exact (etP_continuous H |>.isOpen_preimage _ hWo).inter hN
    · intro hWo
      have : W = etP pr₂ Sol s '' (etP pr₂ Sol s ⁻¹' W ∩ Nb pr₂ Sol s V (fun x => rot c (Ψ x))) := by
        ext b
        constructor
        · intro hb
          have : b ∈ etP pr₂ Sol s '' Nb pr₂ Sol s V (fun x => rot c (Ψ x)) := by
            rw [etP_image_Nb H hs hVo (hSol c)]; exact hW hb
          obtain ⟨z, hz, rfl⟩ := this
          exact ⟨z, ⟨hb, hz⟩, rfl⟩
        · rintro ⟨z, ⟨hz, -⟩, rfl⟩; exact hz
      rw [this]; exact etP_openMap H hs _ hWo
  · rintro ⟨S, c, rfl⟩ z hz z' hz' hzz
    apply Subtype.ext
    have h1 : z.1 = rot c (Ψ (s (pr₂ z.1))) := hz.2
    have h2 : z'.1 = rot c (Ψ (s (pr₂ z'.1))) := hz'.2
    have : pr₂ z.1 = pr₂ z'.1 := hzz
    rw [h1, h2, this]
  · intro i b hb
    rw [← himg i] at hb
    exact hb
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro z hzi hzj
    apply hij
    obtain ⟨S, c, hS⟩ := i
    obtain ⟨S', c', hS'⟩ := j
    apply Subtype.ext
    simp only
    have hzi' : z ∈ S := hzi
    have hzj' : z ∈ S' := hzj
    rw [hS] at hzi'
    rw [hS'] at hzj'
    have h1 : z.1 = rot c (Ψ (s (pr₂ z.1))) := hzi'.2
    have h2 : z.1 = rot c' (Ψ (s (pr₂ z.1))) := hzj'.2
    have hfun := rot_eq_of_fix H (h1.symm.trans h2)
    rw [hS, hS']
    have : (fun x => rot c (Ψ x)) = fun x => rot c' (Ψ x) := funext fun x => hfun _
    rw [this]
  · intro z hz
    obtain ⟨U', Ψ', hU', hzU', h', he⟩ := z.2
    obtain ⟨W, hWo, hbW, h1, h2, c, hc⟩ := rot_on H hVo hU' (b := etP pr₂ Sol s z) hz hzU' hΨ h'
    have hcs := hc (s (pr₂ z.1)) (by rw [hs]; exact hbW)
    refine mem_iUnion.mpr ⟨⟨Nb pr₂ Sol s V (fun x => rot c (Ψ x)), c, rfl⟩, hz, ?_⟩
    exact he.symm.trans hcs
  · exact hbV

theorem etP_isCovering (H : GlueHyp pr₁ pr₂ rot Sol) [LocallyPathConnectedSpace B]
    (hs : ∀ b, pr₁ (s b) = b) : IsCoveringMap (etP pr₂ Sol s) := by
  choose V Ψ t ht using exists_triv H hs
  exact IsCoveringMap.mk (etP pr₂ Sol s) (fun b => Sheets (pr₂ := pr₂) (Sol := Sol) (s := s) rot (V b) (Ψ b)) t ht

/-- The topological gluing statement. -/
theorem glue_main [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    (H : GlueHyp pr₁ pr₂ rot Sol) :
    ∃ Ψ : X → Y, ∀ b, ∃ U, IsOpen U ∧ b ∈ U ∧ ∃ Ψb, Sol U Ψb ∧ ∀ x, pr₁ x ∈ U → Ψ x = Ψb x := by
  let s : B → X := Function.surjInv H.hpr₁
  have hs : ∀ b, pr₁ (s b) = b := Function.surjInv_eq H.hpr₁
  have cov := etP_isCovering H hs
  obtain ⟨a₀⟩ : Nonempty B := inferInstance
  obtain ⟨U₀, hU₀, ha₀, -, Ψ₀, hΨ₀⟩ := H.hloc a₀
  let e₀ : Et pr₂ Sol s := ⟨Ψ₀ (s a₀), mem_Ep H hs hU₀ ha₀ hΨ₀⟩
  have he₀ : etP pr₂ Sol s e₀ = (ContinuousMap.id B) a₀ := by
    show pr₂ (Ψ₀ (s a₀)) = a₀
    rw [H.hproj U₀ Ψ₀ (s a₀) hΨ₀ (by rw [hs]; exact ha₀), hs]
  obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id B) a₀ e₀ he₀
  have hF' : ∀ b, pr₂ (F b).1 = b := fun b => congr_fun hF b
  choose U Ψs hU hy hSol hval using fun y : Et pr₂ Sol s => y.2
  refine ⟨fun x => Ψs (F (pr₁ x)) x, fun b => ?_⟩
  set y₀ := F b with hy₀
  have hO : IsOpen (F ⁻¹' Nb pr₂ Sol s (U y₀) (Ψs y₀)) :=
    (Nb_open (hU y₀) (hSol y₀)).preimage F.continuous
  have hbO : b ∈ F ⁻¹' Nb pr₂ Sol s (U y₀) (Ψs y₀) := by
    refine ⟨?_, (hval y₀).symm⟩
    show pr₂ (F b).1 ∈ U y₀
    exact hy y₀
  have hsub : F ⁻¹' Nb pr₂ Sol s (U y₀) (Ψs y₀) ⊆ U y₀ := by
    intro b' hb'
    have := hb'.1
    rwa [hF' b'] at this
  refine ⟨_, hO, hbO, Ψs y₀, H.hmono _ _ _ hsub hO (hSol y₀), fun x hx => ?_⟩
  set b' := pr₁ x with hb'def
  have h1 : (F b').1 = Ψs y₀ (s b') := by
    have := hx.2
    rwa [hF' b'] at this
  have h2 : Ψs (F b') (s b') = (F b').1 := by
    have := hval (F b')
    rwa [hF' b'] at this
  have hb'U : b' ∈ U (F b') := by
    have := hy (F b'); rwa [hF' b'] at this
  have hb'U0 : b' ∈ U y₀ := hsub hx
  obtain ⟨W, hWo, hbW, -, -, hc⟩ := agree H s hs (hU _) (hU y₀) hb'U hb'U0 (hSol _) (hSol y₀)
    (h2.trans h1)
  exact hc x hbW

end Etale

end EinsteinSmallDiameter.Construction.NearPlaneAux1b
