module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic

set_option linter.style.header false
/-!
# Preliminaries about integral curves of vector fiels

TODO: PR that material to Mathlib.Geometry.Manifold.IntegralCurve.Basic
except for `proj_acceleration` which uses
`Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable`.
-/

-- macro "with_reducible%" x:term : term => `(by with_reducible exact ($x))
-- macro "with_implicit%" x:term : term => `(by with_implicit exact ($x))
@[expose] public section

open Bundle Filter Module Topology Set NormedSpace

open scoped Bundle Manifold ContDiff


section

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*}
  [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

noncomputable
def vmfderiv (f : F → M) (x : F) : F →L[𝕜] TangentSpace% (f x) :=
  mfderiv% f x ∘L (fromTangentSpace x).symm.toContinuousLinearMap

noncomputable
def mderiv (f : 𝕜 → M) (x : 𝕜) : TangentSpace% (f x) :=
  vmfderiv I f x 1

lemma mfderiv_eq_mderiv (f : 𝕜 → M) (x : 𝕜) :
    mfderiv 𝓘(𝕜, 𝕜) I f x
    = (fromTangentSpace x).toContinuousLinearMap.smulRight (mderiv I f x) := by
  apply ContinuousLinearMap.ext (fun u ↦ ?_)
  simp only [mderiv, vmfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.smulRight_apply]
  rw [← map_smul]
  congr
  change u = (id u : 𝕜) • (1 : 𝕜)
  simp only [smul_eq_mul, mul_one]
  rfl


lemma vmvfderiv (f : F → E) (x : F) :
   (fromTangentSpace <| f x).toContinuousLinearMap ∘L mfderiv% f x
   ∘L (fromTangentSpace x).symm.toContinuousLinearMap = fderiv 𝕜 f x := by
  ext u
  simp [mfderiv_eq_fderiv]

end

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] (γ : ℝ → M)
  (v : (x : M) → TangentSpace I x) (t₀ : ℝ)

lemma IsMIntegralCurveAt_fix (γ : ℝ → M) (v : (x : M) → TangentSpace% x) (t₀ : ℝ) :
    IsMIntegralCurveAt γ v t₀
    ↔ ∀ᶠ t in 𝓝 t₀, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
        ((fromTangentSpace t).toContinuousLinearMap.smulRight <| v (γ t)) := by
  rfl

variable (I) in
noncomputable
def velocity (γ : ℝ → M) (t : ℝ) : TangentBundle I M :=
  ⟨γ t, mderiv I γ t⟩

variable (I) in
noncomputable
def velocity' (γ : ℝ → M) (t : ℝ) : TangentSpace% (γ t) :=
  mderiv I γ t

@[simp]
lemma proj_velocity (γ : ℝ → M) (t : ℝ) : (velocity I γ t).proj = γ t := rfl

lemma IsMIntegralCurveAt.mdifferentiableAt (h : IsMIntegralCurveAt γ v t₀) :
    ∀ᶠ t in 𝓝 t₀, MDiffAt γ t := by
  filter_upwards [h] with t ht
  exact ht.mdifferentiableAt

protected lemma IsMIntegralCurveAt.velocity' (hγ : IsMIntegralCurveAt γ v t₀) :
    ∀ᶠ t in 𝓝 t₀, velocity' I γ t = v (γ t) := by
  rw [IsMIntegralCurveAt_fix] at hγ
  filter_upwards [hγ] with t ht
  rw [velocity', mderiv, vmfderiv, ht.mfderiv]
  simp

protected lemma IsMIntegralCurveAt.velocity_eventuallyEq
    (hγ : IsMIntegralCurveAt γ v t₀) : velocity I γ =ᶠ[𝓝 t₀] T%v ∘ γ := by
  filter_upwards [hγ.velocity'] with t ht
  simp only [velocity, Function.comp_apply, TotalSpace.mk_inj]
  exact ht


lemma IsMIntegralCurveAt_iff_mderiv (hγ : ∀ᶠ t in 𝓝 t₀, MDiffAt γ t) :
    IsMIntegralCurveAt γ v t₀ ↔ ∀ᶠ t in 𝓝 t₀, mderiv I γ t = v (γ t) := by
  refine ⟨fun h ↦ h.velocity', fun h ↦ ?_⟩
  rw [IsMIntegralCurveAt_fix]
  filter_upwards [hγ.and h] with t ⟨ht, ht'⟩
  rw [← ht', ← mfderiv_eq_mderiv ]
  exact ht.hasMFDerivAt

lemma IsMIntegralCurveAt.eventually_isMIntegralCurveAt
    {X : Π x : M, TangentSpace I x} {γ : ℝ → M} {t₀ : ℝ}
    (hγX : IsMIntegralCurveAt γ X t₀) :
    ∀ᶠ t in 𝓝 t₀, IsMIntegralCurveAt γ X t :=
  eventually_eventually_nhds.2 hγX

variable [IsManifold I 1 M]

set_option linter.flexible false in --FIXME
lemma IsMIntegralCurveAt.acceleration {X : Π x : M, TangentSpace I x}
    {γ : ℝ → M} {t₀ : ℝ} (hX : MDiffAt (T% X) (γ t₀))
    (hγX : IsMIntegralCurveAt γ X t₀) :
    velocity' I.tangent (velocity I γ) t₀
    = (tangentSpaceCast I.tangent (T% X (γ t₀)) (velocity I γ t₀))
      (mfderiv% (T% X) (γ t₀) (X (γ t₀))) := by
  have : ∀ᶠ (t : ℝ) in 𝓝 t₀, velocity I γ t = T% X (γ t) := by
    filter_upwards [(IsMIntegralCurveAt_iff_mderiv γ X _ (hγX.mdifferentiableAt)).1 hγX] with t ht
    simp [velocity, ht]
  have := EventuallyEq.mfderiv_eq this (I := 𝓘(ℝ, ℝ)) (I' := I.tangent)
  unfold velocity' mderiv vmfderiv
  rw [this]
  simp
  stop

  have := (IsMIntegralCurveAt_iff_mderiv γ X _ (hγX.mdifferentiableAt)).1 hγX
  unfold velocity
  have := hγX.mdifferentiableAt.self_of_nhds
  have F₁ := mfderiv_comp t₀ hX this

  have : velocity I γ =ᶠ[𝓝 t₀] T%X ∘ γ := hγX.velocity_eventuallyEq
  have F₂ := this.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I.tangent)
  rw [F₁] at F₂
  have foo := EventuallyEq.eq_of_nhds hγX.velocity'
  simp [velocity, this, foo]
  unfold velocity'

  stop
  rfl

lemma IsMIntegralCurveAt.eventually_acceleration {X : Π x : M, TangentSpace I x}
    {γ : ℝ → M} {t₀ : ℝ} (hX : ∀ᶠ t in 𝓝 t₀, MDiffAt (T% X) (γ t))
    (hγX : IsMIntegralCurveAt γ X t₀) :
    ∀ᶠ t in 𝓝 t₀, velocity I.tangent (velocity I γ) t = mfderiv% (T% X) (γ t) (X (γ t)) := by
  filter_upwards [hX, hγX.eventually_isMIntegralCurveAt] with t hXt hγXt
  stop
  exact acceleration hXt hγXt

-- FIXME: bug in `mfderiv%`?
-- FIXME: missing elaborator support to find I.tangent
variable (I) in
@[simp]
lemma proj_acceleration {γ : ℝ → M} {t : ℝ} (h : MDiffAt (velocity I γ) t) :
    mfderiv I.tangent I (TotalSpace.proj : TangentBundle I M → M)
  (velocity I γ t) (velocity I.tangent (velocity I γ) t).2 = (velocity
I γ t).2 := by
  have comp_eq: (TotalSpace.proj : TangentBundle I M → M) ∘ (velocity I γ) = γ := by
    ext t
    simp
  have diff : MDifferentiableAt I.tangent I (TotalSpace.proj : TangentBundle I M → M)
      (velocity I γ t) := by
    exact mdifferentiableAt_proj (TangentSpace I)
  have := mfderiv_comp t diff h
  rw [comp_eq] at this
  exact congr($this (1 : ℝ)).symm
