import StrongKreissMatrices.SummingBasis
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Renorming to strong Kreiss constant one

If `‖exp(z T)‖ ≤ K e^{|z|}`, then `x ↦ sup_z e^{-|z|} ‖exp(z T) x‖` is an equivalent norm, with
equivalence constant `K`, for which the strong Kreiss constant is `1`.
-/

namespace StrongKreissMatrices

open scoped BoundedContinuousFunction

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

theorem norm_orbit_le {T : X →L[ℂ] X} {K : ℝ} (h : ExpBound T K) (x : X) (z : ℂ) :
    ‖((Real.exp (-‖z‖) : ℝ) : ℂ) • NormedSpace.exp (z • T) x‖ ≤ K * ‖x‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ Real.exp (-‖z‖) * (K * Real.exp ‖z‖ * ‖x‖) := by
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact h z)
    _ = Real.exp (-‖z‖) * Real.exp ‖z‖ * (K * ‖x‖) := by ring
    _ = _ := by rw [← Real.exp_add]; simp

/-- The bounded function `z ↦ e^{-|z|} exp(z T) x`. -/
noncomputable def orbitFun {T : X →L[ℂ] X} {K : ℝ} (h : ExpBound T K) (x : X) : ℂ →ᵇ X :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => ((Real.exp (-‖z‖) : ℝ) : ℂ) • NormedSpace.exp (z • T) x)
    (by
      let : NormedAlgebra ℚ (X →L[ℂ] X) := NormedAlgebra.restrictScalars ℚ ℂ (X →L[ℂ] X)
      have : Continuous fun z : ℂ => NormedSpace.exp (z • T) :=
        NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
      fun_prop)
    (K * ‖x‖) (norm_orbit_le h x)

/-- The orbit map as a linear map. -/
noncomputable def orbitMap {T : X →L[ℂ] X} {K : ℝ} (h : ExpBound T K) : X →ₗ[ℂ] (ℂ →ᵇ X) where
  toFun := orbitFun h
  map_add' x y := by
    ext z
    change ((Real.exp (-‖z‖) : ℝ) : ℂ) • NormedSpace.exp (z • T) (x + y)
      = ((Real.exp (-‖z‖) : ℝ) : ℂ) • NormedSpace.exp (z • T) x + ((Real.exp (-‖z‖) : ℝ) : ℂ) • NormedSpace.exp (z • T) y
    rw [map_add, smul_add]
  map_smul' c x := by
    ext z
    change ((Real.exp (-‖z‖) : ℝ) : ℂ) • NormedSpace.exp (z • T) (c • x)
      = c • ((Real.exp (-‖z‖) : ℝ) : ℂ) • NormedSpace.exp (z • T) x
    rw [map_smul, smul_comm]

theorem orbitMap_apply {T : X →L[ℂ] X} {K : ℝ} (h : ExpBound T K) (x : X) (z : ℂ) :
    orbitMap h x z = ((Real.exp (-‖z‖) : ℝ) : ℂ) • NormedSpace.exp (z • T) x := rfl

theorem norm_le_orbitMap {T : X →L[ℂ] X} {K : ℝ} (h : ExpBound T K) (x : X) :
    ‖x‖ ≤ ‖orbitMap h x‖ := by
  have := (orbitMap h x).norm_coe_le_norm 0
  rw [orbitMap_apply] at this
  simpa using this

theorem norm_orbitMap_le {T : X →L[ℂ] X} {K : ℝ} (h : ExpBound T K) (x : X) :
    ‖orbitMap h x‖ ≤ K * ‖x‖ :=
  (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans (norm_orbit_le h x 0))).2
    (norm_orbit_le h x)

theorem orbitMap_injective {T : X →L[ℂ] X} {K : ℝ} (h : ExpBound T K) :
    Function.Injective (orbitMap h) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have := norm_le_orbitMap h x
  rw [hx, norm_zero] at this
  exact norm_le_zero_iff.1 this

/-- In the orbit norm `exp(w T)` has norm at most `e^{|w|}`. -/
theorem norm_orbitMap_exp_le {T : X →L[ℂ] X} {K : ℝ} (h : ExpBound T K) (w : ℂ) (x : X) :
    ‖orbitMap h (NormedSpace.exp (w • T) x)‖ ≤ Real.exp ‖w‖ * ‖orbitMap h x‖ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun z => ?_
  have e : NormedSpace.exp (z • T) (NormedSpace.exp (w • T) x)
      = NormedSpace.exp ((z + w) • T) x := by
    let : NormedAlgebra ℚ (X →L[ℂ] X) := NormedAlgebra.restrictScalars ℚ ℂ (X →L[ℂ] X)
    rw [add_smul, NormedSpace.exp_add_of_commute (((Commute.refl T).smul_left z).smul_right w)]
    rfl
  have b := (orbitMap h x).norm_coe_le_norm (z + w)
  rw [orbitMap_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at b
  rw [orbitMap_apply, e, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have c : Real.exp (-‖z‖) ≤ Real.exp ‖w‖ * Real.exp (-‖z + w‖) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith [norm_add_le z w]
  calc _ ≤ Real.exp ‖w‖ * Real.exp (-‖z + w‖) * ‖NormedSpace.exp ((z + w) • T) x‖ := by gcongr
    _ = Real.exp ‖w‖ * (Real.exp (-‖z + w‖) * ‖NormedSpace.exp ((z + w) • T) x‖) := by ring
    _ ≤ _ := by gcongr

/-- **Renorming.**  An operator with strong Kreiss constant at most `K` is similar, through an
isomorphism `e` with `‖x‖ ≤ ‖e x‖ ≤ K ‖x‖`, to an operator with strong Kreiss constant at most
`1`. -/
theorem exists_renorming {T : X →L[ℂ] X} {K : ℝ} (h : ExpBound T K) :
    ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y) (e : X ≃L[ℂ] Y),
      (∀ x, ‖x‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ K * ‖x‖) ∧ ExpBound (e.conjContinuousAlgEquiv T) 1 := by
  let e₀ : X ≃ₗ[ℂ] LinearMap.range (orbitMap h) :=
    LinearEquiv.ofInjective (orbitMap h) (orbitMap_injective h)
  have ne : ∀ x, ‖e₀ x‖ = ‖orbitMap h x‖ := fun x => rfl
  let e : X ≃L[ℂ] LinearMap.range (orbitMap h) :=
    { e₀ with
      continuous_toFun := e₀.toLinearMap.mkContinuous K (fun x => norm_orbitMap_le h x) |>.continuous
      continuous_invFun := e₀.symm.toLinearMap.mkContinuous 1 (fun y => by
        obtain ⟨x, rfl⟩ := e₀.surjective y
        rw [one_mul, ne]
        simpa using norm_le_orbitMap h x) |>.continuous }
  have he : ∀ x, ‖e x‖ = ‖orbitMap h x‖ := fun x => rfl
  have : CompleteSpace (LinearMap.range (orbitMap h)) :=
    (completeSpace_congr (e := e.toEquiv) e.isUniformEmbedding).1 inferInstance
  refine ⟨LinearMap.range (orbitMap h), inferInstance, inferInstance, e,
    fun x => ⟨norm_le_orbitMap h x, norm_orbitMap_le h x⟩, fun w => ?_⟩
  have ex : NormedSpace.exp (w • e.conjContinuousAlgEquiv T)
      = e.conjContinuousAlgEquiv (NormedSpace.exp (w • T)) := by
    let : NormedAlgebra ℚ (X →L[ℂ] X) := NormedAlgebra.restrictScalars ℚ ℂ (X →L[ℂ] X)
    let : NormedAlgebra ℚ (LinearMap.range (orbitMap h) →L[ℂ] LinearMap.range (orbitMap h)) :=
      NormedAlgebra.restrictScalars ℚ ℂ _
    rw [← map_smul]
    exact (NormedSpace.map_exp e.conjContinuousAlgEquiv
      e.conjContinuousAlgEquiv.continuous (w • T)).symm
  rw [ex, one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun y => ?_
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, e.symm_apply_apply, he, he]
  exact norm_orbitMap_exp_le h w x

theorem norm_le_mul_norm_conj {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {K : ℝ}
    (e : X ≃L[ℂ] Y) (he : ∀ x, ‖x‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ K * ‖x‖) (hK : 0 ≤ K) (S : X →L[ℂ] X) :
    ‖S‖ ≤ K * ‖e.conjContinuousAlgEquiv S‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h := (e.conjContinuousAlgEquiv S).le_opNorm (e x)
  rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, e.symm_apply_apply] at h
  calc ‖S x‖ ≤ ‖e (S x)‖ := (he _).1
    _ ≤ ‖e.conjContinuousAlgEquiv S‖ * ‖e x‖ := h
    _ ≤ ‖e.conjContinuousAlgEquiv S‖ * (K * ‖x‖) := by gcongr; exact (he x).2
    _ = _ := by ring

/-- **Linear growth at strong Kreiss constant one.**  For every `d ≥ 1` and `δ > 0` there is a normed
space of dimension `d` with an operator `T` such that `‖exp(z T)‖ ≤ e^{|z|}` for all `z` and
`(2 d - 1) / (3 + δ) ≤ ‖T ^ N‖` for some `N`. -/
theorem linear_growth_constant_one {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y) (T : Y →L[ℂ] Y) (N : ℕ),
      Module.finrank ℂ Y = d ∧ ExpBound T 1 ∧ (2 * d - 1) / (3 + δ) ≤ ‖T ^ N‖ := by
  obtain ⟨T, N, hT, hN, -, -⟩ := ellOne_linear_growth hd hδ
  obtain ⟨Y, i1, i2, e, he, h1⟩ := exists_renorming hT
  refine ⟨Y, i1, i2, e.conjContinuousAlgEquiv T, N, ?_, h1, ?_⟩
  · rw [← e.toLinearEquiv.finrank_eq, (WithLp.linearEquiv 1 ℂ (Fin d → ℂ)).finrank_eq]
    simp
  · rw [div_le_iff₀ (by positivity), ← hN, ← map_pow, mul_comm]
    exact norm_le_mul_norm_conj e he (by positivity) _

end StrongKreissMatrices
