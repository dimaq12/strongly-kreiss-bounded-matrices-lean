import StrongKreissMatrices.StrongKreissCondition

/-!
# Strong Kreiss constant one on Hilbert spaces

The strong Kreiss condition with constant `1` means that the numerical radius is at most `1`.
Berger's power inequality then gives `‖T ^ m‖ ≤ 2` for all `m`.  The proof of the power inequality
follows Pearcy: it uses the roots of unity and no dilation.
-/

namespace StrongKreissMatrices

open Filter Topology Finset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The numerical radius of `T` is at most `1`. -/
def NumRadiusLeOne (T : H →L[ℂ] H) : Prop := ∀ x : H, ‖inner ℂ x (T x)‖ ≤ ‖x‖ ^ 2

theorem NumRadiusLeOne.smul {T : H →L[ℂ] H} (h : NumRadiusLeOne T) {u : ℂ} (hu : ‖u‖ = 1) :
    NumRadiusLeOne (u • T) := fun x => by
  rw [smul_apply, inner_smul_right, norm_mul, hu, one_mul]
  exact h x

/-- It suffices to bound the real parts for all unimodular multiples. -/
theorem numRadiusLeOne_of_re {T : H →L[ℂ] H}
    (h : ∀ u : ℂ, ‖u‖ = 1 → ∀ x : H, (inner ℂ x ((u • T) x)).re ≤ ‖x‖ ^ 2) : NumRadiusLeOne T := by
  intro x
  set c := inner ℂ x (T x) with hc
  rcases eq_or_ne c 0 with h0 | h0
  · rw [h0, norm_zero]; positivity
  have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
  have hu : ‖(starRingEnd ℂ c) / ‖c‖‖ = 1 := by
    rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 h0)]
  have := h _ hu x
  rw [smul_apply, inner_smul_right, ← hc, div_mul_eq_mul_div, mul_comm,
    Complex.mul_conj, Complex.normSq_eq_norm_sq] at this
  have e : ((‖c‖ ^ 2 : ℝ) : ℂ) / ‖c‖ = ((‖c‖ : ℝ) : ℂ) := by
    push_cast; field_simp
  rwa [e, Complex.ofReal_re] at this

/-- The vectors of Pearcy's decomposition of `x`. -/
noncomputable def pearcyVec (T : H →L[ℂ] H) (ω : ℂ) (m j : ℕ) (x : H) : H :=
  (m : ℂ)⁻¹ • ∑ k ∈ range m, ((ω ^ j • T) ^ k) x

theorem sum_pearcyVec (T : H →L[ℂ] H) {ω : ℂ} {m : ℕ} (hm : 0 < m) (hω : IsPrimitiveRoot ω m)
    (x : H) : ∑ j ∈ range m, pearcyVec T ω m j x = x := by
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [pearcyVec, ← smul_sum]
  rw [sum_comm]
  have hin : ∀ k ∈ range m, ∑ j ∈ range m, ((ω ^ j • T) ^ k) x = if k = 0 then (m : ℂ) • x else 0 := by
    intro k hk
    have e : ∀ j, ((ω ^ j • T) ^ k) x = ((ω ^ k) ^ j) • (T ^ k) x := fun j => by
      rw [smul_pow, smul_apply, ← pow_mul, ← pow_mul, mul_comm]
    simp only [e, ← sum_smul]
    split_ifs with h0
    · subst h0; simp
    · have hne : ω ^ k ≠ 1 := hω.pow_ne_one_of_pos_of_lt h0 (mem_range.1 hk)
      have : ∑ j ∈ range m, (ω ^ k) ^ j = 0 := by
        rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self,
          zero_div]
      rw [this, zero_smul]
  rw [sum_congr rfl hin, sum_ite_eq' (range m) 0, ite_eq_left (mem_range.2 hm), smul_smul,
    inv_mul_cancel₀ hmc, one_smul]

theorem sub_apply_pearcyVec (T : H →L[ℂ] H) {ω : ℂ} {m : ℕ} (hω : IsPrimitiveRoot ω m)
    (j : ℕ) (x : H) :
    pearcyVec T ω m j x - (ω ^ j • T) (pearcyVec T ω m j x) = (m : ℂ)⁻¹ • (x - (T ^ m) x) := by
  have g := mul_neg_geom_sum (ω ^ j • T) m
  have g' := congrArg (fun S : H →L[ℂ] H => S x) g
  simp only [mul_apply_eq_comp, sub_apply,
    one_apply_eq_self, sum_apply] at g'
  rw [pearcyVec, map_smul, ← smul_sub, g', smul_pow, ← pow_mul, mul_comm j, pow_mul, hω.pow_eq_one,
    one_pow, one_smul]

theorem re_inner_pow_le {T : H →L[ℂ] H} (h : NumRadiusLeOne T) {m : ℕ} (hm : 0 < m) (x : H) :
    (inner ℂ x ((T ^ m) x)).re ≤ ‖x‖ ^ 2 := by
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω m :=
    ⟨_, Complex.isPrimitiveRoot_exp m hm.ne'⟩
  have hωn : ‖ω‖ = 1 := hω.norm'_eq_one hm.ne'
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set v := fun j => pearcyVec T ω m j x with hv
  have hpos : ∀ j, 0 ≤ (inner ℂ (v j) ((m : ℂ)⁻¹ • (x - (T ^ m) x))).re := by
    intro j
    rw [← sub_apply_pearcyVec T hω j x, inner_sub_right, Complex.sub_re]
    have h1 := (h.smul (u := ω ^ j) (by rw [norm_pow, hωn, one_pow])) (v j)
    have h2 := (Complex.re_le_norm _).trans h1
    have h3 : (inner ℂ (v j) (v j)).re = ‖v j‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    simp only [hv] at h2 h3 ⊢
    rw [h3]; linarith
  have hsum : 0 ≤ (inner ℂ x ((m : ℂ)⁻¹ • (x - (T ^ m) x))).re := by
    have e : inner ℂ x ((m : ℂ)⁻¹ • (x - (T ^ m) x))
        = ∑ j ∈ range m, inner ℂ (v j) ((m : ℂ)⁻¹ • (x - (T ^ m) x)) := by
      rw [← sum_inner, hv, sum_pearcyVec T hm hω x]
    rw [e, Complex.re_sum]
    exact sum_nonneg fun j _ => hpos j
  rw [inner_smul_right, show (m : ℂ)⁻¹ = (((m : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, inner_sub_right, Complex.sub_re, inner_self_eq_norm_sq_to_K] at hsum
  have h4 := (mul_nonneg_iff_of_pos_left (inv_pos.2 hmr)).1 hsum
  have h5 : (((‖x‖ : ℂ)) ^ 2).re = ‖x‖ ^ 2 := by norm_cast
  simp only [Complex.coe_algebraMap] at h4
  linarith

/-- **Berger's power inequality** in the form needed here. -/
theorem NumRadiusLeOne.pow {T : H →L[ℂ] H} (h : NumRadiusLeOne T) (m : ℕ) :
    NumRadiusLeOne (T ^ m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro x
    rw [pow_zero, one_apply_eq_self, inner_self_eq_norm_sq_to_K]
    simp
  refine numRadiusLeOne_of_re fun u hu x => ?_
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq u hm
  have hwn : ‖w‖ = 1 := by
    have : ‖w‖ ^ m = 1 := by rw [← norm_pow, hw, hu]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 this
  have := re_inner_pow_le (h.smul hwn) hm x
  rwa [smul_pow, hw] at this

/-- An operator with numerical radius at most `1` has norm at most `2`. -/
theorem NumRadiusLeOne.norm_le_two {T : H →L[ℂ] H} (h : NumRadiusLeOne T) : ‖T‖ ≤ 2 := by
  have sym : ∀ u v : H, ‖inner ℂ u (T v) + inner ℂ v (T u)‖ ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    intro u v
    have e : (2 : ℂ) * (inner ℂ u (T v) + inner ℂ v (T u))
        = inner ℂ (u + v) (T (u + v)) - inner ℂ (u - v) (T (u - v)) := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      ring
    have p := parallelogram_law_with_norm ℂ u v
    have n : 2 * ‖inner ℂ u (T v) + inner ℂ v (T u)‖ ≤ ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 := by
      calc _ = ‖(2 : ℂ) * (inner ℂ u (T v) + inner ℂ v (T u))‖ := by rw [norm_mul]; norm_num
        _ ≤ _ := by rw [e]; exact (norm_sub_le _ _).trans (add_le_add (h _) (h _))
    nlinarith
  have key : ∀ u v : H, 2 * ‖inner ℂ u (T v)‖ ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    intro u v
    have h1 := sym u v
    have h2 := sym u (Complex.I • v)
    rw [map_smul, inner_smul_right, inner_smul_left, norm_smul, Complex.norm_I, one_mul,
      Complex.conj_I] at h2
    have e : Complex.I * inner ℂ u (T v) + -Complex.I * inner ℂ v (T u)
        = Complex.I * (inner ℂ u (T v) - inner ℂ v (T u)) := by ring
    rw [e, norm_mul, Complex.norm_I, one_mul] at h2
    calc 2 * ‖inner ℂ u (T v)‖ = ‖(2 : ℂ) * inner ℂ u (T v)‖ := by rw [norm_mul]; norm_num
      _ = ‖(inner ℂ u (T v) + inner ℂ v (T u)) + (inner ℂ u (T v) - inner ℂ v (T u))‖ := by
          congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  rcases eq_or_ne (T v) 0 with h0 | h0
  · rw [h0, norm_zero]; positivity
  have hT : 0 < ‖T v‖ := norm_pos_iff.2 h0
  have hv : 0 < ‖v‖ := norm_pos_iff.2 fun hv => h0 (by rw [hv, map_zero])
  have k := key (((‖v‖ / ‖T v‖ : ℝ) : ℂ) • T v) v
  rw [inner_smul_left, norm_mul, RCLike.norm_conj, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), inner_self_eq_norm_sq_to_K] at k
  have e1 : ‖((‖T v‖ : ℂ)) ^ 2‖ = ‖T v‖ ^ 2 := by simp
  simp only [Complex.coe_algebraMap, e1] at k
  have e2 : ‖v‖ / ‖T v‖ * ‖T v‖ ^ 2 = ‖v‖ * ‖T v‖ := by field_simp
  have e3 : ‖v‖ / ‖T v‖ * ‖T v‖ = ‖v‖ := by field_simp
  rw [e2, e3] at k
  nlinarith

section Exponential

variable [CompleteSpace H]

theorem hasDerivAt_exp_apply (S : H →L[ℂ] H) (x : H) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • S) x) (S (NormedSpace.exp (t • S) x)) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) S t
  have h2 := ((ContinuousLinearMap.apply ℂ H x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
  simpa [Function.comp_def] using h2

/-- The strong Kreiss condition with constant `1` bounds the numerical radius. -/
theorem ExpBound.numRadiusLeOne {T : H →L[ℂ] H} (h : ExpBound T 1) : NumRadiusLeOne T := by
  refine numRadiusLeOne_of_re fun u hu x => ?_
  set S := u • T with hS
  have hSb : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • S)‖ ≤ Real.exp t := by
    intro t ht
    have := (h.smul hu) (t : ℂ)
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, Complex.coe_smul, one_mul] at this
  set f : ℝ → ℝ := fun t => ‖x‖ ^ 2 * Real.exp t - (inner ℂ x (NormedSpace.exp (t • S) x)).re
    with hf
  have f0 : f 0 = 0 := by
    simp only [hf, zero_smul, NormedSpace.exp_zero, one_apply_eq_self, Real.exp_zero,
      inner_self_eq_norm_sq_to_K, mul_one]
    have h5 : (((‖x‖ : ℂ)) ^ 2).re = ‖x‖ ^ 2 := by norm_cast
    simp only [Complex.coe_algebraMap, h5, sub_self]
  have fpos : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := by
    intro t ht
    have h1 : (inner ℂ x (NormedSpace.exp (t • S) x)).re ≤ ‖x‖ * (Real.exp t * ‖x‖) := by
      refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      gcongr
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hSb t ht)
    simp only [hf]; nlinarith
  have hd : HasDerivAt f (‖x‖ ^ 2 - (inner ℂ x (S x)).re) 0 := by
    have h1 := (Real.hasDerivAt_exp 0).const_mul (‖x‖ ^ 2)
    have h2 := hasDerivAt_exp_apply S x 0
    have h3 := ((Complex.reCLM.comp ((innerSL ℂ x).restrictScalars ℝ)).hasFDerivAt).comp_hasDerivAt
      (0 : ℝ) h2
    have h4 : HasDerivAt f _ 0 := h1.sub h3
    refine h4.congr_deriv ?_
    simp
  have hs := hd.hasDerivWithinAt (s := Set.Ioi 0)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hs
  have : 0 ≤ ‖x‖ ^ 2 - (inner ℂ x (S x)).re := by
    refine ge_of_tendsto hs ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [slope_def_field, f0, sub_zero, sub_zero]
    exact div_nonneg (fpos t ht0.le) ht0.le
  linarith

/-- Conversely, numerical radius at most `1` gives the strong Kreiss condition with constant `1`. -/
theorem NumRadiusLeOne.expBound {T : H →L[ℂ] H} (h : NumRadiusLeOne T) : ExpBound T 1 := by
  intro z
  rw [one_mul]
  obtain ⟨u, hu, hz⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ z = (‖z‖ : ℂ) * u := by
    rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨1, by simp, by simp⟩
    · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
      exact ⟨z / ‖z‖, by simp [hz], by field_simp⟩
  set S := u • T with hS
  have e : z • T = ‖z‖ • S := by
    conv_lhs => rw [hz]
    rw [hS, ← Complex.coe_smul, smul_smul]
  rw [e]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun x => ?_
  set y : ℝ → H := fun t => NormedSpace.exp (t • S) x with hy
  set f : ℝ → ℝ := fun t => Real.exp (-2 * t) * ‖y t‖ ^ 2 with hf
  have hd : ∀ t, HasDerivAt f (Real.exp (-2 * t) * (2 * (inner ℂ (y t) (S (y t))).re
      - 2 * ‖y t‖ ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-2 * t)) (Real.exp (-2 * t) * -2) t := by
      simpa using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
    let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    have h2 := (hasDerivAt_exp_apply S x t).norm_sq
    have h3 := h1.mul h2
    convert h3 using 1
    have : inner ℝ (y t) (S (y t)) = (inner ℂ (y t) (S (y t))).re := rfl
    simp only [hy] at this ⊢
    rw [this]; ring
  have hanti : Antitone f := by
    refine antitone_of_hasDerivAt_nonpos hd fun t => ?_
    have h1 := (Complex.re_le_norm _).trans ((h.smul hu) (y t))
    have := Real.exp_pos (-2 * t)
    simp only [Pi.zero_apply]
    exact mul_nonpos_of_nonneg_of_nonpos this.le (by linarith)
  have h0 := hanti (norm_nonneg z)
  have y0 : y 0 = x := by simp [hy]
  simp only [hf, y0, mul_zero, Real.exp_zero, one_mul] at h0
  refine le_of_sq_le_sq ?_ (by positivity)
  have e2 : Real.exp ‖z‖ ^ 2 * Real.exp (-2 * ‖z‖) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; simp
  calc ‖NormedSpace.exp (‖z‖ • S) x‖ ^ 2
      = Real.exp ‖z‖ ^ 2 * (Real.exp (-2 * ‖z‖) * ‖y ‖z‖‖ ^ 2) := by
        rw [← mul_assoc, e2, one_mul]
    _ ≤ Real.exp ‖z‖ ^ 2 * ‖x‖ ^ 2 := by gcongr
    _ = _ := by ring

/-- Strong Kreiss constant `1` is the same as numerical radius at most `1`. -/
theorem expBound_one_iff {T : H →L[ℂ] H} : ExpBound T 1 ↔ NumRadiusLeOne T :=
  ⟨ExpBound.numRadiusLeOne, NumRadiusLeOne.expBound⟩

/-- **Strong Kreiss constant one on a Hilbert space gives powers bounded by two**, whatever the
dimension. -/
theorem norm_pow_le_two_of_expBound_one {T : H →L[ℂ] H} (h : ExpBound T 1) (m : ℕ) : ‖T ^ m‖ ≤ 2 :=
  (h.numRadiusLeOne.pow m).norm_le_two

end Exponential

/-- The operator `(x₀, x₁) ↦ (2 x₁, 0)` on `ℂ²`. -/
noncomputable def twoNilpotent : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![0, 2; 0, 0]

/-- The bound `2` is attained. -/
theorem twoNilpotent_sharp : ExpBound twoNilpotent 1 ∧ ‖twoNilpotent‖ = 2 := by
  have e : ∀ x : EuclideanSpace ℂ (Fin 2), twoNilpotent x = !₂[2 * x 1, 0] := by
    intro x
    ext i
    rw [twoNilpotent, Matrix.ofLp_toEuclideanCLM]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hw : NumRadiusLeOne twoNilpotent := by
    intro x
    rw [e, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have : inner ℂ x !₂[2 * x 1, 0] = 2 * x 1 * starRingEnd ℂ (x 0) := by
      simp [PiLp.inner_apply, Fin.sum_univ_two]
    rw [this, norm_mul, norm_mul, RCLike.norm_conj]
    norm_num
    nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖)]
  refine ⟨hw.expBound, le_antisymm hw.norm_le_two ?_⟩
  have h := twoNilpotent.le_opNorm (EuclideanSpace.single 1 1)
  rw [e] at h
  simpa [EuclideanSpace.norm_eq, Fin.sum_univ_two] using h

end StrongKreissMatrices
