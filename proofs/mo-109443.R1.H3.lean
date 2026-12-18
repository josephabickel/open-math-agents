import OMAReductions.R_mo_109443_R1
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

-- Step mo-109443.R1.H3: hypothesis H3 of reduction mo-109443.R1
-- Credit: @josephabickel

namespace MO109443H3

open OMA.S_mo_109443 Filter MeasureTheory Set
open scoped Topology InnerProductSpace

noncomputable section

/-- Helper: derivative of `x ↦ a / x` at `u ≠ 0` is `-a / u ^ 2`. -/
lemma hasDerivAt_const_div {a u : ℝ} (hu0 : u ≠ 0) :
    HasDerivAt (fun x : ℝ => a / x) (-a / u ^ 2) u := by
  have h := (hasDerivAt_inv hu0).const_mul a
  have hfn : (fun x : ℝ => a * x⁻¹) = (fun x : ℝ => a / x) := by ext x; ring
  have hd : a * -(u ^ 2)⁻¹ = -a / u ^ 2 := by ring
  rw [hfn, hd] at h
  exact h

/-- Cauchy-Schlömilch identity: `∫_{u > 0} exp(-(u - a / u)^2) du = √π / 2` for `a > 0`. -/
lemma integral_exp_neg_sub_div_sq {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(u - a / u) ^ 2) = Real.sqrt Real.pi / 2 := by
  let φ : ℝ → ℝ := fun u => u - a / u
  let φ' : ℝ → ℝ := fun u => 1 + a / u ^ 2
  have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' u) (Ioi 0) u := by
    intro u hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    have h3 := (hasDerivAt_id u).sub (hasDerivAt_const_div (a := a) hu0)
    have hd : (1 : ℝ) - -a / u ^ 2 = φ' u := by dsimp [φ']; ring
    rw [hd] at h3
    exact h3.hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioi 0) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    have hsub : (x - y) * (1 + a / (x * y)) = 0 := by
      have : x - a / x = y - a / y := hxy
      field_simp at this ⊢
      linarith
    have hpos : 0 < 1 + a / (x * y) := by positivity
    linarith [(mul_eq_zero.mp hsub).resolve_right hpos.ne']
  have hφ_image : φ '' Ioi 0 = univ := by
    ext y
    simp only [mem_image, mem_Ioi, mem_univ, iff_true]
    let u := (y + Real.sqrt (y ^ 2 + 4 * a)) / 2
    have hsq : y ^ 2 < y ^ 2 + 4 * a := by linarith
    have hrt : |y| < Real.sqrt (y ^ 2 + 4 * a) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg y) hsq
    have hnum_pos : 0 < y + Real.sqrt (y ^ 2 + 4 * a) := by
      have : -y ≤ |y| := neg_le_abs y
      linarith
    have hu_pos : 0 < u := by dsimp [u]; linarith
    refine ⟨u, hu_pos, ?_⟩
    dsimp [φ, u]
    have hsq2 : Real.sqrt (y ^ 2 + 4 * a) ^ 2 = y ^ 2 + 4 * a :=
      Real.sq_sqrt (by positivity)
    field_simp [hnum_pos.ne']
    nlinarith [hsq2]
  have h_total : ∫ u in Ioi (0 : ℝ), φ' u * Real.exp (-(φ u) ^ 2) = Real.sqrt Real.pi := by
    have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Ioi (0 : ℝ)) (f := φ) (f' := φ') (g := fun y => Real.exp (-y ^ 2))
      measurableSet_Ioi hφ_deriv hφ_inj
    have hg : ∫ x : ℝ, Real.exp (-x ^ 2) = Real.sqrt Real.pi := by
      simpa using integral_gaussian 1
    rw [hφ_image, Measure.restrict_univ, hg] at hch
    rw [hch]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hpos : 0 < φ' u := by dsimp [φ']; positivity
    simp only [smul_eq_mul, abs_of_pos hpos]
  let ψ : ℝ → ℝ := fun u => a / u
  let ψ' : ℝ → ℝ := fun u => -a / u ^ 2
  have hψ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' u) (Ioi 0) u :=
    fun u hu => (hasDerivAt_const_div (a := a) (ne_of_gt hu)).hasDerivWithinAt
  have hψ_inj : InjOn ψ (Ioi 0) := by
    intro x hx y hy hxy
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hy0 : y ≠ 0 := ne_of_gt hy
    have : a / x = a / y := hxy
    field_simp at this
    exact this.symm
  have hψ_image : ψ '' Ioi 0 = Ioi 0 := by
    ext y
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact div_pos ha hx
    · intro hy; refine ⟨a / y, div_pos ha hy, ?_⟩; dsimp [ψ]; field_simp
  have h_inv : ∫ u in Ioi (0 : ℝ), Real.exp (-(φ u) ^ 2) =
      ∫ u in Ioi (0 : ℝ), (a / u ^ 2) * Real.exp (-(φ u) ^ 2) := by
    have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Ioi (0 : ℝ)) (f := ψ) (f' := ψ') (g := fun y => Real.exp (-(φ y) ^ 2))
      measurableSet_Ioi hψ_deriv hψ_inj
    rw [hψ_image] at hch
    rw [hch]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu0 : 0 < u := hu
    have habs : |ψ' u| = a / u ^ 2 := by
      dsimp [ψ']
      rw [abs_div, abs_neg, abs_of_pos ha, abs_of_pos (sq_pos_of_pos hu0)]
    have hφψ : (φ (ψ u)) ^ 2 = (φ u) ^ 2 := by
      dsimp [φ, ψ]
      have : a / u - a / (a / u) = -(u - a / u) := by
        field_simp [ha.ne', hu0.ne']
        ring
      rw [this, neg_sq]
    simp only [smul_eq_mul, habs, hφψ]
  have hint_total : IntegrableOn (fun u => φ' u * Real.exp (-(φ u) ^ 2)) (Ioi 0) := by
    have hg : IntegrableOn (fun y : ℝ => Real.exp (-y ^ 2)) (φ '' Ioi 0) := by
      rw [hφ_image, integrableOn_univ]
      simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    have h1 := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi hφ_deriv hφ_inj (fun y => Real.exp (-y ^ 2))).mp hg
    refine h1.congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hpos : 0 < φ' u := by dsimp [φ']; positivity
    simp only [smul_eq_mul, abs_of_pos hpos]
  have hint1 : IntegrableOn (fun u => Real.exp (-(φ u) ^ 2)) (Ioi 0) := by
    refine hint_total.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact Real.continuous_exp.comp_continuousOn
        (((continuousOn_id.sub (continuousOn_const.div continuousOn_id
          (fun u hu => ne_of_gt hu))).pow 2).neg)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      have hge : 1 ≤ φ' u := by dsimp [φ']; linarith [div_nonneg ha.le (sq_nonneg u)]
      nlinarith [Real.exp_pos (-(φ u) ^ 2)]
  have hint2 : IntegrableOn (fun u => (a / u ^ 2) * Real.exp (-(φ u) ^ 2)) (Ioi 0) := by
    refine hint_total.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact ((continuousOn_const.div (continuousOn_id.pow 2)
        (fun u hu => pow_ne_zero 2 (ne_of_gt hu))).mul
        (Real.continuous_exp.comp_continuousOn
          (((continuousOn_id.sub (continuousOn_const.div continuousOn_id
            (fun u hu => ne_of_gt hu))).pow 2).neg)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hnn : 0 ≤ (a / u ^ 2) * Real.exp (-(φ u) ^ 2) := by positivity
      rw [Real.norm_of_nonneg hnn]
      have hle : a / u ^ 2 ≤ φ' u := by dsimp [φ']; linarith
      nlinarith [Real.exp_pos (-(φ u) ^ 2)]
  have hsum : (∫ u in Ioi (0 : ℝ), Real.exp (-(φ u) ^ 2)) +
      (∫ u in Ioi (0 : ℝ), (a / u ^ 2) * Real.exp (-(φ u) ^ 2)) = Real.sqrt Real.pi := by
    rw [← integral_add hint1 hint2, ← h_total]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    dsimp [φ']
    ring
  linarith

/-- Gaussian subordination identity for `t > 0, r ≥ 0`:
`exp(-t r) = (t / (2 √π)) ∫_{s > 0} s^(-3/2) exp(-t²/(4s) - r² s) ds`. -/
lemma subordination_real {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) :
    Real.exp (-t * r) =
      (t / (2 * Real.sqrt Real.pi)) *
        ∫ s in Ioi (0 : ℝ), s ^ (-(3 : ℝ) / 2) * Real.exp (-t ^ 2 / (4 * s) - r ^ 2 * s) := by
  let ψ : ℝ → ℝ := fun u => t ^ 2 / (4 * u ^ 2)
  let ψ' : ℝ → ℝ := fun u => -t ^ 2 / (2 * u ^ 3)
  have hψ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' u) (Ioi 0) u := by
    intro u hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    have h1 : HasDerivAt (fun x : ℝ => 4 * x ^ 2) (8 * u) u := by
      have h0 := (hasDerivAt_pow 2 u).const_mul 4
      have hd : 4 * (↑(2 : ℕ) * u ^ (2 - 1)) = 8 * u := by norm_num; ring
      rw [hd] at h0
      exact h0
    have h2 : HasDerivAt (fun x : ℝ => (4 * x ^ 2)⁻¹) (-(8 * u) / (4 * u ^ 2) ^ 2) u :=
      h1.inv (by positivity)
    have h3 : HasDerivAt ψ (ψ' u) u := by
      have hmul := h2.const_mul (t ^ 2)
      have hfn : (fun x : ℝ => t ^ 2 * (4 * x ^ 2)⁻¹) = ψ := by ext x; dsimp [ψ]; ring
      have hd : t ^ 2 * (-(8 * u) / (4 * u ^ 2) ^ 2) = ψ' u := by
        dsimp [ψ']; field_simp [hu0]; ring
      rw [hfn, hd] at hmul
      exact hmul
    exact h3.hasDerivWithinAt
  have hψ_inj : InjOn ψ (Ioi 0) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    dsimp [ψ] at hxy
    field_simp [hx0.ne', hy0.ne'] at hxy
    nlinarith
  have hψ_image : ψ '' Ioi 0 = Ioi 0 := by
    ext s
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; dsimp [ψ]; positivity
    · intro hs
      refine ⟨t / (2 * Real.sqrt s), by positivity, ?_⟩
      dsimp [ψ]
      have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
      field_simp [hs.ne', (Real.sqrt_pos.mpr hs).ne']
      rw [hsq]; ring
  have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Ioi (0 : ℝ)) (f := ψ) (f' := ψ')
    (g := fun s => s ^ (-(3 : ℝ) / 2) * Real.exp (-t ^ 2 / (4 * s) - r ^ 2 * s))
    measurableSet_Ioi hψ_deriv hψ_inj
  rw [hψ_image] at hch
  rw [hch]
  have hsimp : ∫ u in Ioi (0 : ℝ), |ψ' u| •
      ((ψ u) ^ (-(3 : ℝ) / 2) * Real.exp (-t ^ 2 / (4 * ψ u) - r ^ 2 * ψ u)) =
      (4 / t) * ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2 - (t * r / 2) ^ 2 / u ^ 2) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu0 : 0 < u := hu
    have habs : |ψ' u| = t ^ 2 / (2 * u ^ 3) := by
      dsimp [ψ']
      rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos ht), abs_of_pos (by positivity)]
    have hpow : (ψ u) ^ (-(3 : ℝ) / 2) = 8 * u ^ 3 / t ^ 3 := by
      dsimp [ψ]
      have hsq : t ^ 2 / (4 * u ^ 2) = (t / (2 * u)) ^ 2 := by ring
      rw [hsq, ← Real.rpow_natCast (t / (2 * u)) 2, ← Real.rpow_mul (by positivity)]
      norm_num
      field_simp [ht.ne', hu0.ne']
      ring
    have hexp : -t ^ 2 / (4 * ψ u) - r ^ 2 * ψ u = -u ^ 2 - (t * r / 2) ^ 2 / u ^ 2 := by
      dsimp [ψ]
      field_simp [ht.ne', hu0.ne']
      ring
    simp only [smul_eq_mul, habs, hpow, hexp]
    field_simp [ht.ne', hu0.ne']
    ring
  rw [hsimp]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  by_cases hr0 : r = 0
  · subst hr0
    simp only [mul_zero, zero_div, zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.exp_zero]
    have hg_ioi : ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2) = Real.sqrt Real.pi / 2 := by
      simpa using integral_gaussian_Ioi 1
    rw [hg_ioi]
    field_simp [ht.ne', hpi_ne]
    ring
  · have ha : 0 < t * r / 2 := div_pos (mul_pos ht (lt_of_le_of_ne hr (Ne.symm hr0))) (by norm_num)
    have hfac : ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2 - (t * r / 2) ^ 2 / u ^ 2) =
        Real.exp (-t * r) * ∫ u in Ioi (0 : ℝ), Real.exp (-(u - (t * r / 2) / u) ^ 2) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only
      rw [← Real.exp_add]
      congr 1
      have hu0 : u ≠ 0 := ne_of_gt hu
      field_simp [hu0]
      ring
    rw [hfac, integral_exp_neg_sub_div_sq ha]
    field_simp [ht.ne', hpi_ne]
    ring

/-- Gamma integral substitution and integrability:
`s ↦ s^(-(n+3)/2) exp(-A/s)` is integrable on `Ioi 0` with integral `A^(-(n+1)/2) Γ((n+1)/2)`. -/
lemma gamma_sub_integrable_and_eq (n : ℕ) {A : ℝ} (hA : 0 < A) :
    IntegrableOn (fun s : ℝ => s ^ (-(((n : ℝ) + 3) / 2)) * Real.exp (-A / s)) (Ioi 0) ∧
    ∫ s in Ioi (0 : ℝ), s ^ (-(((n : ℝ) + 3) / 2)) * Real.exp (-A / s) =
      A ^ (-(((n : ℝ) + 1) / 2)) * Real.Gamma (((n : ℝ) + 1) / 2) := by
  let ψ : ℝ → ℝ := fun u => A / u
  let ψ' : ℝ → ℝ := fun u => -A / u ^ 2
  have hψ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' u) (Ioi 0) u :=
    fun u hu => (hasDerivAt_const_div (a := A) (ne_of_gt hu)).hasDerivWithinAt
  have hψ_inj : InjOn ψ (Ioi 0) := by
    intro x hx y hy hxy
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hy0 : y ≠ 0 := ne_of_gt hy
    have : A / x = A / y := hxy
    field_simp at this
    exact this.symm
  have hψ_image : ψ '' Ioi 0 = Ioi 0 := by
    ext y
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact div_pos hA hx
    · intro hy; refine ⟨A / y, div_pos hA hy, ?_⟩; dsimp [ψ]; field_simp
  have hpt : ∀ u ∈ Ioi (0 : ℝ),
      |ψ' u| • ((ψ u) ^ (-(((n : ℝ) + 3) / 2)) * Real.exp (-A / ψ u)) =
      A ^ (-(((n : ℝ) + 1) / 2)) * (Real.exp (-u) * u ^ (((n : ℝ) + 1) / 2 - 1)) := by
    intro u hu
    have hu0 : 0 < u := hu
    have habs : |ψ' u| = A / u ^ 2 := by
      dsimp [ψ']
      rw [abs_div, abs_neg, abs_of_pos hA, abs_of_pos (sq_pos_of_pos hu0)]
    have hexp : -A / ψ u = -u := by
      dsimp [ψ]; field_simp [hA.ne', hu0.ne']
    have hpow : (A / u ^ 2) * (A / u) ^ (-(((n : ℝ) + 3) / 2)) =
        A ^ (-(((n : ℝ) + 1) / 2)) * u ^ (((n : ℝ) + 1) / 2 - 1) := by
      rw [Real.div_rpow hA.le hu0.le]
      have hA1 : A * A ^ (-(((n : ℝ) + 3) / 2)) = A ^ (-(((n : ℝ) + 1) / 2)) := by
        calc A * A ^ (-(((n : ℝ) + 3) / 2))
            = A ^ (1 : ℝ) * A ^ (-(((n : ℝ) + 3) / 2)) := by rw [Real.rpow_one]
          _ = A ^ (1 + -(((n : ℝ) + 3) / 2)) := (Real.rpow_add hA _ _).symm
          _ = A ^ (-(((n : ℝ) + 1) / 2)) := by congr 1; ring
      have hu1 : (u ^ 2)⁻¹ * (u ^ (-(((n : ℝ) + 3) / 2)))⁻¹ = u ^ (((n : ℝ) + 1) / 2 - 1) := by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_neg hu0.le, ← Real.rpow_neg hu0.le,
          ← Real.rpow_add hu0]
        congr 1; ring
      calc (A / u ^ 2) * (A ^ (-(((n : ℝ) + 3) / 2)) / u ^ (-(((n : ℝ) + 3) / 2)))
          = (A * A ^ (-(((n : ℝ) + 3) / 2))) * ((u ^ 2)⁻¹ * (u ^ (-(((n : ℝ) + 3) / 2)))⁻¹) := by
            ring
        _ = A ^ (-(((n : ℝ) + 1) / 2)) * u ^ (((n : ℝ) + 1) / 2 - 1) := by rw [hA1, hu1]
    simp only [smul_eq_mul, habs, hexp, ψ]
    calc A / u ^ 2 * ((A / u) ^ (-(((n : ℝ) + 3) / 2)) * Real.exp (-u))
        = ((A / u ^ 2) * (A / u) ^ (-(((n : ℝ) + 3) / 2))) * Real.exp (-u) := by ring
      _ = A ^ (-(((n : ℝ) + 1) / 2)) * (Real.exp (-u) * u ^ (((n : ℝ) + 1) / 2 - 1)) := by
          rw [hpow]; ring
  have ha_pos : 0 < ((n : ℝ) + 1) / 2 := by positivity
  have hint_gamma : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (((n : ℝ) + 1) / 2 - 1)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := ((n : ℝ) + 1) / 2 - 1)
      (by linarith) one_pos
    refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_one, mul_comm]
  constructor
  · have hmul : IntegrableOn
        (fun u : ℝ => A ^ (-(((n : ℝ) + 1) / 2)) * (Real.exp (-u) * u ^ (((n : ℝ) + 1) / 2 - 1)))
        (Ioi 0) := hint_gamma.const_mul (A ^ (-(((n : ℝ) + 1) / 2)))
    have h1 := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi hψ_deriv hψ_inj
      (fun s : ℝ => s ^ (-(((n : ℝ) + 3) / 2)) * Real.exp (-A / s))).mpr
      (hmul.congr_fun (fun u hu => (hpt u hu).symm) measurableSet_Ioi)
    rwa [hψ_image] at h1
  · have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Ioi (0 : ℝ)) (f := ψ) (f' := ψ')
      (g := fun s => s ^ (-(((n : ℝ) + 3) / 2)) * Real.exp (-A / s))
      measurableSet_Ioi hψ_deriv hψ_inj
    rw [hψ_image] at hch
    rw [hch, Real.Gamma_eq_integral ha_pos, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi hpt

/-- `n`-dimensional Gaussian Fourier integral on `Space n`. -/
lemma gaussian_fourier_space (n : ℕ) {s : ℝ} (hs : 0 < s) (x : Space n) :
    ∫ ξ : Space n, inversePhase x ξ * Complex.exp (-(s : ℂ) * (‖ξ‖ ^ 2 : ℝ)) =
      ((Real.pi / s) ^ ((n : ℝ) / 2) : ℝ) * Complex.exp (-((‖x‖ ^ 2 / (4 * s) : ℝ) : ℂ)) := by
  have hre : 0 < (s : ℂ).re := by simpa using hs
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hre Complex.I x
  have hlhs : (∫ ξ : Space n, inversePhase x ξ * Complex.exp (-(s : ℂ) * (‖ξ‖ ^ 2 : ℝ))) =
      ∫ v : EuclideanSpace ℝ (Fin n),
        Complex.exp (-(s : ℂ) * (‖v‖ : ℂ) ^ 2 + Complex.I * (⟪x, v⟫_ℝ : ℂ)) := by
    congr 1
    ext ξ
    unfold inversePhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hlhs, h]
  simp only [Fintype.card_fin]
  have h1 : ((Real.pi : ℂ) / (s : ℂ)) ^ ((n : ℂ) / 2) =
      (((Real.pi / s) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
    congr 1
    push_cast
    rfl
  have h2 : Complex.I ^ 2 * (‖x‖ : ℂ) ^ 2 / (4 * (s : ℂ)) =
      -((‖x‖ ^ 2 / (4 * s) : ℝ) : ℂ) := by
    rw [Complex.I_sq]
    push_cast
    ring
  rw [h1, h2]

/-- Real positive case `z = (t : ℂ)` (`t > 0`) of the Poisson kernel Fourier integral. -/
lemma poisson_real (n : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 < t) (x : Space n) :
    poissonKernel n (t : ℂ) ‖x‖ =
      (1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier 1 (t : ℂ) ξ := by
  let cSub : ℝ := t / (2 * Real.sqrt Real.pi)
  let F : Space n → ℝ → ℂ := fun ξ s =>
    inversePhase x ξ * ((s ^ (-(3 : ℝ) / 2) * Real.exp (-t ^ 2 / (4 * s) - ‖ξ‖ ^ 2 * s) : ℝ) : ℂ)
  -- Express integrand via Gaussian subordination
  have hsub (ξ : Space n) :
      inversePhase x ξ * dampedMultiplier 1 (t : ℂ) ξ =
        (cSub : ℂ) * ∫ s in Ioi (0 : ℝ), F ξ s := by
    have hdamp : dampedMultiplier 1 (t : ℂ) ξ = ((Real.exp (-t * ‖ξ‖) : ℝ) : ℂ) := by
      unfold dampedMultiplier
      rw [Real.rpow_one, show -(t : ℂ) * (‖ξ‖ : ℂ) = ((-t * ‖ξ‖ : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
    rw [hdamp, subordination_real ht (norm_nonneg ξ), Complex.ofReal_mul]
    have hofR : ((∫ s in Ioi (0 : ℝ),
        s ^ (-(3 : ℝ) / 2) * Real.exp (-t ^ 2 / (4 * s) - ‖ξ‖ ^ 2 * s) : ℝ) : ℂ) =
        ∫ s in Ioi (0 : ℝ),
          ((s ^ (-(3 : ℝ) / 2) * Real.exp (-t ^ 2 / (4 * s) - ‖ξ‖ ^ 2 * s) : ℝ) : ℂ) := by
      change Complex.ofRealLI (∫ s in Ioi (0 : ℝ), _) = _
      rw [← Complex.ofRealLI.integral_comp_comm]
      rfl
    rw [hofR, ← mul_assoc, mul_comm (inversePhase x ξ) (cSub : ℂ), mul_assoc, ← integral_const_mul]
  -- Joint integrability of F on volume × volume.restrict (Ioi 0)
  have hF_int : Integrable (Function.uncurry F)
      ((volume : Measure (Space n)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    let G : ℝ → Space n → ℝ := fun s ξ =>
      s ^ (-(3 : ℝ) / 2) * Real.exp (-t ^ 2 / (4 * s)) * Real.exp (-s * ‖ξ‖ ^ 2)
    have hG_meas : AEStronglyMeasurable (Function.uncurry G)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Space n))) := by
      have h1 : ContinuousOn (fun p : ℝ × Space n => G p.1 p.2) ((Ioi (0 : ℝ)) ×ˢ univ) := by
        dsimp [G]
        refine ((continuousOn_fst.rpow_const (fun p hp => Or.inl (ne_of_gt hp.1))).mul
          (Real.continuous_exp.comp_continuousOn
            (continuousOn_const.div (continuousOn_const.mul continuousOn_fst)
              (fun p hp => mul_ne_zero (by norm_num) (ne_of_gt hp.1))))).mul
          (Real.continuous_exp.comp_continuousOn
            (continuousOn_fst.neg.mul (continuous_norm.comp continuous_snd |>.pow 2 |>.continuousOn)))
      have hmeas_set : MeasurableSet ((Ioi (0 : ℝ)) ×ˢ (univ : Set (Space n))) :=
        measurableSet_Ioi.prod MeasurableSet.univ
      have hprod_eq : (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Space n)) =
          ((volume : Measure ℝ).prod (volume : Measure (Space n))).restrict ((Ioi (0 : ℝ)) ×ˢ univ) := by
        calc (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Space n))
            = (volume.restrict (Ioi (0 : ℝ))).prod ((volume : Measure (Space n)).restrict univ) := by
                rw [Measure.restrict_univ]
          _ = ((volume : Measure ℝ).prod (volume : Measure (Space n))).restrict ((Ioi (0 : ℝ)) ×ˢ univ) :=
                Measure.prod_restrict _ _
      rw [hprod_eq]
      exact h1.aestronglyMeasurable hmeas_set
    have hG_int : Integrable (Function.uncurry G)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Space n))) := by
      rw [integrable_prod_iff hG_meas]
      constructor
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
        have hgauss : Integrable (fun ξ : Space n => Real.exp (-s * ‖ξ‖ ^ 2)) := by
          have : Nontrivial (Space n) := Module.nontrivial_of_finrank_pos
            (by simpa [finrank_euclideanSpace_fin] using hn : 0 < Module.finrank ℝ (Space n))
          refine (integrable_fun_norm_addHaar (volume : Measure (Space n))
            (f := fun y : ℝ => Real.exp (-s * y ^ 2))).mpr ?_
          have h2 := integrableOn_rpow_mul_exp_neg_mul_sq hs
            (s := ((Module.finrank ℝ (Space n) - 1 : ℕ) : ℝ))
            (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _))
          simpa only [Real.rpow_natCast, smul_eq_mul] using h2
        change Integrable (fun ξ : Space n =>
          s ^ (-(3 : ℝ) / 2) * Real.exp (-t ^ 2 / (4 * s)) * Real.exp (-s * ‖ξ‖ ^ 2)) volume
        exact hgauss.const_mul (s ^ (-(3 : ℝ) / 2) * Real.exp (-t ^ 2 / (4 * s)))
      · have hbase := (gamma_sub_integrable_and_eq n (A := t ^ 2 / 4) (by positivity)).1
        have hbmul : IntegrableOn (fun s : ℝ =>
            Real.pi ^ ((n : ℝ) / 2) * (s ^ (-(((n : ℝ) + 3) / 2)) * Real.exp (-(t ^ 2 / 4) / s)))
            (Ioi 0) := hbase.const_mul (Real.pi ^ ((n : ℝ) / 2))
        refine hbmul.congr_fun (fun s hs => ?_) measurableSet_Ioi
        have hs0 : 0 < s := hs
        have hnn : ∀ ξ : Space n, 0 ≤ G s ξ := fun ξ => by dsimp [G]; positivity
        dsimp only [Function.uncurry]
        simp_rw [Real.norm_of_nonneg (hnn _), G, integral_const_mul,
          GaussianFourier.integral_rexp_neg_mul_sq_norm hs0, finrank_euclideanSpace_fin]
        rw [Real.div_rpow Real.pi_pos.le hs0.le]
        have hspow : s ^ (-(3 : ℝ) / 2) * (s ^ ((n : ℝ) / 2))⁻¹ = s ^ (-(((n : ℝ) + 3) / 2)) := by
          rw [← Real.rpow_neg hs0.le, ← Real.rpow_add hs0]
          congr 1; ring
        have hexp : -t ^ 2 / (4 * s) = -(t ^ 2 / 4) / s := by ring
        rw [hexp]
        calc Real.pi ^ ((n : ℝ) / 2) * (s ^ (-(((n : ℝ) + 3) / 2)) * Real.exp (-(t ^ 2 / 4) / s))
            = Real.pi ^ ((n : ℝ) / 2) * ((s ^ (-(3 : ℝ) / 2) * (s ^ ((n : ℝ) / 2))⁻¹) *
                Real.exp (-(t ^ 2 / 4) / s)) := by rw [hspow]
          _ = s ^ (-(3 : ℝ) / 2) * Real.exp (-(t ^ 2 / 4) / s) *
                (Real.pi ^ ((n : ℝ) / 2) / s ^ ((n : ℝ) / 2)) := by ring
    have hG_swap : Integrable (fun p : Space n × ℝ => G p.2 p.1)
        ((volume : Measure (Space n)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      hG_int.swap
    refine hG_swap.mono' ?_ ?_
    · have hphase : Continuous (fun p : Space n × ℝ => inversePhase x p.1) := by
        unfold inversePhase
        exact Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_fst)))
      have hG_m2 : AEStronglyMeasurable (fun p : Space n × ℝ => G p.2 p.1)
          ((volume : Measure (Space n)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
        hG_swap.aestronglyMeasurable
      refine (hphase.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hG_m2)).congr ?_
      filter_upwards with p
      dsimp [Function.uncurry, F, G]
      congr 2
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · have hae : ∀ᵐ p : Space n × ℝ ∂((volume : Measure (Space n)).prod (volume.restrict (Ioi (0 : ℝ)))),
          p.2 ∈ Ioi (0 : ℝ) :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hae] with p hp
      have hs0 : 0 < p.2 := hp
      dsimp [Function.uncurry, F, G]
      rw [norm_mul, inversePhase, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real]
      have hEq : p.2 ^ (-(3 : ℝ) / 2) * Real.exp (-t ^ 2 / (4 * p.2) - ‖p.1‖ ^ 2 * p.2) =
          p.2 ^ (-(3 : ℝ) / 2) * Real.exp (-t ^ 2 / (4 * p.2)) * Real.exp (-p.2 * ‖p.1‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [hEq, Real.norm_of_nonneg (by positivity)]
  -- Swap integrals and evaluate
  have hswap : ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier 1 (t : ℂ) ξ =
      (cSub : ℂ) * ∫ s in Ioi (0 : ℝ), ∫ ξ : Space n, F ξ s := by
    simp_rw [hsub]
    rw [integral_const_mul, integral_integral_swap hF_int]
  rw [hswap]
  have hinner : ∀ s ∈ Ioi (0 : ℝ),
      ∫ ξ : Space n, F ξ s =
        (((Real.pi ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
          ((s ^ (-(((n : ℝ) + 3) / 2)) * Real.exp (-((t ^ 2 + ‖x‖ ^ 2) / 4) / s) : ℝ) : ℂ)) := by
    intro s hs
    have hs0 : 0 < s := hs
    have hrew : ∀ ξ : Space n, F ξ s =
        ((s ^ (-(3 : ℝ) / 2) * Real.exp (-t ^ 2 / (4 * s)) : ℝ) : ℂ) *
          (inversePhase x ξ * Complex.exp (-(s : ℂ) * (‖ξ‖ ^ 2 : ℝ))) := by
      intro ξ
      dsimp [F]
      have he : Real.exp (-t ^ 2 / (4 * s) - ‖ξ‖ ^ 2 * s) =
          Real.exp (-t ^ 2 / (4 * s)) * Real.exp (-s * ‖ξ‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hce : ((Real.exp (-s * ‖ξ‖ ^ 2) : ℝ) : ℂ) = Complex.exp (-(s : ℂ) * (‖ξ‖ ^ 2 : ℝ)) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [he, ← mul_assoc, Complex.ofReal_mul, hce]
      ring
    simp_rw [hrew]
    rw [integral_const_mul, gaussian_fourier_space n hs0 x]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    congr 1
    rw [Real.div_rpow Real.pi_pos.le hs0.le]
    have hspow : s ^ (-(3 : ℝ) / 2) * (s ^ ((n : ℝ) / 2))⁻¹ = s ^ (-(((n : ℝ) + 3) / 2)) := by
      rw [← Real.rpow_neg hs0.le, ← Real.rpow_add hs0]
      congr 1; ring
    have hexp : Real.exp (-t ^ 2 / (4 * s)) * Real.exp (-(‖x‖ ^ 2 / (4 * s))) =
        Real.exp (-((t ^ 2 + ‖x‖ ^ 2) / 4) / s) := by
      rw [← Real.exp_add]; congr 1; ring
    calc s ^ (-(3 : ℝ) / 2) * Real.exp (-t ^ 2 / (4 * s)) *
          (Real.pi ^ ((n : ℝ) / 2) / s ^ ((n : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / (4 * s))))
        = Real.pi ^ ((n : ℝ) / 2) *
            ((s ^ (-(3 : ℝ) / 2) * (s ^ ((n : ℝ) / 2))⁻¹) *
              (Real.exp (-t ^ 2 / (4 * s)) * Real.exp (-(‖x‖ ^ 2 / (4 * s))))) := by ring
      _ = Real.pi ^ ((n : ℝ) / 2) *
            (s ^ (-(((n : ℝ) + 3) / 2)) * Real.exp (-((t ^ 2 + ‖x‖ ^ 2) / 4) / s)) := by
          rw [hspow, hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
  have hofR2 : (∫ s in Ioi (0 : ℝ),
      ((s ^ (-(((n : ℝ) + 3) / 2)) * Real.exp (-((t ^ 2 + ‖x‖ ^ 2) / 4) / s) : ℝ) : ℂ)) =
      ((∫ s in Ioi (0 : ℝ),
        s ^ (-(((n : ℝ) + 3) / 2)) * Real.exp (-((t ^ 2 + ‖x‖ ^ 2) / 4) / s) : ℝ) : ℂ) := by
    change _ = Complex.ofRealLI (∫ s in Ioi (0 : ℝ), _)
    rw [← Complex.ofRealLI.integral_comp_comm]
    rfl
  rw [hofR2]
  have hA : 0 < (t ^ 2 + ‖x‖ ^ 2) / 4 := by positivity
  rw [(gamma_sub_integrable_and_eq n hA).2]
  unfold poissonKernel
  dsimp only
  have htr : 0 < t ^ 2 + ‖x‖ ^ 2 := by positivity
  have hcpow : ((t : ℂ) ^ (2 : ℕ) + ((‖x‖ ^ 2 : ℝ) : ℂ)) ^ ((((n : ℝ) + 1) / 2 : ℝ) : ℂ) =
      (((t ^ 2 + ‖x‖ ^ 2) ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.ofReal_cpow htr.le]
  rw [hcpow]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  congr 1
  dsimp [cSub]
  have h4 : ((t ^ 2 + ‖x‖ ^ 2) / 4) ^ (-(((n : ℝ) + 1) / 2)) =
      (4 : ℝ) ^ (((n : ℝ) + 1) / 2) / (t ^ 2 + ‖x‖ ^ 2) ^ (((n : ℝ) + 1) / 2) := by
    rw [Real.div_rpow htr.le (by norm_num : (0 : ℝ) ≤ 4),
      Real.rpow_neg htr.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
    field_simp
  have hpow2 : (4 : ℝ) ^ (((n : ℝ) + 1) / 2) = 2 * (2 : ℝ) ^ n := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (2 : ℝ) * (((n : ℝ) + 1) / 2) = (n : ℝ) + 1 by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.rpow_one, mul_comm]
  have hpi : Real.pi ^ (((n : ℝ) + 1) / 2) = Real.sqrt Real.pi * Real.pi ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    congr 1; ring
  have hpi_n : (2 * Real.pi) ^ n = (2 : ℝ) ^ n * Real.pi ^ ((n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2) := by
    rw [mul_pow, ← Real.rpow_natCast Real.pi n, mul_assoc, ← Real.rpow_add Real.pi_pos]
    have : (n : ℝ) / 2 + (n : ℝ) / 2 = (n : ℝ) := by ring
    rw [this]
  rw [h4, hpow2, hpi, hpi_n]
  have hpi_ne : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hsq_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hden_ne : (t ^ 2 + ‖x‖ ^ 2) ^ (((n : ℝ) + 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos htr _).ne'
  field_simp [hpi_ne, hsq_ne, h2n_ne, hden_ne]

/-- For `Re(z) > 0` and real `r`, `z^2 + r^2` lies in the slit plane `ℂ \ (-∞, 0]`. -/
lemma sq_add_ofReal_sq_mem_slitPlane {z : ℂ} (hz : 0 < z.re) (r : ℝ) :
    z ^ 2 + (r ^ 2 : ℝ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, him, mul_zero, sub_zero]
    nlinarith [mul_pos hz hz, mul_self_nonneg r]
  · right
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_im, add_zero]
    have h2 : z.re * z.im + z.im * z.re = 2 * z.re * z.im := by ring
    rw [h2]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hz.ne') him

/-- `z ↦ poissonKernel n z r` is differentiable on the open right half-plane `{z | 0 < z.re}`. -/
lemma differentiableOn_poissonKernel (n : ℕ) (r : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ => poissonKernel n z r) {z : ℂ | 0 < z.re} := by
  intro z hz
  have hslit : z ^ 2 + (r ^ 2 : ℝ) ∈ Complex.slitPlane := sq_add_ofReal_sq_mem_slitPlane hz r
  have hne : z ^ 2 + (r ^ 2 : ℝ) ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hbase : DifferentiableAt ℂ (fun w : ℂ => w ^ (2 : ℕ) + (r ^ 2 : ℝ)) z :=
    (differentiableAt_id.pow 2).add (differentiableAt_const _)
  have hpow : DifferentiableAt ℂ
      (fun w : ℂ => (w ^ (2 : ℕ) + (r ^ 2 : ℝ)) ^ ((((n : ℝ) + 1) / 2 : ℝ) : ℂ)) z :=
    hbase.cpow_const hslit
  have hpow_ne : (z ^ (2 : ℕ) + (r ^ 2 : ℝ)) ^ ((((n : ℝ) + 1) / 2 : ℝ) : ℂ) ≠ 0 :=
    fun h => hne ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have hnum : DifferentiableAt ℂ
      (fun w : ℂ => (Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) : ℝ) * w) z :=
    (differentiableAt_const _).mul differentiableAt_id
  exact (hnum.div hpow hpow_ne).differentiableWithinAt

/-- `z ↦ (1/(2π)^n) ∫ ξ, inversePhase x ξ * dampedMultiplier 1 z ξ` is differentiable on `{z | 0 < z.re}`. -/
lemma differentiableOn_fourierIntegral (n : ℕ) (hn : 0 < n) (x : Space n) :
    DifferentiableOn ℂ
      (fun z : ℂ => (1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier 1 z ξ)
      {z : ℂ | 0 < z.re} := by
  have : Nontrivial (Space n) := Module.nontrivial_of_finrank_pos
    (by simpa [finrank_euclideanSpace_fin] using hn : 0 < Module.finrank ℝ (Space n))
  intro z₀ (hz₀ : 0 < z₀.re)
  let δ : ℝ := z₀.re / 2
  have hδ : 0 < δ := half_pos hz₀
  let s : Set ℂ := Metric.ball z₀ δ
  have hs_nhds : s ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hδ
  have hs_re : ∀ z ∈ s, δ < z.re := by
    intro z hz
    have h1 : ‖z - z₀‖ < δ := by simpa [s, Metric.mem_ball, dist_eq_norm] using hz
    have h2 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
    have h3 := (abs_lt.mp (lt_of_le_of_lt h2 h1)).1
    dsimp [δ] at h3 ⊢
    linarith
  let F : ℂ → Space n → ℂ := fun z ξ => inversePhase x ξ * dampedMultiplier 1 z ξ
  let F' : ℂ → Space n → ℂ := fun z ξ => -(‖ξ‖ : ℂ) * F z ξ
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume : Measure (Space n)) := by
    intro z
    have h1 : Continuous (fun ξ : Space n => inversePhase x ξ) := by
      unfold inversePhase
      exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    have h2 : Continuous (dampedMultiplier (n := n) 1 z) := by
      unfold dampedMultiplier
      exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_norm.rpow_const (fun _ => Or.inr zero_le_one))))
    exact (h1.mul h2).aestronglyMeasurable
  have hF_int : Integrable (F z₀) (volume : Measure (Space n)) := by
    refine Integrable.mono' (g := fun ξ : Space n => Real.exp (-z₀.re * ‖ξ‖)) ?_ (hF_meas z₀) ?_
    · refine (integrable_fun_norm_addHaar (volume : Measure (Space n))
        (f := fun y : ℝ => Real.exp (-z₀.re * y))).mpr ?_
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow
        (s := ((Module.finrank ℝ (Space n) - 1 : ℕ) : ℝ)) (p := 1)
        (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)) one_pos hz₀
      simpa only [Real.rpow_natCast, Real.rpow_one, smul_eq_mul] using h
    · refine Eventually.of_forall fun ξ => ?_
      dsimp [F]
      rw [norm_mul, inversePhase, Complex.norm_exp_I_mul_ofReal, one_mul, dampedMultiplier,
        Real.rpow_one, Complex.norm_exp]
      simp [Complex.mul_re]
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume : Measure (Space n)) :=
    ((Complex.continuous_ofReal.comp continuous_norm).neg.aestronglyMeasurable).mul (hF_meas z₀)
  let bound : Space n → ℝ := fun ξ => ‖ξ‖ * Real.exp (-δ * ‖ξ‖)
  have hbound_int : Integrable bound (volume : Measure (Space n)) := by
    refine (integrable_fun_norm_addHaar (volume : Measure (Space n))
      (f := fun y : ℝ => y * Real.exp (-δ * y))).mpr ?_
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := (Module.finrank ℝ (Space n) : ℝ)) (p := 1)
      (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)) one_pos hδ
    refine h.congr_fun (fun y _ => ?_) measurableSet_Ioi
    have hpos : 0 < Module.finrank ℝ (Space n) := by simpa [finrank_euclideanSpace_fin] using hn
    dsimp only
    simp only [smul_eq_mul, Real.rpow_one, Real.rpow_natCast]
    rw [← mul_assoc]
    congr 1
    rw [← pow_succ, Nat.sub_add_cancel hpos]
  have h_bound : ∀ᵐ ξ ∂(volume : Measure (Space n)), ∀ z ∈ s, ‖F' z ξ‖ ≤ bound ξ := by
    refine Eventually.of_forall fun ξ z hz => ?_
    have hzre : δ < z.re := hs_re z hz
    dsimp [F', F, bound]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg ξ),
      norm_mul, inversePhase, Complex.norm_exp_I_mul_ofReal, one_mul,
      dampedMultiplier, Real.rpow_one, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    gcongr
  have h_diff : ∀ᵐ ξ ∂(volume : Measure (Space n)), ∀ z ∈ s, HasDerivAt (F · ξ) (F' z ξ) z := by
    refine Eventually.of_forall fun ξ z _ => ?_
    dsimp only [F, F', dampedMultiplier]
    simp_rw [Real.rpow_one]
    have h1 : HasDerivAt (fun w : ℂ => -w * (‖ξ‖ : ℂ)) (-(‖ξ‖ : ℂ)) z := by
      simpa using (hasDerivAt_id z).neg.mul_const (‖ξ‖ : ℂ)
    have h2 : HasDerivAt (fun w : ℂ => Complex.exp (-w * (‖ξ‖ : ℂ)))
        (Complex.exp (-z * (‖ξ‖ : ℂ)) * (-(‖ξ‖ : ℂ))) z := h1.cexp
    have h3 := h2.const_mul (inversePhase x ξ)
    have hd : inversePhase x ξ * (Complex.exp (-z * (‖ξ‖ : ℂ)) * -(‖ξ‖ : ℂ)) =
        -(‖ξ‖ : ℂ) * (inversePhase x ξ * Complex.exp (-z * (‖ξ‖ : ℂ))) := by ring
    rw [hd] at h3
    exact h3
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff).2
  exact (hd.const_mul ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ)).differentiableAt.differentiableWithinAt

end

end MO109443H3

theorem OMA.solution : OMA.R_mo_109443_R1.H3 := by
  intro n hn z hz x
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      intro a ha b hb s t hs ht hst
      change 0 < a.re at ha
      change 0 < b.re at hb
      change 0 < (s • a + t • b).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      by_cases hs0 : s = 0
      · subst hs0; simp at hst; subst hst; simpa using hb
      · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        nlinarith [mul_pos hspos ha, mul_nonneg ht (le_of_lt hb)]
    exact hconv.isPreconnected
  let LHS : ℂ → ℂ := fun w => OMA.S_mo_109443.poissonKernel n w ‖x‖
  let RHS : ℂ → ℂ := fun w => (1 / (2 * Real.pi) ^ n : ℝ) *
    ∫ ξ : OMA.S_mo_109443.Space n,
      OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier 1 w ξ
  have hL : AnalyticOnNhd ℂ LHS U :=
    (MO109443H3.differentiableOn_poissonKernel n ‖x‖).analyticOnNhd hU_open
  have hR : AnalyticOnNhd ℂ RHS U :=
    (MO109443H3.differentiableOn_fourierIntegral n hn x).analyticOnNhd hU_open
  have hfreq : ∃ᶠ w in nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ, LHS w = RHS w := by
    rw [Filter.frequently_iff]
    intro S hS
    rw [mem_nhdsWithin] at hS
    obtain ⟨V, hV_open, h1V, hVS⟩ := hS
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open 1 h1V
    let t : ℝ := 1 + ε / 2
    have ht_pos : 0 < t := by dsimp [t]; linarith
    refine ⟨(t : ℂ), hVS ⟨hball ?_, ?_⟩, MO109443H3.poisson_real n hn ht_pos x⟩
    · simp only [Metric.mem_ball, dist_eq_norm, t]
      have hsub : ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, t]
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
  have h1U : (1 : ℂ) ∈ U := by simp [U]
  exact hL.eqOn_of_preconnected_of_frequently_eq hR hU_conn h1U hfreq hz
