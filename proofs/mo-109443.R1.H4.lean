import OMAReductions.R_mo_109443_R1
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

-- Step mo-109443.R1.H4: hypothesis H4 of reduction mo-109443.R1
-- Credit: @josephabickel

namespace MO109443H4

open OMA.S_mo_109443 Filter MeasureTheory Set
open scoped SchwartzMap Topology InnerProductSpace

noncomputable section

/-! ### Part 1: Gautschi inequality & super-exponential summability of both series -/

/-- Elementary concavity bound: `t^δ ≤ δ * t + (1 - δ)` for `0 ≤ δ ≤ 1` and `t > 0`. -/
lemma rpow_le_linear {δ t : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (ht : 0 < t) :
    t ^ δ ≤ δ * t + (1 - δ) := by
  let g : ℝ → ℝ := fun s => δ * s + (1 - δ) - s ^ δ
  have hg_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt g (δ - δ * s ^ (δ - 1)) s := by
    intro s hs
    have h1 : HasDerivAt (fun x : ℝ => δ * x + (1 - δ)) δ s := by
      simpa using ((hasDerivAt_id s).const_mul δ).add_const (1 - δ)
    have h2 : HasDerivAt (fun x : ℝ => x ^ δ) (δ * s ^ (δ - 1)) s := by
      simpa using Real.hasDerivAt_rpow_const (p := δ) (Or.inl (ne_of_gt hs))
    exact h1.sub h2
  have hg1 : g 1 = 0 := by simp [g]
  suffices h0 : 0 ≤ g t by dsimp [g] at h0; linarith
  rcases le_total t 1 with ht1 | h1t
  · have hanti : AntitoneOn g (Ioc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
      · exact fun s hs => (hg_deriv s hs.1).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Ioc] at hs
        exact (hg_deriv s hs.1).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ioc] at hs
        rw [(hg_deriv s hs.1).deriv]
        have hge : 1 ≤ s ^ (δ - 1) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs.1 hs.2.le (by linarith)
        nlinarith
    rw [← hg1]
    exact hanti ⟨ht, ht1⟩ ⟨zero_lt_one, le_rfl⟩ ht1
  · have hmono : MonotoneOn g (Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      · exact fun s hs => (hg_deriv s (mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one hs))).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        exact (hg_deriv s (mem_Ioi.mpr (lt_trans zero_lt_one hs))).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        rw [(hg_deriv s (mem_Ioi.mpr (lt_trans zero_lt_one hs))).deriv]
        have hle : s ^ (δ - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hs.le (by linarith)
        nlinarith
    rw [← hg1]
    exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr h1t) h1t

/-- Gautschi upper bound: `Γ(x + δ) ≤ x ^ δ * Γ(x)` for `x > 0` and `0 ≤ δ ≤ 1`. -/
lemma gamma_add_le_rpow_mul_gamma {x δ : ℝ} (hx : 0 < x) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Real.Gamma (x + δ) ≤ x ^ δ * Real.Gamma x := by
  have hxδ : 0 < x + δ := by linarith
  have hx1 : 0 < x + 1 := by linarith
  rw [Real.Gamma_eq_integral hxδ]
  have hint_fn (a : ℝ) (ha : 0 < a) :
      IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (a - 1)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := a - 1) (by linarith) one_pos
    refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
    dsimp only; rw [Real.rpow_one, mul_comm]
  have h1 := hint_fn (x + δ) hxδ
  have h2 := (hint_fn (x + 1) hx1).const_mul (δ * x ^ (δ - 1))
  have h3 := (hint_fn x hx).const_mul ((1 - δ) * x ^ δ)
  have hle_int : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (x + δ - 1) ≤
      ∫ u in Ioi (0 : ℝ), (δ * x ^ (δ - 1) * (Real.exp (-u) * u ^ (x + 1 - 1)) +
        (1 - δ) * x ^ δ * (Real.exp (-u) * u ^ (x - 1))) := by
    refine setIntegral_mono_on h1 (h2.add h3) measurableSet_Ioi fun u (hu : 0 < u) => ?_
    have hlin := rpow_le_linear hδ0 hδ1 (div_pos hu hx)
    have hux : u ^ δ ≤ δ * x ^ (δ - 1) * u + (1 - δ) * x ^ δ := by
      have hmul := mul_le_mul_of_nonneg_right hlin (Real.rpow_pos_of_pos hx δ).le
      rw [Real.div_rpow hu.le hx.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx δ).ne'] at hmul
      have hxpow : x ^ δ / x = x ^ (δ - 1) := by
        rw [Real.rpow_sub hx, Real.rpow_one]
      calc u ^ δ ≤ (δ * (u / x) + (1 - δ)) * x ^ δ := hmul
        _ = δ * (x ^ δ / x) * u + (1 - δ) * x ^ δ := by ring
        _ = δ * x ^ (δ - 1) * u + (1 - δ) * x ^ δ := by rw [hxpow]
    have hfac : 0 ≤ Real.exp (-u) * u ^ (x - 1) := by positivity
    have hpow1 : u ^ (x + δ - 1) = u ^ (x - 1) * u ^ δ := by
      rw [← Real.rpow_add hu]; congr 1; ring
    have hpow2 : u ^ (x + 1 - 1) = u ^ (x - 1) * u := by
      rw [show u ^ (x - 1) * u = u ^ (x - 1) * u ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hu]; congr 1; ring
    rw [hpow1, hpow2]
    nlinarith
  have heq_rhs : ∫ u in Ioi (0 : ℝ), (δ * x ^ (δ - 1) * (Real.exp (-u) * u ^ (x + 1 - 1)) +
      (1 - δ) * x ^ δ * (Real.exp (-u) * u ^ (x - 1))) = x ^ δ * Real.Gamma x := by
    rw [integral_add h2 h3, integral_const_mul, integral_const_mul,
      ← Real.Gamma_eq_integral hx1, ← Real.Gamma_eq_integral hx, Real.Gamma_add_one hx.ne']
    have hxpow : x ^ (δ - 1) * x = x ^ δ := by
      rw [Real.rpow_sub hx, Real.rpow_one, div_mul_cancel₀ _ hx.ne']
    calc δ * x ^ (δ - 1) * (x * Real.Gamma x) + (1 - δ) * x ^ δ * Real.Gamma x
        = δ * (x ^ (δ - 1) * x) * Real.Gamma x + (1 - δ) * x ^ δ * Real.Gamma x := by ring
      _ = δ * x ^ δ * Real.Gamma x + (1 - δ) * x ^ δ * Real.Gamma x := by rw [hxpow]
      _ = x ^ δ * Real.Gamma x := by ring
  exact hle_int.trans_eq heq_rhs

/-- Gautschi upper bound for `0 ≤ δ ≤ 2`: `Γ(x + δ) ≤ (x + 1) ^ δ * Γ(x)` for `x > 0`. -/
lemma gamma_add_le_rpow_succ_mul_gamma {x δ : ℝ} (hx : 0 < x) (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) :
    Real.Gamma (x + δ) ≤ (x + 1) ^ δ * Real.Gamma x := by
  by_cases hδ1 : δ ≤ 1
  · calc Real.Gamma (x + δ) ≤ x ^ δ * Real.Gamma x := gamma_add_le_rpow_mul_gamma hx hδ0 hδ1
      _ ≤ (x + 1) ^ δ * Real.Gamma x :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le (by linarith) hδ0)
            (Real.Gamma_pos_of_pos hx).le
  · push_neg at hδ1
    have hx1 : 0 < x + 1 := by linarith
    have hstep : Real.Gamma ((x + 1) + (δ - 1)) ≤ (x + 1) ^ (δ - 1) * Real.Gamma (x + 1) :=
      gamma_add_le_rpow_mul_gamma hx1 (by linarith) (by linarith)
    rw [show (x + 1) + (δ - 1) = x + δ by ring, Real.Gamma_add_one hx.ne'] at hstep
    have hpow : (x + 1) ^ (δ - 1) * (x + 1) = (x + 1) ^ δ := by
      rw [Real.rpow_sub hx1, Real.rpow_one, div_mul_cancel₀ _ hx1.ne']
    have hgp : 0 ≤ Real.Gamma x := (Real.Gamma_pos_of_pos hx).le
    have hxp : 0 ≤ (x + 1) ^ (δ - 1) := (Real.rpow_pos_of_pos hx1 _).le
    calc Real.Gamma (x + δ) ≤ (x + 1) ^ (δ - 1) * (x * Real.Gamma x) := hstep
      _ ≤ (x + 1) ^ (δ - 1) * ((x + 1) * Real.Gamma x) := by nlinarith
      _ = ((x + 1) ^ (δ - 1) * (x + 1)) * Real.Gamma x := by ring
      _ = (x + 1) ^ δ * Real.Gamma x := by rw [hpow]

/-- Complex power norm identity for real exponent: `‖z ^ (-a : ℂ)‖ = ‖z‖ ^ (-a)` for `z ≠ 0`. -/
lemma norm_cpow_neg_real {z : ℂ} (hz : z ≠ 0) (a : ℝ) :
    ‖z ^ (-(a : ℂ))‖ = ‖z‖ ^ (-a) := by
  rw [Complex.norm_cpow_of_ne_zero hz]
  simp

/-- Dominating real sequence for `radialTermAbove` with `R ≥ 0` and `δ > 0` (`‖z‖ ≥ δ`). -/
def aboveBound (n : ℕ) (q R δ : ℝ) (k : ℕ) : ℝ :=
  let a : ℝ := ((n : ℝ) + 2 * (k : ℝ)) / q
  let c : ℝ := 2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q)
  c * (R ^ 2 / 4) ^ k * Real.Gamma a /
    ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k)) * δ ^ (-a)

lemma aboveBound_nonneg {n : ℕ} (hn : 0 < n) {q R δ : ℝ} (hq : 0 < q) (hδ : 0 < δ) (k : ℕ) :
    0 ≤ aboveBound n q R δ k := by
  dsimp only [aboveBound]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < ((n : ℝ) + 2 * (k : ℝ)) / q := by positivity
  have hg1 : 0 < Real.Gamma (((n : ℝ) + 2 * (k : ℝ)) / q) := Real.Gamma_pos_of_pos ha
  have hg2 : 0 < Real.Gamma ((n : ℝ) / 2 + k) := Real.Gamma_pos_of_pos (by positivity)
  have hpi : 0 < Real.pi ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hδp : 0 < δ ^ (-(((n : ℝ) + 2 * (k : ℝ)) / q)) := Real.rpow_pos_of_pos hδ _
  positivity

lemma norm_radialTermAbove_le {n : ℕ} (hn : 0 < n) {q R δ r : ℝ} (hq : 0 < q) (hδ : 0 < δ)
    (hr0 : 0 ≤ r) (hrR : r ≤ R) {z : ℂ} (hz : δ ≤ ‖z‖) (k : ℕ) :
    ‖radialTermAbove n q z r k‖ ≤ aboveBound n q R δ k := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ hz)
  unfold radialTermAbove aboveBound
  dsimp only
  rw [norm_mul, Complex.norm_real, norm_cpow_neg_real hz0]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha_pos : 0 < ((n : ℝ) + 2 * (k : ℝ)) / q := by positivity
  have hc_pos : 0 < 2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q) := by
    have : 0 < Real.pi ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
    positivity
  have hg1_pos : 0 < Real.Gamma (((n : ℝ) + 2 * (k : ℝ)) / q) := Real.Gamma_pos_of_pos ha_pos
  have hg2_pos : 0 < Real.Gamma ((n : ℝ) / 2 + k) := Real.Gamma_pos_of_pos (by positivity)
  have hden_pos : 0 < (k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k) := by positivity
  have hnorm_real : ‖2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q) * (-r ^ 2 / 4) ^ k *
      Real.Gamma (((n : ℝ) + 2 * (k : ℝ)) / q) /
      ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k))‖ =
      2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q) * (r ^ 2 / 4) ^ k *
      Real.Gamma (((n : ℝ) + 2 * (k : ℝ)) / q) /
      ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k)) := by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos hc_pos,
      abs_of_pos hg1_pos, abs_of_pos hden_pos, show -r ^ 2 / 4 = -(r ^ 2 / 4) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
  rw [hnorm_real]
  have hpow_r : (r ^ 2 / 4) ^ k ≤ (R ^ 2 / 4) ^ k :=
    pow_le_pow_left₀ (by positivity) (by gcongr) k
  have hpow_z : ‖z‖ ^ (-(((n : ℝ) + 2 * (k : ℝ)) / q)) ≤ δ ^ (-(((n : ℝ) + 2 * (k : ℝ)) / q)) :=
    Real.rpow_le_rpow_of_nonpos hδ hz (neg_nonpos.mpr ha_pos.le)
  have hfac1 : 2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q) * (r ^ 2 / 4) ^ k *
      Real.Gamma (((n : ℝ) + 2 * (k : ℝ)) / q) /
      ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k)) ≤
      2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q) * (R ^ 2 / 4) ^ k *
      Real.Gamma (((n : ℝ) + 2 * (k : ℝ)) / q) /
      ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k)) := by
    gcongr
  exact mul_le_mul hfac1 hpow_z (Real.rpow_nonneg (norm_nonneg z) _)
    (by positivity)

/-- Super-exponential summability of `aboveBound` when `1 < q`. -/
lemma summable_aboveBound {n : ℕ} (hn : 0 < n) {q R δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) :
    Summable (aboveBound n q R δ) := by
  have hq0 : 0 < q := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- Show ratio aboveBound (k+1) ≤ (1/2) * aboveBound k eventually
  let M : ℝ := (R ^ 2 / 4) * δ ^ (-(2 / q))
  have hM : 0 ≤ M := by
    have : 0 < δ ^ (-(2 / q)) := Real.rpow_pos_of_pos hδ _
    dsimp [M]; positivity
  have hratio : ∀ k : ℕ, aboveBound n q R δ (k + 1) ≤
      (M * ((((n : ℝ) + 2 * (k : ℝ)) / q + 1) ^ (2 / q) / ((k + 1 : ℝ) * ((n : ℝ) / 2 + k)))) *
        aboveBound n q R δ k := by
    intro k
    dsimp only [aboveBound]
    have ha_pos : 0 < ((n : ℝ) + 2 * (k : ℝ)) / q := by positivity
    have h2q0 : 0 ≤ 2 / q := by positivity
    have h2q2 : 2 / q ≤ 2 := by rw [div_le_iff₀ hq0]; linarith
    have ha_succ : ((n : ℝ) + 2 * ((k + 1 : ℕ) : ℝ)) / q = ((n : ℝ) + 2 * (k : ℝ)) / q + 2 / q := by
      push_cast; ring
    have hG1 : Real.Gamma (((n : ℝ) + 2 * ((k + 1 : ℕ) : ℝ)) / q) ≤
        (((n : ℝ) + 2 * (k : ℝ)) / q + 1) ^ (2 / q) * Real.Gamma (((n : ℝ) + 2 * (k : ℝ)) / q) := by
      rw [ha_succ]
      exact gamma_add_le_rpow_succ_mul_gamma ha_pos h2q0 h2q2
    have hG2 : Real.Gamma ((n : ℝ) / 2 + ((k + 1 : ℕ) : ℝ)) =
        ((n : ℝ) / 2 + k) * Real.Gamma ((n : ℝ) / 2 + k) := by
      rw [show (n : ℝ) / 2 + ((k + 1 : ℕ) : ℝ) = ((n : ℝ) / 2 + k) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    have hfact : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hδpow : δ ^ (-(((n : ℝ) + 2 * ((k + 1 : ℕ) : ℝ)) / q)) =
        δ ^ (-(2 / q)) * δ ^ (-(((n : ℝ) + 2 * (k : ℝ)) / q)) := by
      rw [ha_succ, neg_add, Real.rpow_add hδ, mul_comm]
    have hRpow : (R ^ 2 / 4) ^ (k + 1) = (R ^ 2 / 4) * (R ^ 2 / 4) ^ k := by
      rw [pow_succ, mul_comm]
    rw [hG2, hfact, hδpow, hRpow]
    have hc_pos : 0 < 2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q) := by
      have : 0 < Real.pi ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
      positivity
    have hδ1 : 0 < δ ^ (-(((n : ℝ) + 2 * (k : ℝ)) / q)) := Real.rpow_pos_of_pos hδ _
    have hδ2 : 0 < δ ^ (-(2 / q)) := Real.rpow_pos_of_pos hδ _
    have hg2 : 0 < Real.Gamma ((n : ℝ) / 2 + k) := Real.Gamma_pos_of_pos (by positivity)
    have hfac_pos : 0 < (k.factorial : ℝ) := by positivity
    have hk1_pos : 0 < (k + 1 : ℝ) := by positivity
    have hnk_pos : 0 < (n : ℝ) / 2 + k := by positivity
    have hmul := mul_le_mul_of_nonneg_left hG1
      (show 0 ≤ 2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q) * ((R ^ 2 / 4) * (R ^ 2 / 4) ^ k) by positivity)
    have hdiv := div_le_div_of_nonneg_right hmul
      (show 0 ≤ (k + 1 : ℝ) * (k.factorial : ℝ) * (((n : ℝ) / 2 + k) * Real.Gamma ((n : ℝ) / 2 + k)) by positivity)
    have hfin := mul_le_mul_of_nonneg_right hdiv (mul_pos hδ2 hδ1).le
    refine hfin.trans_eq ?_
    dsimp only [M]
    field_simp [hk1_pos.ne', hnk_pos.ne', hfac_pos.ne', hg2.ne']
  -- Show the ratio factor tends to 0 as k → ∞ (since 2/q < 2)
  have htend : Tendsto (fun k : ℕ =>
      M * ((((n : ℝ) + 2 * (k : ℝ)) / q + 1) ^ (2 / q) / ((k + 1 : ℝ) * ((n : ℝ) / 2 + k))))
      atTop (𝓝 0) := by
    let α : ℝ := 2 - 2 / q
    have hα : 0 < α := by
      dsimp [α]
      have : 2 / q < 2 := by rw [div_lt_iff₀ hq0]; linarith
      linarith
    have hbase : Tendsto (fun k : ℕ => ((k + 1 : ℝ) ^ (-α))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (tendsto_rpow_neg_atTop hα).comp h1
    let C : ℝ := 2 * M * ((n : ℝ) / q + 2 / q + 1) ^ (2 / q)
    have hC_tend : Tendsto (fun k : ℕ => C * ((k + 1 : ℝ) ^ (-α))) atTop (𝓝 0) := by
      simpa using hbase.const_mul C
    refine squeeze_zero_norm' ?_ hC_tend
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ k + 1)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hnum_le : ((n : ℝ) + 2 * (k : ℝ)) / q + 1 ≤ ((n : ℝ) / q + 2 / q + 1) * ((k : ℝ) + 1) := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hnq : (0 : ℝ) ≤ (n : ℝ) / q := by positivity
      have h2q : (0 : ℝ) ≤ 2 / q := by positivity
      have heq : ((n : ℝ) + 2 * (k : ℝ)) / q + 1 = (n : ℝ) / q + (2 / q) * k + 1 := by ring
      rw [heq]
      nlinarith
    have hpow_le : (((n : ℝ) + 2 * (k : ℝ)) / q + 1) ^ (2 / q) ≤
        ((n : ℝ) / q + 2 / q + 1) ^ (2 / q) * ((k : ℝ) + 1) ^ (2 / q) := by
      rw [← Real.mul_rpow (by positivity) hk1_pos.le]
      exact Real.rpow_le_rpow (by positivity) hnum_le (by positivity)
    have hden_ge : ((k : ℝ) + 1) ^ (2 : ℝ) / 2 ≤ ((k : ℝ) + 1) * ((n : ℝ) / 2 + k) := by
      rw [show ((k : ℝ) + 1) ^ (2 : ℝ) = ((k : ℝ) + 1) * ((k : ℝ) + 1) by
        rw [Real.rpow_two, sq]]
      have hnk : ((k : ℝ) + 1) / 2 ≤ (n : ℝ) / 2 + k := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      nlinarith
    have hnn : 0 ≤ M * ((((n : ℝ) + 2 * (k : ℝ)) / q + 1) ^ (2 / q) /
        (((k : ℝ) + 1) * ((n : ℝ) / 2 + k))) := by positivity
    rw [Real.norm_of_nonneg hnn]
    have hdiv_le : (((n : ℝ) + 2 * (k : ℝ)) / q + 1) ^ (2 / q) /
        (((k : ℝ) + 1) * ((n : ℝ) / 2 + k)) ≤
        2 * ((n : ℝ) / q + 2 / q + 1) ^ (2 / q) * ((k : ℝ) + 1) ^ (-α) := by
      have hden_pos : 0 < ((k : ℝ) + 1) ^ (2 : ℝ) / 2 := by positivity
      have h1 : (((n : ℝ) + 2 * (k : ℝ)) / q + 1) ^ (2 / q) /
          (((k : ℝ) + 1) * ((n : ℝ) / 2 + k)) ≤
          (((n : ℝ) / q + 2 / q + 1) ^ (2 / q) * ((k : ℝ) + 1) ^ (2 / q)) /
          (((k : ℝ) + 1) ^ (2 : ℝ) / 2) :=
        div_le_div₀ (by positivity) hpow_le hden_pos hden_ge
      refine h1.trans_eq ?_
      have hsub : ((k : ℝ) + 1) ^ (2 / q) / ((k : ℝ) + 1) ^ (2 : ℝ) = ((k : ℝ) + 1) ^ (-α) := by
        rw [← Real.rpow_sub hk1_pos]; congr 1; dsimp [α]; ring
      rw [← hsub]
      ring
    calc M * ((((n : ℝ) + 2 * (k : ℝ)) / q + 1) ^ (2 / q) / (((k : ℝ) + 1) * ((n : ℝ) / 2 + k)))
        ≤ M * (2 * ((n : ℝ) / q + 2 / q + 1) ^ (2 / q) * ((k : ℝ) + 1) ^ (-α)) :=
          mul_le_mul_of_nonneg_left hdiv_le hM
      _ = C * ((k : ℝ) + 1) ^ (-α) := by dsimp [C]; ring
  -- Conclude summable by geometric tail comparison
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  have hstep : ∀ m : ℕ, aboveBound n q R δ (N + m) ≤ (1 / 2 : ℝ) ^ m * aboveBound n q R δ N := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hm := hratio (N + m)
      have hlt := hN (N + m) (Nat.le_add_right N m)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      have hnn := aboveBound_nonneg hn hq0 hδ (R := R) (N + m)
      calc aboveBound n q R δ (N + (m + 1))
          = aboveBound n q R δ ((N + m) + 1) := by rw [add_assoc]
        _ ≤ (M * ((((n : ℝ) + 2 * ((N + m : ℕ) : ℝ)) / q + 1) ^ (2 / q) /
              (((N + m : ℕ) + 1 : ℝ) * ((n : ℝ) / 2 + (N + m : ℕ))))) *
              aboveBound n q R δ (N + m) := hm
        _ ≤ (1 / 2 : ℝ) * aboveBound n q R δ (N + m) := mul_le_mul_of_nonneg_right hlt.le hnn
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * aboveBound n q R δ N) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (m + 1) * aboveBound n q R δ N := by rw [pow_succ]; ring
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le
    (fun m => aboveBound_nonneg hn hq0 hδ (R := R) (m + N))
    (fun m => by rw [add_comm]; exact hstep m)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_right _)


/-- Dominating real sequence for `radialTermBelow` with `0 < r₀ ≤ r` and `‖z‖ ≤ Z`. -/
def belowBound (n : ℕ) (q r₀ Z : ℝ) (k : ℕ) : ℝ :=
  let b : ℝ := q * (k : ℝ) / 2
  Real.Gamma (1 + b) * Real.Gamma ((n : ℝ) / 2 + b) * (4 : ℝ) ^ b /
    (Real.pi ^ ((n : ℝ) / 2 + 1) * (k.factorial : ℝ) * r₀ ^ ((n : ℝ) + 2 * b)) * Z ^ k

lemma belowBound_nonneg {n : ℕ} (hn : 0 < n) {q r₀ Z : ℝ} (hq : 0 < q) (hr₀ : 0 < r₀)
    (hZ : 0 ≤ Z) (k : ℕ) : 0 ≤ belowBound n q r₀ Z k := by
  dsimp only [belowBound]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 ≤ q * (k : ℝ) / 2 := by positivity
  have hg1 : 0 < Real.Gamma (1 + q * (k : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hg2 : 0 < Real.Gamma ((n : ℝ) / 2 + q * (k : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h4 : 0 < (4 : ℝ) ^ (q * (k : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hpi : 0 < Real.pi ^ ((n : ℝ) / 2 + 1) := Real.rpow_pos_of_pos Real.pi_pos _
  have hr : 0 < r₀ ^ ((n : ℝ) + 2 * (q * (k : ℝ) / 2)) := Real.rpow_pos_of_pos hr₀ _
  positivity

lemma norm_radialTermBelow_le {n : ℕ} (hn : 0 < n) {q r₀ Z r : ℝ} (hq : 0 < q) (hr₀ : 0 < r₀)
    (hr : r₀ ≤ r) {z : ℂ} (hz : ‖z‖ ≤ Z) (k : ℕ) :
    ‖radialTermBelow n q z r k‖ ≤ belowBound n q r₀ Z k := by
  have hZ : 0 ≤ Z := (norm_nonneg z).trans hz
  have hr_pos : 0 < r := lt_of_lt_of_le hr₀ hr
  unfold radialTermBelow belowBound
  dsimp only
  rw [norm_mul, Complex.norm_real, norm_pow, norm_neg]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 ≤ q * (k : ℝ) / 2 := by positivity
  have hg1 : 0 < Real.Gamma (1 + q * (k : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hg2 : 0 < Real.Gamma ((n : ℝ) / 2 + q * (k : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h4 : 0 < (4 : ℝ) ^ (q * (k : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hpi : 0 < Real.pi ^ ((n : ℝ) / 2 + 1) := Real.rpow_pos_of_pos Real.pi_pos _
  have hrr : 0 < r ^ ((n : ℝ) + 2 * (q * (k : ℝ) / 2)) := Real.rpow_pos_of_pos hr_pos _
  have hrr0 : 0 < r₀ ^ ((n : ℝ) + 2 * (q * (k : ℝ) / 2)) := Real.rpow_pos_of_pos hr₀ _
  have hden_pos : 0 < Real.pi ^ ((n : ℝ) / 2 + 1) * (k.factorial : ℝ) *
      r ^ ((n : ℝ) + 2 * (q * (k : ℝ) / 2)) := by positivity
  have hsin : |-Real.sin (Real.pi * (q * (k : ℝ) / 2))| ≤ 1 := by
    rw [abs_neg]; exact Real.abs_sin_le_one _
  have hnorm_c : ‖-Real.sin (Real.pi * (q * (k : ℝ) / 2)) * Real.Gamma (1 + q * (k : ℝ) / 2) *
      Real.Gamma ((n : ℝ) / 2 + q * (k : ℝ) / 2) * (4 : ℝ) ^ (q * (k : ℝ) / 2) /
      (Real.pi ^ ((n : ℝ) / 2 + 1) * (k.factorial : ℝ) *
        r ^ ((n : ℝ) + 2 * (q * (k : ℝ) / 2)))‖ ≤
      Real.Gamma (1 + q * (k : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + q * (k : ℝ) / 2) *
        (4 : ℝ) ^ (q * (k : ℝ) / 2) /
      (Real.pi ^ ((n : ℝ) / 2 + 1) * (k.factorial : ℝ) *
        r₀ ^ ((n : ℝ) + 2 * (q * (k : ℝ) / 2))) := by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hg1, abs_of_pos hg2,
      abs_of_pos h4, abs_of_pos hden_pos]
    have hnum_le : |-Real.sin (Real.pi * (q * (k : ℝ) / 2))| * Real.Gamma (1 + q * (k : ℝ) / 2) *
        Real.Gamma ((n : ℝ) / 2 + q * (k : ℝ) / 2) * (4 : ℝ) ^ (q * (k : ℝ) / 2) ≤
        Real.Gamma (1 + q * (k : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + q * (k : ℝ) / 2) *
          (4 : ℝ) ^ (q * (k : ℝ) / 2) := by
      have h1 : |-Real.sin (Real.pi * (q * (k : ℝ) / 2))| * Real.Gamma (1 + q * (k : ℝ) / 2) ≤
          1 * Real.Gamma (1 + q * (k : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hsin hg1.le
      rw [one_mul] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 hg2.le
      exact mul_le_mul_of_nonneg_right h2 h4.le
    have hrpow_le : r₀ ^ ((n : ℝ) + 2 * (q * (k : ℝ) / 2)) ≤
        r ^ ((n : ℝ) + 2 * (q * (k : ℝ) / 2)) :=
      Real.rpow_le_rpow hr₀.le hr (by positivity)
    have hden_le : Real.pi ^ ((n : ℝ) / 2 + 1) * (k.factorial : ℝ) *
        r₀ ^ ((n : ℝ) + 2 * (q * (k : ℝ) / 2)) ≤
        Real.pi ^ ((n : ℝ) / 2 + 1) * (k.factorial : ℝ) *
        r ^ ((n : ℝ) + 2 * (q * (k : ℝ) / 2)) := by
      gcongr
    exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_le
  exact mul_le_mul hnorm_c (pow_le_pow_left₀ (norm_nonneg z) hz k) (pow_nonneg (norm_nonneg z) k)
    (by positivity)

/-- Super-exponential summability of `belowBound` when `0 < q < 1`. -/
lemma summable_belowBound {n : ℕ} (hn : 0 < n) {q r₀ Z : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hr₀ : 0 < r₀) (hZ : 0 ≤ Z) : Summable (belowBound n q r₀ Z) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let M : ℝ := (4 : ℝ) ^ (q / 2) * Z / r₀ ^ q
  have hM : 0 ≤ M := by
    have : 0 < (4 : ℝ) ^ (q / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have : 0 < r₀ ^ q := Real.rpow_pos_of_pos hr₀ _
    dsimp [M]; positivity
  have hratio : ∀ k : ℕ, belowBound n q r₀ Z (k + 1) ≤
      (M * ((1 + q * (k : ℝ) / 2) ^ (q / 2) * ((n : ℝ) / 2 + q * (k : ℝ) / 2) ^ (q / 2) /
        (k + 1 : ℝ))) * belowBound n q r₀ Z k := by
    intro k
    dsimp only [belowBound]
    have hb_succ : q * ((k + 1 : ℕ) : ℝ) / 2 = q * (k : ℝ) / 2 + q / 2 := by push_cast; ring
    have hq2_0 : 0 ≤ q / 2 := by linarith
    have hq2_1 : q / 2 ≤ 1 := by linarith
    have hG1 : Real.Gamma (1 + q * ((k + 1 : ℕ) : ℝ) / 2) ≤
        (1 + q * (k : ℝ) / 2) ^ (q / 2) * Real.Gamma (1 + q * (k : ℝ) / 2) := by
      rw [hb_succ, ← add_assoc]
      exact gamma_add_le_rpow_mul_gamma (by positivity) hq2_0 hq2_1
    have hG2 : Real.Gamma ((n : ℝ) / 2 + q * ((k + 1 : ℕ) : ℝ) / 2) ≤
        ((n : ℝ) / 2 + q * (k : ℝ) / 2) ^ (q / 2) *
          Real.Gamma ((n : ℝ) / 2 + q * (k : ℝ) / 2) := by
      rw [hb_succ, ← add_assoc]
      exact gamma_add_le_rpow_mul_gamma (by positivity) hq2_0 hq2_1
    have h4 : (4 : ℝ) ^ (q * ((k + 1 : ℕ) : ℝ) / 2) =
        (4 : ℝ) ^ (q / 2) * (4 : ℝ) ^ (q * (k : ℝ) / 2) := by
      rw [hb_succ, Real.rpow_add (by norm_num : (0 : ℝ) < 4), mul_comm]
    have hrpow : r₀ ^ ((n : ℝ) + 2 * (q * ((k + 1 : ℕ) : ℝ) / 2)) =
        r₀ ^ q * r₀ ^ ((n : ℝ) + 2 * (q * (k : ℝ) / 2)) := by
      rw [show (n : ℝ) + 2 * (q * ((k + 1 : ℕ) : ℝ) / 2) =
        ((n : ℝ) + 2 * (q * (k : ℝ) / 2)) + q by push_cast; ring,
        Real.rpow_add hr₀, mul_comm]
    have hfact : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hZpow : Z ^ (k + 1) = Z * Z ^ k := by rw [pow_succ, mul_comm]
    rw [h4, hrpow, hfact, hZpow]
    have hg1 : 0 < Real.Gamma (1 + q * (k : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hg2 : 0 < Real.Gamma ((n : ℝ) / 2 + q * (k : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have h4a : 0 < (4 : ℝ) ^ (q / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have h4b : 0 < (4 : ℝ) ^ (q * (k : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hpi : 0 < Real.pi ^ ((n : ℝ) / 2 + 1) := Real.rpow_pos_of_pos Real.pi_pos _
    have hr1 : 0 < r₀ ^ q := Real.rpow_pos_of_pos hr₀ _
    have hr2 : 0 < r₀ ^ ((n : ℝ) + 2 * (q * (k : ℝ) / 2)) := Real.rpow_pos_of_pos hr₀ _
    have hfac_pos : 0 < (k.factorial : ℝ) := by positivity
    have hk1_pos : 0 < (k + 1 : ℝ) := by positivity
    have hprod := mul_le_mul hG1 hG2 (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hprod (mul_pos h4a h4b).le
    have hdiv := div_le_div_of_nonneg_right hmul
      (show 0 ≤ Real.pi ^ ((n : ℝ) / 2 + 1) * ((k + 1 : ℝ) * (k.factorial : ℝ)) * (r₀ ^ q * r₀ ^ ((n : ℝ) + 2 * (q * (k : ℝ) / 2))) by positivity)
    have hfin := mul_le_mul_of_nonneg_right hdiv (mul_nonneg hZ (pow_nonneg hZ k))
    refine hfin.trans_eq ?_
    dsimp only [M]
    field_simp [hpi.ne', hk1_pos.ne', hfac_pos.ne', hr1.ne', hr2.ne']
  have htend : Tendsto (fun k : ℕ =>
      M * ((1 + q * (k : ℝ) / 2) ^ (q / 2) * ((n : ℝ) / 2 + q * (k : ℝ) / 2) ^ (q / 2) /
        (k + 1 : ℝ))) atTop (𝓝 0) := by
    let α : ℝ := 1 - q
    have hα : 0 < α := by dsimp [α]; linarith
    have hbase : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ (-α)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (tendsto_rpow_neg_atTop hα).comp h1
    let C : ℝ := M * (1 + q / 2) ^ (q / 2) * ((n : ℝ) / 2 + q / 2) ^ (q / 2)
    have hC_tend : Tendsto (fun k : ℕ => C * ((k : ℝ) + 1) ^ (-α)) atTop (𝓝 0) := by
      simpa using hbase.const_mul C
    refine squeeze_zero_norm' ?_ hC_tend
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ k + 1)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1_le : 1 + q * (k : ℝ) / 2 ≤ (1 + q / 2) * ((k : ℝ) + 1) := by nlinarith
    have h2_le : (n : ℝ) / 2 + q * (k : ℝ) / 2 ≤ ((n : ℝ) / 2 + q / 2) * ((k : ℝ) + 1) := by nlinarith
    have hp1 : (1 + q * (k : ℝ) / 2) ^ (q / 2) ≤ (1 + q / 2) ^ (q / 2) * ((k : ℝ) + 1) ^ (q / 2) := by
      rw [← Real.mul_rpow (by positivity) hk1_pos.le]
      exact Real.rpow_le_rpow (by positivity) h1_le (by positivity)
    have hp2 : ((n : ℝ) / 2 + q * (k : ℝ) / 2) ^ (q / 2) ≤
        ((n : ℝ) / 2 + q / 2) ^ (q / 2) * ((k : ℝ) + 1) ^ (q / 2) := by
      rw [← Real.mul_rpow (by positivity) hk1_pos.le]
      exact Real.rpow_le_rpow (by positivity) h2_le (by positivity)
    have hnn : 0 ≤ M * ((1 + q * (k : ℝ) / 2) ^ (q / 2) *
        ((n : ℝ) / 2 + q * (k : ℝ) / 2) ^ (q / 2) / ((k : ℝ) + 1)) := by positivity
    rw [Real.norm_of_nonneg hnn]
    have hmul_le := mul_le_mul hp1 hp2 (by positivity) (by positivity)
    have hdiv_le := div_le_div_of_nonneg_right hmul_le hk1_pos.le
    have hpow_comb : ((k : ℝ) + 1) ^ (q / 2) * ((k : ℝ) + 1) ^ (q / 2) / ((k : ℝ) + 1) =
        ((k : ℝ) + 1) ^ (-α) := by
      rw [← Real.rpow_add hk1_pos, show q / 2 + q / 2 = q by ring, ← Real.rpow_sub_one hk1_pos.ne']
      congr 1; dsimp [α]; ring
    calc M * ((1 + q * (k : ℝ) / 2) ^ (q / 2) * ((n : ℝ) / 2 + q * (k : ℝ) / 2) ^ (q / 2) / ((k : ℝ) + 1))
        ≤ M * ((1 + q / 2) ^ (q / 2) * ((k : ℝ) + 1) ^ (q / 2) *
            (((n : ℝ) / 2 + q / 2) ^ (q / 2) * ((k : ℝ) + 1) ^ (q / 2)) / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hdiv_le hM
      _ = M * (1 + q / 2) ^ (q / 2) * ((n : ℝ) / 2 + q / 2) ^ (q / 2) *
            (((k : ℝ) + 1) ^ (q / 2) * ((k : ℝ) + 1) ^ (q / 2) / ((k : ℝ) + 1)) := by ring
      _ = C * ((k : ℝ) + 1) ^ (-α) := by rw [hpow_comb]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  have hstep : ∀ m : ℕ, belowBound n q r₀ Z (N + m) ≤ (1 / 2 : ℝ) ^ m * belowBound n q r₀ Z N := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hm := hratio (N + m)
      have hlt := hN (N + m) (Nat.le_add_right N m)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      have hnn := belowBound_nonneg hn hq0 hr₀ hZ (N + m)
      calc belowBound n q r₀ Z (N + (m + 1))
          = belowBound n q r₀ Z ((N + m) + 1) := by rw [add_assoc]
        _ ≤ _ * belowBound n q r₀ Z (N + m) := hm
        _ ≤ (1 / 2 : ℝ) * belowBound n q r₀ Z (N + m) := mul_le_mul_of_nonneg_right hlt.le hnn
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * belowBound n q r₀ Z N) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (m + 1) * belowBound n q r₀ Z N := by rw [pow_succ]; ring
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le
    (fun m => belowBound_nonneg hn hq0 hr₀ hZ (m + N))
    (fun m => by rw [add_comm]; exact hstep m)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_right _)

/-! ### Part 2: Local Abel limit for `q ≠ 1, q ≠ 2` (Weierstrass M-test + DCT) -/

/-- Dominated convergence for `tsum` over `ℕ` along a `NeBot` filter. -/
lemma tendsto_tsum_of_dom {α : Type*} {l : Filter α} (hnb : l.NeBot)
    {f : α → ℕ → ℂ} {g : ℕ → ℂ} {bound : ℕ → ℝ}
    (hbound : Summable bound)
    (hlim : ∀ k, Tendsto (fun a => f a k) l (𝓝 (g k)))
    (hle : ∀ᶠ a in l, ∀ k, ‖f a k‖ ≤ bound k) :
    Tendsto (fun a => ∑' k, f a k) l (𝓝 (∑' k, g k)) := by
  have _ : l.NeBot := hnb
  have hg_le : ∀ k, ‖g k‖ ≤ bound k := fun k =>
    le_of_tendsto (hlim k).norm (hle.mono fun a ha => ha k)
  have hg_sum : Summable g := Summable.of_norm_bounded hbound hg_le
  have hbn_nn : ∀ k, 0 ≤ bound k := fun k => (norm_nonneg (g k)).trans (hg_le k)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htail_lim : Tendsto (fun N : ℕ => (∑' k, bound k) - ∑ k ∈ Finset.range N, bound k)
      atTop (𝓝 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' k, bound k)).sub hbound.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 3) (by positivity)
  have htail_lt : ∑' k, bound (k + N) < ε / 3 := by
    have h1 := hN N le_rfl
    have hsplit : ∑' k, bound (k + N) = (∑' k, bound k) - ∑ k ∈ Finset.range N, bound k := by
      have hhas := (hasSum_nat_add_iff' N).mpr hbound.hasSum
      exact hhas.tsum_eq
    have hnn : 0 ≤ (∑' k, bound k) - ∑ k ∈ Finset.range N, bound k := by
      rw [← hsplit]; exact tsum_nonneg fun k => hbn_nn (k + N)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
    rwa [hsplit]
  have hfin_lim : Tendsto (fun a => ∑ k ∈ Finset.range N, f a k) l
      (𝓝 (∑ k ∈ Finset.range N, g k)) :=
    tendsto_finsetSum _ fun k _ => hlim k
  have hfin_ev : ∀ᶠ a in l, dist (∑ k ∈ Finset.range N, f a k) (∑ k ∈ Finset.range N, g k) < ε / 3 :=
    Metric.tendsto_nhds.mp hfin_lim (ε / 3) (by positivity)
  filter_upwards [hle, hfin_ev] with a ha hfin
  have hf_sum : Summable (f a) := Summable.of_norm_bounded hbound ha
  have hf_split : ∑' k, f a k = (∑ k ∈ Finset.range N, f a k) + ∑' k, f a (k + N) := by
    have hhas := (hasSum_nat_add_iff' N).mpr hf_sum.hasSum
    rw [hhas.tsum_eq]; ring
  have hg_split : ∑' k, g k = (∑ k ∈ Finset.range N, g k) + ∑' k, g (k + N) := by
    have hhas := (hasSum_nat_add_iff' N).mpr hg_sum.hasSum
    rw [hhas.tsum_eq]; ring
  have hbound_shift : Summable (fun k => bound (k + N)) := (summable_nat_add_iff N).mpr hbound
  have hf_tail : ‖∑' k, f a (k + N)‖ ≤ ∑' k, bound (k + N) := by
    have hsn : Summable (fun k => ‖f a (k + N)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ha (k + N)) hbound_shift
    exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (fun k => ha (k + N)) hbound_shift)
  have hg_tail : ‖∑' k, g (k + N)‖ ≤ ∑' k, bound (k + N) := by
    have hsn : Summable (fun k => ‖g (k + N)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hg_le (k + N)) hbound_shift
    exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (fun k => hg_le (k + N)) hbound_shift)
  rw [dist_eq_norm, hf_split, hg_split,
    show (∑ k ∈ Finset.range N, f a k) + ∑' k, f a (k + N) -
      ((∑ k ∈ Finset.range N, g k) + ∑' k, g (k + N)) =
      ((∑ k ∈ Finset.range N, f a k) - ∑ k ∈ Finset.range N, g k) +
      ((∑' k, f a (k + N)) - ∑' k, g (k + N)) by ring]
  have h1 := norm_add_le
    ((∑ k ∈ Finset.range N, f a k) - ∑ k ∈ Finset.range N, g k)
    ((∑' k, f a (k + N)) - ∑' k, g (k + N))
  have h2 := norm_sub_le (∑' k, f a (k + N)) (∑' k, g (k + N))
  rw [dist_eq_norm] at hfin
  linarith

lemma abel_limit_nonclassical (n : ℕ) (hn : 0 < n) (q : ℝ) (hq : 0 < q) (hq1 : q ≠ 1)
    (t : ℝ) (ht : t ≠ 0) (φ : 𝓢(Space n, ℂ)) (hφ : HasCompactSupport φ)
    (h0 : q < 1 → 0 ∉ tsupport φ) :
    Tendsto (fun ε : ℝ => ∫ x : Space n,
      explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x)
      (𝓝[Ioi 0] 0) (𝓝 (∫ x : Space n,
        explicitKernel n q (-Complex.I * (t : ℂ)) ‖x‖ * φ x)) := by
  let K : Set (Space n) := tsupport φ
  have hK_comp : IsCompact K := hφ
  by_cases hK_empty : K = ∅
  · have hφ0 : ∀ x : Space n, φ x = 0 := by
      intro x
      by_contra hx
      have hmem : x ∈ K := subset_tsupport φ (Function.mem_support.mpr hx)
      rw [hK_empty] at hmem
      exact hmem
    simp_rw [hφ0, mul_zero, integral_zero]
    exact tendsto_const_nhds
  have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
  -- Upper bound R on ‖x‖ over compact K
  obtain ⟨x_max, _, hx_max⟩ := hK_comp.exists_isMaxOn hK_ne continuous_norm.continuousOn
  let R : ℝ := ‖x_max‖
  have hR_le : ∀ x ∈ K, ‖x‖ ≤ R := fun x hx => hx_max hx
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[Ioi (0 : ℝ)] 0 :=
    mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, by norm_num, fun ε hε => ⟨hε.2, hε.1⟩⟩
  have hz_norm_ge (ε : ℝ) : |t| ≤ ‖(ε : ℂ) - Complex.I * (t : ℂ)‖ := by
    have him : ((ε : ℂ) - Complex.I * (t : ℂ)).im = -t := by simp
    calc |t| = |-t| := (abs_neg t).symm
      _ = |((ε : ℂ) - Complex.I * (t : ℂ)).im| := by rw [him]
      _ ≤ ‖(ε : ℂ) - Complex.I * (t : ℂ)‖ := Complex.abs_im_le_norm _
  have hz_norm_le {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
      ‖(ε : ℂ) - Complex.I * (t : ℂ)‖ ≤ 1 + |t| := by
    calc ‖(ε : ℂ) - Complex.I * (t : ℂ)‖
        ≤ ‖(ε : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_sub_le _ _
      _ = |ε| + |t| := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 + |t| := by rw [abs_of_pos hε.1]; linarith [hε.2]
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  -- Uniform bound M, measurability, and pointwise convergence on K
  rcases lt_or_gt_of_ne hq1 with hlt1 | hgt1
  · -- Case q < 1
    obtain ⟨x_min, hx_minK, hx_min⟩ := hK_comp.exists_isMinOn hK_ne continuous_norm.continuousOn
    have hx_min_ne : x_min ≠ 0 := fun h => h0 hlt1 (h ▸ hx_minK)
    let r₀ : ℝ := ‖x_min‖
    have hr₀ : 0 < r₀ := norm_pos_iff.mpr hx_min_ne
    have hr₀_le : ∀ x ∈ K, r₀ ≤ ‖x‖ := fun x hx => hx_min hx
    let boundSeq : ℕ → ℝ := fun k => belowBound n q r₀ (1 + |t|) (k + 1)
    have hsum_b : Summable boundSeq :=
      (summable_belowBound hn hq hlt1 hr₀ (by positivity)).comp_injective Nat.succ_injective
    let M : ℝ := ∑' k : ℕ, boundSeq k
    have hM_nn : 0 ≤ M := tsum_nonneg fun k => belowBound_nonneg hn hq hr₀ (by positivity) (k + 1)
    have hmeas : ∀ ε : ℝ, AEStronglyMeasurable
        (fun x : Space n => explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x) volume := by
      intro ε
      let z := (ε : ℂ) - Complex.I * (t : ℂ)
      have hterm_meas (k : ℕ) : Measurable (fun x : Space n =>
          radialTermBelow n q z ‖x‖ (k + 1) * φ x) := by
        unfold radialTermBelow
        have hm1 : Measurable (fun x : Space n => (‖x‖ : ℝ) ^ ((n : ℝ) + 2 * (q * ((k + 1 : ℕ) : ℝ) / 2))) :=
          continuous_norm.measurable.pow_const _
        have hm2 : Measurable (fun x : Space n =>
            ((-Real.sin (Real.pi * (q * ((k + 1 : ℕ) : ℝ) / 2)) *
              Real.Gamma (1 + q * ((k + 1 : ℕ) : ℝ) / 2) *
              Real.Gamma ((n : ℝ) / 2 + q * ((k + 1 : ℕ) : ℝ) / 2) *
              (4 : ℝ) ^ (q * ((k + 1 : ℕ) : ℝ) / 2)) /
              (Real.pi ^ ((n : ℝ) / 2 + 1) * ((k + 1).factorial : ℝ) *
                ‖x‖ ^ ((n : ℝ) + 2 * (q * ((k + 1 : ℕ) : ℝ) / 2))) : ℝ)) :=
          measurable_const.div (measurable_const.mul hm1)
        exact ((Complex.continuous_ofReal.measurable.comp hm2).mul measurable_const).mul
          φ.continuous.measurable
      have hpart_meas (N : ℕ) : AEStronglyMeasurable (fun x : Space n =>
          (∑ k ∈ Finset.range N, radialTermBelow n q z ‖x‖ (k + 1)) * φ x) volume := by
        have h : Measurable (fun x : Space n =>
            ∑ k ∈ Finset.range N, (radialTermBelow n q z ‖x‖ (k + 1) * φ x)) :=
          Finset.measurable_sum _ fun k _ => hterm_meas k
        exact h.aestronglyMeasurable.congr (Eventually.of_forall fun x => by dsimp only; rw [Finset.sum_mul])
      refine aestronglyMeasurable_of_tendsto_ae atTop hpart_meas (Eventually.of_forall fun x => ?_)
      by_cases hxK : x ∈ K
      · have hsum_x : Summable (fun k : ℕ => radialTermBelow n q z ‖x‖ (k + 1)) := by
          have hb := (summable_belowBound hn hq hlt1 hr₀ (norm_nonneg z)).comp_injective Nat.succ_injective
          exact Summable.of_norm_bounded hb fun k =>
            norm_radialTermBelow_le hn hq hr₀ (hr₀_le x hxK) le_rfl (k + 1)
        have htend_x := hsum_x.hasSum.tendsto_sum_nat.mul_const (φ x)
        simpa [explicitKernel, hlt1] using htend_x
      · have hφx : φ x = 0 := by
          by_contra hne; exact hxK (subset_tsupport φ (Function.mem_support.mpr hne))
        simp [hφx]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => M * ‖φ x‖)
      (Eventually.of_forall hmeas) ?_ (φ.integrable.norm.const_mul M) ?_
    · filter_upwards [hIoo] with ε hε
      refine Eventually.of_forall fun x => ?_
      by_cases hxK : x ∈ K
      · rw [norm_mul, explicitKernel, if_pos hlt1]
        have hnorm_sum : ‖∑' k : ℕ, radialTermBelow n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ (k + 1)‖ ≤ M := by
          have hnorm_k (k : ℕ) : ‖radialTermBelow n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ (k + 1)‖ ≤ boundSeq k :=
            norm_radialTermBelow_le hn hq hr₀ (hr₀_le x hxK) (hz_norm_le hε) (k + 1)
          have hsn : Summable (fun k => ‖radialTermBelow n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ (k + 1)‖) :=
            Summable.of_nonneg_of_le (fun k => norm_nonneg _) hnorm_k hsum_b
          exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hnorm_k hsum_b)
        exact mul_le_mul_of_nonneg_right hnorm_sum (norm_nonneg _)
      · have hφx : φ x = 0 := by
          by_contra hne; exact hxK (subset_tsupport φ (Function.mem_support.mpr hne))
        simp [hφx]
    · refine Eventually.of_forall fun x => ?_
      by_cases hxK : x ∈ K
      · simp only [explicitKernel, if_pos hlt1]
        have hpt : Tendsto (fun ε : ℝ =>
            ∑' k : ℕ, radialTermBelow n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ (k + 1))
            (𝓝[Ioi 0] 0) (𝓝 (∑' k : ℕ, radialTermBelow n q (-Complex.I * (t : ℂ)) ‖x‖ (k + 1))) := by
          refine tendsto_tsum_of_dom (nhdsWithin_Ioi_neBot le_rfl) hsum_b (fun k => ?_) ?_
          · unfold radialTermBelow
            dsimp only
            refine tendsto_const_nhds.mul ?_
            have hc : Continuous (fun ε : ℝ =>
                (-((ε : ℂ) - Complex.I * (t : ℂ))) ^ (k + 1)) :=
              ((Complex.continuous_ofReal.sub continuous_const).neg).pow (k + 1)
            have h0c := hc.continuousAt.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
            unfold ContinuousWithinAt at h0c
            simpa using h0c
          · filter_upwards [hIoo] with ε hε k
            exact norm_radialTermBelow_le hn hq hr₀ (hr₀_le x hxK) (hz_norm_le hε) (k + 1)
        exact hpt.mul_const (φ x)
      · have hφx : φ x = 0 := by
          by_contra hne; exact hxK (subset_tsupport φ (Function.mem_support.mpr hne))
        simp [hφx]
  · -- Case q > 1
    let boundSeq : ℕ → ℝ := aboveBound n q R |t|
    have hsum_b : Summable boundSeq := summable_aboveBound hn hgt1 ht_pos
    let M : ℝ := ∑' k : ℕ, boundSeq k
    have hnotlt : ¬ q < 1 := not_lt.mpr hgt1.le
    have hmeas : ∀ ε : ℝ, AEStronglyMeasurable
        (fun x : Space n => explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x) volume := by
      intro ε
      let z := (ε : ℂ) - Complex.I * (t : ℂ)
      have hterm_meas (k : ℕ) : Measurable (fun x : Space n =>
          radialTermAbove n q z ‖x‖ k * φ x) := by
        unfold radialTermAbove
        have hm1 : Measurable (fun x : Space n => (-‖x‖ ^ 2 / 4) ^ k) :=
          (((continuous_norm.pow 2).neg.div_const 4).pow k).measurable
        have hm2 : Measurable (fun x : Space n =>
            (2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q) * (-‖x‖ ^ 2 / 4) ^ k *
              Real.Gamma (((n : ℝ) + 2 * (k : ℝ)) / q) /
              ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k)) : ℝ)) :=
          ((measurable_const.mul hm1).mul measurable_const).div measurable_const
        exact ((Complex.continuous_ofReal.measurable.comp hm2).mul measurable_const).mul
          φ.continuous.measurable
      have hpart_meas (N : ℕ) : AEStronglyMeasurable (fun x : Space n =>
          (∑ k ∈ Finset.range N, radialTermAbove n q z ‖x‖ k) * φ x) volume := by
        have h : Measurable (fun x : Space n =>
            ∑ k ∈ Finset.range N, (radialTermAbove n q z ‖x‖ k * φ x)) :=
          Finset.measurable_sum _ fun k _ => hterm_meas k
        exact h.aestronglyMeasurable.congr (Eventually.of_forall fun x => by dsimp only; rw [Finset.sum_mul])
      refine aestronglyMeasurable_of_tendsto_ae atTop hpart_meas (Eventually.of_forall fun x => ?_)
      have hsum_x : Summable (fun k : ℕ => radialTermAbove n q z ‖x‖ k) :=
        Summable.of_norm_bounded (summable_aboveBound hn hgt1 ht_pos (R := ‖x‖)) fun k =>
          norm_radialTermAbove_le hn hq ht_pos (norm_nonneg x) le_rfl (hz_norm_ge ε) k
      have htend_x := hsum_x.hasSum.tendsto_sum_nat.mul_const (φ x)
      simpa [explicitKernel, hnotlt, hq1] using htend_x
    refine tendsto_integral_filter_of_dominated_convergence (fun x => M * ‖φ x‖)
      (Eventually.of_forall hmeas) ?_ (φ.integrable.norm.const_mul M) ?_
    · filter_upwards [hIoo] with ε _
      refine Eventually.of_forall fun x => ?_
      by_cases hxK : x ∈ K
      · rw [norm_mul, explicitKernel, if_neg hnotlt, if_neg hq1]
        have hnorm_sum : ‖∑' k : ℕ, radialTermAbove n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ k‖ ≤ M := by
          have hnorm_k (k : ℕ) : ‖radialTermAbove n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ k‖ ≤ boundSeq k :=
            norm_radialTermAbove_le hn hq ht_pos (norm_nonneg x) (hR_le x hxK) (hz_norm_ge ε) k
          have hsn : Summable (fun k => ‖radialTermAbove n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ k‖) :=
            Summable.of_nonneg_of_le (fun k => norm_nonneg _) hnorm_k hsum_b
          exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hnorm_k hsum_b)
        exact mul_le_mul_of_nonneg_right hnorm_sum (norm_nonneg _)
      · have hφx : φ x = 0 := by
          by_contra hne; exact hxK (subset_tsupport φ (Function.mem_support.mpr hne))
        simp [hφx]
    · refine Eventually.of_forall fun x => ?_
      by_cases hxK : x ∈ K
      · simp only [explicitKernel, if_neg hnotlt, if_neg hq1]
        have hpt : Tendsto (fun ε : ℝ =>
            ∑' k : ℕ, radialTermAbove n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ k)
            (𝓝[Ioi 0] 0) (𝓝 (∑' k : ℕ, radialTermAbove n q (-Complex.I * (t : ℂ)) ‖x‖ k)) := by
          refine tendsto_tsum_of_dom (nhdsWithin_Ioi_neBot le_rfl) hsum_b (fun k => ?_) ?_
          · unfold radialTermAbove
            dsimp only
            have hslit : (-Complex.I * (t : ℂ)) ∈ Complex.slitPlane := by
              rw [Complex.mem_slitPlane_iff]
              right
              simp [ht]
            have hc1 : ContinuousAt (fun ε : ℝ => ((ε : ℂ) - Complex.I * (t : ℂ))) 0 :=
              (Complex.continuous_ofReal.sub continuous_const).continuousAt
            have hval0 : ((0 : ℝ) : ℂ) - Complex.I * (t : ℂ) = -Complex.I * (t : ℂ) := by simp
            have hc2 : ContinuousAt (fun w : ℂ => w ^ (-((((n : ℝ) + 2 * (k : ℝ)) / q : ℝ) : ℂ)))
                (-Complex.I * (t : ℂ)) :=
              (differentiableAt_id.cpow_const hslit).continuousAt
            have hc3 : ContinuousAt (fun ε : ℝ =>
                ((ε : ℂ) - Complex.I * (t : ℂ)) ^ (-((((n : ℝ) + 2 * (k : ℝ)) / q : ℝ) : ℂ))) 0 :=
              ContinuousAt.comp (g := fun w : ℂ => w ^ (-((((n : ℝ) + 2 * (k : ℝ)) / q : ℝ) : ℂ)))
                (by rw [hval0]; exact hc2) hc1
            refine tendsto_const_nhds.mul ?_
            have h0c := hc3.continuousWithinAt (s := Ioi (0 : ℝ))
            unfold ContinuousWithinAt at h0c
            simpa [hval0] using h0c
          · filter_upwards [hIoo] with ε _ k
            exact norm_radialTermAbove_le hn hq ht_pos (norm_nonneg x) (hR_le x hxK) (hz_norm_ge ε) k
        exact hpt.mul_const (φ x)
      · have hφx : φ x = 0 := by
          by_contra hne; exact hxK (subset_tsupport φ (Function.mem_support.mpr hne))
        simp [hφx]


/-! ### Part 3: Gaussian Fourier, Gamma substitution, and analytic continuation on `{Re z > 0}` -/

lemma hasDerivAt_const_div {a u : ℝ} (hu0 : u ≠ 0) :
    HasDerivAt (fun x : ℝ => a / x) (-a / u ^ 2) u := by
  have h := (hasDerivAt_inv hu0).const_mul a
  have hfn : (fun x : ℝ => a * x⁻¹) = (fun x : ℝ => a / x) := by ext x; ring
  have hd : a * -(u ^ 2)⁻¹ = -a / u ^ 2 := by ring
  rw [hfn, hd] at h
  exact h

/-- General Gamma substitution: for `a > 0` and `A > 0`,
`∫_{s > 0} s^(-a - 1) exp(-A / s) ds = A^(-a) * Γ(a)`. -/
lemma gamma_sub_gen {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    IntegrableOn (fun s : ℝ => s ^ (-a - 1) * Real.exp (-A / s)) (Ioi 0) ∧
    ∫ s in Ioi (0 : ℝ), s ^ (-a - 1) * Real.exp (-A / s) = A ^ (-a) * Real.Gamma a := by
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
      |ψ' u| • ((ψ u) ^ (-a - 1) * Real.exp (-A / ψ u)) =
      A ^ (-a) * (Real.exp (-u) * u ^ (a - 1)) := by
    intro u hu
    have hu0 : 0 < u := hu
    have habs : |ψ' u| = A / u ^ 2 := by
      dsimp [ψ']
      rw [abs_div, abs_neg, abs_of_pos hA, abs_of_pos (sq_pos_of_pos hu0)]
    have hexp : -A / ψ u = -u := by dsimp [ψ]; field_simp [hA.ne', hu0.ne']
    have hpow : (A / u ^ 2) * (A / u) ^ (-a - 1) = A ^ (-a) * u ^ (a - 1) := by
      rw [Real.div_rpow hA.le hu0.le]
      have hA1 : A * A ^ (-a - 1) = A ^ (-a) := by
        calc A * A ^ (-a - 1) = A ^ (1 : ℝ) * A ^ (-a - 1) := by rw [Real.rpow_one]
          _ = A ^ (1 + (-a - 1)) := (Real.rpow_add hA _ _).symm
          _ = A ^ (-a) := by congr 1; ring
      have hu1 : (u ^ 2)⁻¹ * (u ^ (-a - 1))⁻¹ = u ^ (a - 1) := by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_neg hu0.le, ← Real.rpow_neg hu0.le,
          ← Real.rpow_add hu0]
        congr 1; ring
      calc (A / u ^ 2) * (A ^ (-a - 1) / u ^ (-a - 1))
          = (A * A ^ (-a - 1)) * ((u ^ 2)⁻¹ * (u ^ (-a - 1))⁻¹) := by ring
        _ = A ^ (-a) * u ^ (a - 1) := by rw [hA1, hu1]
    simp only [smul_eq_mul, habs, hexp, ψ]
    calc A / u ^ 2 * ((A / u) ^ (-a - 1) * Real.exp (-u))
        = ((A / u ^ 2) * (A / u) ^ (-a - 1)) * Real.exp (-u) := by ring
      _ = A ^ (-a) * (Real.exp (-u) * u ^ (a - 1)) := by rw [hpow]; ring
  have hint_gamma : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (a - 1)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := a - 1) (by linarith) one_pos
    refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
    dsimp only; rw [Real.rpow_one, mul_comm]
  constructor
  · have hmul : IntegrableOn (fun u : ℝ => A ^ (-a) * (Real.exp (-u) * u ^ (a - 1))) (Ioi 0) :=
      hint_gamma.const_mul (A ^ (-a))
    have h1 := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi hψ_deriv hψ_inj
      (fun s : ℝ => s ^ (-a - 1) * Real.exp (-A / s))).mpr
      (hmul.congr_fun (fun u hu => (hpt u hu).symm) measurableSet_Ioi)
    rwa [hψ_image] at h1
  · have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Ioi (0 : ℝ)) (f := ψ) (f' := ψ')
      (g := fun s => s ^ (-a - 1) * Real.exp (-A / s))
      measurableSet_Ioi hψ_deriv hψ_inj
    rw [hψ_image] at hch
    rw [hch, Real.Gamma_eq_integral ha, ← integral_const_mul]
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
    congr 1; ext ξ; unfold inversePhase; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hlhs, h]
  simp only [Fintype.card_fin]
  have h1 : ((Real.pi : ℂ) / (s : ℂ)) ^ ((n : ℂ) / 2) =
      (((Real.pi / s) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
    congr 1; push_cast; rfl
  have h2 : Complex.I ^ 2 * (‖x‖ : ℂ) ^ 2 / (4 * (s : ℂ)) =
      -((‖x‖ ^ 2 / (4 * s) : ℝ) : ℂ) := by
    rw [Complex.I_sq]; push_cast; ring
  rw [h1, h2]

/-- Analytic continuation from positive reals `(0, ∞)` to the open right half-plane `{Re z > 0}`. -/
lemma analytic_continuation_rightHalfPlane {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {w : ℂ | 0 < w.re})
    (hg : DifferentiableOn ℂ g {w : ℂ | 0 < w.re})
    (hreal : ∀ t : ℝ, 0 < t → f (t : ℂ) = g (t : ℂ))
    {z : ℂ} (hz : 0 < z.re) : f z = g z := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      intro a ha b hb s t hs ht hst
      change 0 < a.re at ha; change 0 < b.re at hb; change 0 < (s • a + t • b).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      by_cases hs0 : s = 0
      · subst hs0; simp at hst; subst hst; simpa using hb
      · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        nlinarith [mul_pos hspos ha, mul_nonneg ht (le_of_lt hb)]
    exact hconv.isPreconnected
  have hL : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU_open
  have hR : AnalyticOnNhd ℂ g U := hg.analyticOnNhd hU_open
  have hfreq : ∃ᶠ w in nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ, f w = g w := by
    rw [Filter.frequently_iff]
    intro S hS
    rw [mem_nhdsWithin] at hS
    obtain ⟨V, hV_open, h1V, hVS⟩ := hS
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open 1 h1V
    let t : ℝ := 1 + ε / 2
    have ht_pos : 0 < t := by dsimp [t]; linarith
    refine ⟨(t : ℂ), hVS ⟨hball ?_, ?_⟩, hreal t ht_pos⟩
    · simp only [Metric.mem_ball, dist_eq_norm, t]
      have hsub : ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, t]
      intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  exact hL.eqOn_of_preconnected_of_frequently_eq hR hU_conn (by simp [U]) hfreq hz

/-- `z ↦ (1/(2π)^n) ∫ ξ, inversePhase x ξ * dampedMultiplier q z ξ` is differentiable on `{Re z > 0}`. -/
lemma differentiableOn_fourierIntegral (n : ℕ) (hn : 0 < n) {q : ℝ} (hq : 0 < q) (x : Space n) :
    DifferentiableOn ℂ
      (fun z : ℂ => (1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q z ξ)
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
    dsimp [δ] at h3 ⊢; linarith
  let F : ℂ → Space n → ℂ := fun z ξ => inversePhase x ξ * dampedMultiplier q z ξ
  let F' : ℂ → Space n → ℂ := fun z ξ => -((‖ξ‖ ^ q : ℝ) : ℂ) * F z ξ
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume : Measure (Space n)) := by
    intro z
    have h1 : Continuous (fun ξ : Space n => inversePhase x ξ) := by
      unfold inversePhase
      exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    have h2 : Continuous (dampedMultiplier (n := n) q z) := by
      unfold dampedMultiplier
      exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_norm.rpow_const (fun _ => Or.inr hq.le))))
    exact (h1.mul h2).aestronglyMeasurable
  have hF_int : Integrable (F z₀) (volume : Measure (Space n)) := by
    refine Integrable.mono' (g := fun ξ : Space n => Real.exp (-z₀.re * ‖ξ‖ ^ q)) ?_ (hF_meas z₀) ?_
    · refine (integrable_fun_norm_addHaar (volume : Measure (Space n))
        (f := fun y : ℝ => Real.exp (-z₀.re * y ^ q))).mpr ?_
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow
        (s := ((Module.finrank ℝ (Space n) - 1 : ℕ) : ℝ)) (p := q)
        (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)) hq hz₀
      simpa only [Real.rpow_natCast, smul_eq_mul] using h
    · refine Eventually.of_forall fun ξ => ?_
      dsimp [F]
      rw [norm_mul, inversePhase, Complex.norm_exp_I_mul_ofReal, one_mul, dampedMultiplier,
        Complex.norm_exp]
      simp [Complex.mul_re]
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume : Measure (Space n)) :=
    ((Complex.continuous_ofReal.comp
      (continuous_norm.rpow_const (fun _ => Or.inr hq.le))).neg.aestronglyMeasurable).mul (hF_meas z₀)
  let bound : Space n → ℝ := fun ξ => ‖ξ‖ ^ q * Real.exp (-δ * ‖ξ‖ ^ q)
  have hbound_int : Integrable bound (volume : Measure (Space n)) := by
    refine (integrable_fun_norm_addHaar (volume : Measure (Space n))
      (f := fun y : ℝ => y ^ q * Real.exp (-δ * y ^ q))).mpr ?_
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := ((Module.finrank ℝ (Space n) - 1 : ℕ) : ℝ) + q) (p := q)
      (by have : (0 : ℝ) ≤ ((Module.finrank ℝ (Space n) - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
      hq hδ
    refine h.congr_fun (fun y hy => ?_) measurableSet_Ioi
    dsimp only
    simp only [smul_eq_mul]
    rw [Real.rpow_add hy, Real.rpow_natCast, mul_assoc]
  have h_bound : ∀ᵐ ξ ∂(volume : Measure (Space n)), ∀ z ∈ s, ‖F' z ξ‖ ≤ bound ξ := by
    refine Eventually.of_forall fun ξ z hz => ?_
    have hzre : δ < z.re := hs_re z hz
    dsimp [F', F, bound]
    rw [norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _),
      norm_mul, inversePhase, Complex.norm_exp_I_mul_ofReal, one_mul,
      dampedMultiplier, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    gcongr
  have h_diff : ∀ᵐ ξ ∂(volume : Measure (Space n)), ∀ z ∈ s, HasDerivAt (F · ξ) (F' z ξ) z := by
    refine Eventually.of_forall fun ξ z _ => ?_
    dsimp only [F, F', dampedMultiplier]
    have h1 : HasDerivAt (fun w : ℂ => -w * ((‖ξ‖ ^ q : ℝ) : ℂ)) (-((‖ξ‖ ^ q : ℝ) : ℂ)) z := by
      simpa using (hasDerivAt_id z).neg.mul_const ((‖ξ‖ ^ q : ℝ) : ℂ)
    have h2 : HasDerivAt (fun w : ℂ => Complex.exp (-w * ((‖ξ‖ ^ q : ℝ) : ℂ)))
        (Complex.exp (-z * ((‖ξ‖ ^ q : ℝ) : ℂ)) * (-((‖ξ‖ ^ q : ℝ) : ℂ))) z := h1.cexp
    have h3 := h2.const_mul (inversePhase x ξ)
    have hd : inversePhase x ξ * (Complex.exp (-z * ((‖ξ‖ ^ q : ℝ) : ℂ)) * -((‖ξ‖ ^ q : ℝ) : ℂ)) =
        -((‖ξ‖ ^ q : ℝ) : ℂ) * (inversePhase x ξ * Complex.exp (-z * ((‖ξ‖ ^ q : ℝ) : ℂ))) := by
      ring
    rw [hd] at h3
    exact h3
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff).2
  exact (hd.const_mul ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ)).differentiableAt.differentiableWithinAt

/-- Differentiability of `z ↦ ∑' k, radialTermAbove n q z r k` on `{Re z > 0}` for `1 < q`. -/
lemma differentiableOn_tsum_radialAbove (n : ℕ) (hn : 0 < n) {q : ℝ} (hq : 1 < q) (r : ℝ) (hr : 0 ≤ r) :
    DifferentiableOn ℂ (fun z : ℂ => ∑' k : ℕ, radialTermAbove n q z r k) {z : ℂ | 0 < z.re} := by
  have hq0 : 0 < q := by linarith
  have hU_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  -- Locally uniform convergence of holomorphic terms on each ball `Metric.ball z₀ (z₀.re / 2)`
  intro z₀ (hz₀ : 0 < z₀.re)
  let δ : ℝ := z₀.re / 2
  have hδ : 0 < δ := half_pos hz₀
  let B : Set ℂ := Metric.ball z₀ δ
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_sub : ∀ z ∈ B, δ < z.re := by
    intro z hz
    have h1 : ‖z - z₀‖ < δ := by simpa [B, Metric.mem_ball, dist_eq_norm] using hz
    have h2 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
    have h3 := (abs_lt.mp (lt_of_le_of_lt h2 h1)).1
    dsimp [δ] at h3 ⊢; linarith
  have hB_norm : ∀ z ∈ B, δ ≤ ‖z‖ := fun z hz =>
    (hB_sub z hz).le.trans ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))
  -- Use `Complex.differentiableOn_tsum_of_summable_norm` (or partial sums `TendstoLocallyUniformlyOn`)
  have hterm_diff (k : ℕ) : DifferentiableOn ℂ (fun z : ℂ => radialTermAbove n q z r k) B := by
    intro z hz
    unfold radialTermAbove
    have hslit : z ∈ Complex.slitPlane := Or.inl (lt_trans hδ (hB_sub z hz))
    exact ((differentiableAt_const _).mul (differentiableAt_id.cpow_const hslit)).differentiableWithinAt
  have hpart_diff (N : ℕ) : DifferentiableOn ℂ
      (fun z : ℂ => ∑ k ∈ Finset.range N, radialTermAbove n q z r k) B :=
    DifferentiableOn.fun_sum fun k _ => hterm_diff k
  have hunif : TendstoUniformlyOn
      (fun N z => ∑ k ∈ Finset.range N, radialTermAbove n q z r k)
      (fun z => ∑' k : ℕ, radialTermAbove n q z r k) atTop B :=
    tendstoUniformlyOn_tsum_nat (summable_aboveBound hn hq hδ (R := r)) fun k z hz =>
      norm_radialTermAbove_le hn hq0 hδ hr le_rfl (hB_norm z hz) k
  have hdiffB : DifferentiableOn ℂ (fun z : ℂ => ∑' k : ℕ, radialTermAbove n q z r k) B :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hpart_diff) hB_open
  exact (hdiffB.differentiableAt (Metric.ball_mem_nhds z₀ hδ)).differentiableWithinAt

/-- Differentiability of `z ↦ ∑' k, radialTermBelow n q z r (k + 1)` on `{Re z > 0}` for `0 < q < 1, r > 0`. -/
lemma differentiableOn_tsum_radialBelow (n : ℕ) (hn : 0 < n) {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hr : 0 < r) :
    DifferentiableOn ℂ (fun z : ℂ => ∑' k : ℕ, radialTermBelow n q z r (k + 1)) {z : ℂ | 0 < z.re} := by
  intro z₀ (hz₀ : 0 < z₀.re)
  let B : Set ℂ := Metric.ball z₀ 1
  have hB_open : IsOpen B := Metric.isOpen_ball
  let Z : ℝ := ‖z₀‖ + 1
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hB_norm : ∀ z ∈ B, ‖z‖ ≤ Z := by
    intro z hz
    have h1 : ‖z - z₀‖ < 1 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hz
    have h2 : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (z - z₀) z₀
    dsimp [Z]; linarith
  have hterm_diff (k : ℕ) : DifferentiableOn ℂ (fun z : ℂ => radialTermBelow n q z r (k + 1)) B := by
    intro z _
    unfold radialTermBelow
    exact ((differentiableAt_const _).mul (differentiableAt_id.neg.pow (k + 1))).differentiableWithinAt
  have hpart_diff (N : ℕ) : DifferentiableOn ℂ
      (fun z : ℂ => ∑ k ∈ Finset.range N, radialTermBelow n q z r (k + 1)) B :=
    DifferentiableOn.fun_sum fun k _ => hterm_diff k
  have hsb := (summable_belowBound hn hq0 hq1 hr hZ).comp_injective Nat.succ_injective
  have hunif : TendstoUniformlyOn
      (fun N z => ∑ k ∈ Finset.range N, radialTermBelow n q z r (k + 1))
      (fun z => ∑' k : ℕ, radialTermBelow n q z r (k + 1)) atTop B :=
    tendstoUniformlyOn_tsum_nat hsb fun k z hz =>
      norm_radialTermBelow_le hn hq0 hr le_rfl (hB_norm z hz) (k + 1)
  have hdiffB : DifferentiableOn ℂ (fun z : ℂ => ∑' k : ℕ, radialTermBelow n q z r (k + 1)) B :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hpart_diff) hB_open
  exact (hdiffB.differentiableAt (Metric.ball_mem_nhds z₀ one_pos)).differentiableWithinAt


/-! ### Part 4: Slit-plane Cauchy formula & `radialBelow_real` (`0 < q < 1`, `t > 0`, `x ≠ 0`) -/

/-- Exact rectangle boundary integral of `ζ ↦ (ζ - x₀)⁻¹` around a real interior point `x₀ ∈ (a, b)`:
equals `2 * π * I`. Proved purely by FTC with `Complex.log` on all four sides. -/
lemma rect_integral_inv_sub {a b x₀ c : ℝ} (ha : a < x₀) (hb : x₀ < b) (hc : 0 < c) :
    ((∫ x in a..b, ((x : ℂ) - (c : ℂ) * Complex.I - (x₀ : ℂ))⁻¹) -
      (∫ x in a..b, ((x : ℂ) + (c : ℂ) * Complex.I - (x₀ : ℂ))⁻¹) +
      Complex.I * (∫ y in (-c)..c, ((b : ℂ) + (y : ℂ) * Complex.I - (x₀ : ℂ))⁻¹) -
      Complex.I * (∫ y in (-c)..c, ((a : ℂ) + (y : ℂ) * Complex.I - (x₀ : ℂ))⁻¹)) =
      2 * (Real.pi : ℂ) * Complex.I := by
  have hbot : ∫ x in a..b, ((x : ℂ) - (c : ℂ) * Complex.I - (x₀ : ℂ))⁻¹ =
      Complex.log ((b : ℂ) - (c : ℂ) * Complex.I - (x₀ : ℂ)) -
      Complex.log ((a : ℂ) - (c : ℂ) * Complex.I - (x₀ : ℂ)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Complex.log ((t : ℂ) - (c : ℂ) * Complex.I - (x₀ : ℂ))) (fun x _ => ?_) ?_
    · have hslit : ((x : ℂ) - (c : ℂ) * Complex.I - (x₀ : ℂ)) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]; right; simp [hc.ne']
      have h1 : HasDerivAt (fun w : ℂ => w - (c : ℂ) * Complex.I - (x₀ : ℂ)) 1 (x : ℂ) := by
        simpa using ((hasDerivAt_id (x : ℂ)).sub_const ((c : ℂ) * Complex.I)).sub_const (x₀ : ℂ)
      have h2 := ((Complex.hasDerivAt_log hslit).comp (x : ℂ) h1).comp_ofReal
      simpa using h2
    · refine ContinuousOn.intervalIntegrable (continuousOn_of_forall_continuousAt fun x _ => ?_)
      have hne : ((x : ℂ) - (c : ℂ) * Complex.I - (x₀ : ℂ)) ≠ 0 := by
        intro h; have hi := congrArg Complex.im h; simp at hi; linarith
      exact (((Complex.continuous_ofReal.sub continuous_const).sub continuous_const).continuousAt).inv₀ hne
  have htop : ∫ x in a..b, ((x : ℂ) + (c : ℂ) * Complex.I - (x₀ : ℂ))⁻¹ =
      Complex.log ((b : ℂ) + (c : ℂ) * Complex.I - (x₀ : ℂ)) -
      Complex.log ((a : ℂ) + (c : ℂ) * Complex.I - (x₀ : ℂ)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Complex.log ((t : ℂ) + (c : ℂ) * Complex.I - (x₀ : ℂ))) (fun x _ => ?_) ?_
    · have hslit : ((x : ℂ) + (c : ℂ) * Complex.I - (x₀ : ℂ)) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]; right; simp [hc.ne']
      have h1 : HasDerivAt (fun w : ℂ => w + (c : ℂ) * Complex.I - (x₀ : ℂ)) 1 (x : ℂ) := by
        simpa using ((hasDerivAt_id (x : ℂ)).add_const ((c : ℂ) * Complex.I)).sub_const (x₀ : ℂ)
      have h2 := ((Complex.hasDerivAt_log hslit).comp (x : ℂ) h1).comp_ofReal
      simpa using h2
    · refine ContinuousOn.intervalIntegrable (continuousOn_of_forall_continuousAt fun x _ => ?_)
      have hne : ((x : ℂ) + (c : ℂ) * Complex.I - (x₀ : ℂ)) ≠ 0 := by
        intro h; have hi := congrArg Complex.im h; simp at hi; linarith
      exact (((Complex.continuous_ofReal.add continuous_const).sub continuous_const).continuousAt).inv₀ hne
  have hright : Complex.I * (∫ y in (-c)..c, ((b : ℂ) + (y : ℂ) * Complex.I - (x₀ : ℂ))⁻¹) =
      Complex.log ((b : ℂ) + (c : ℂ) * Complex.I - (x₀ : ℂ)) -
      Complex.log ((b : ℂ) - (c : ℂ) * Complex.I - (x₀ : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    have hftc : ∫ y in (-c)..c, Complex.I * ((b : ℂ) + (y : ℂ) * Complex.I - (x₀ : ℂ))⁻¹ =
        Complex.log ((b : ℂ) + (c : ℂ) * Complex.I - (x₀ : ℂ)) -
        Complex.log ((b : ℂ) + ((-c : ℝ) : ℂ) * Complex.I - (x₀ : ℂ)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => Complex.log ((b : ℂ) + (t : ℂ) * Complex.I - (x₀ : ℂ))) (fun y _ => ?_) ?_
      · have hslit : ((b : ℂ) + (y : ℂ) * Complex.I - (x₀ : ℂ)) ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]; left; simp [hb]
        have h1 : HasDerivAt (fun w : ℂ => (b : ℂ) + w * Complex.I - (x₀ : ℂ)) Complex.I (y : ℂ) := by
          simpa using (((hasDerivAt_id (y : ℂ)).mul_const Complex.I).const_add (b : ℂ)).sub_const (x₀ : ℂ)
        have h2 := ((Complex.hasDerivAt_log hslit).comp (y : ℂ) h1).comp_ofReal
        simpa [div_eq_mul_inv, mul_comm] using h2
      · refine ContinuousOn.intervalIntegrable (continuousOn_of_forall_continuousAt fun y _ => ?_)
        have hne : ((b : ℂ) + (y : ℂ) * Complex.I - (x₀ : ℂ)) ≠ 0 := by
          intro h; have hr := congrArg Complex.re h; simp at hr; linarith
        exact continuousAt_const.mul
          ((((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).continuousAt).inv₀ hne)
    rw [hftc]
    congr 2; push_cast; ring
  have hleft : Complex.I * (∫ y in (-c)..c, ((a : ℂ) + (y : ℂ) * Complex.I - (x₀ : ℂ))⁻¹) =
      Complex.log ((x₀ : ℂ) - (a : ℂ) - (c : ℂ) * Complex.I) -
      Complex.log ((x₀ : ℂ) - (a : ℂ) + (c : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    have hftc : ∫ y in (-c)..c, Complex.I * ((a : ℂ) + (y : ℂ) * Complex.I - (x₀ : ℂ))⁻¹ =
        Complex.log ((x₀ : ℂ) - (a : ℂ) - (c : ℂ) * Complex.I) -
        Complex.log ((x₀ : ℂ) - (a : ℂ) - ((-c : ℝ) : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => Complex.log ((x₀ : ℂ) - (a : ℂ) - (t : ℂ) * Complex.I)) (fun y _ => ?_) ?_
      · have hslit : ((x₀ : ℂ) - (a : ℂ) - (y : ℂ) * Complex.I) ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]; left; simp [ha]
        have h1 : HasDerivAt (fun w : ℂ => (x₀ : ℂ) - (a : ℂ) - w * Complex.I) (-Complex.I) (y : ℂ) := by
          simpa using ((hasDerivAt_id (y : ℂ)).mul_const Complex.I).const_sub ((x₀ : ℂ) - (a : ℂ))
        have h2 := ((Complex.hasDerivAt_log hslit).comp (y : ℂ) h1).comp_ofReal
        have hval : (-Complex.I) / ((x₀ : ℂ) - (a : ℂ) - (y : ℂ) * Complex.I) =
            Complex.I * ((a : ℂ) + (y : ℂ) * Complex.I - (x₀ : ℂ))⁻¹ := by
          have hneg : (x₀ : ℂ) - (a : ℂ) - (y : ℂ) * Complex.I =
              -((a : ℂ) + (y : ℂ) * Complex.I - (x₀ : ℂ)) := by ring
          rw [hneg, div_neg, neg_div, neg_neg, div_eq_mul_inv]
        rw [← hval]
        simpa [div_eq_mul_inv, mul_comm] using h2
      · refine ContinuousOn.intervalIntegrable (continuousOn_of_forall_continuousAt fun y _ => ?_)
        have hne : ((a : ℂ) + (y : ℂ) * Complex.I - (x₀ : ℂ)) ≠ 0 := by
          intro h; have hr := congrArg Complex.re h; simp at hr; linarith
        exact continuousAt_const.mul
          ((((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).continuousAt).inv₀ hne)
    rw [hftc]
    congr 2; push_cast; ring
  rw [hbot, htop, hright, hleft]
  let w₁ : ℂ := (x₀ : ℂ) - (a : ℂ) + (c : ℂ) * Complex.I
  let w₂ : ℂ := (x₀ : ℂ) - (a : ℂ) - (c : ℂ) * Complex.I
  have hw1_neg : (a : ℂ) - (c : ℂ) * Complex.I - (x₀ : ℂ) = -w₁ := by dsimp [w₁]; ring
  have hw2_neg : (a : ℂ) + (c : ℂ) * Complex.I - (x₀ : ℂ) = -w₂ := by dsimp [w₂]; ring
  have hw1_im : 0 < w₁.im := by dsimp [w₁]; simp [hc]
  have hw2_im : w₂.im < 0 := by dsimp [w₂]; simp [hc]
  have hlog1 : Complex.log (-w₁) = Complex.log w₁ - (Real.pi : ℂ) * Complex.I := by
    have harg : (-w₁).arg = w₁.arg - Real.pi := Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw1_im
    rw [Complex.log, Complex.log, norm_neg, harg]
    push_cast; ring
  have hlog2 : Complex.log (-w₂) = Complex.log w₂ + (Real.pi : ℂ) * Complex.I := by
    have harg : (-w₂).arg = w₂.arg + Real.pi := Complex.arg_neg_eq_arg_add_pi_of_im_neg hw2_im
    rw [Complex.log, Complex.log, norm_neg, harg]
    push_cast; ring
  rw [hw1_neg, hw2_neg, hlog1, hlog2]
  dsimp only [w₁, w₂]
  ring

private abbrev slitH (α t lam : ℝ) (ζ : ℂ) : ℂ :=
  Complex.exp (-(t : ℂ) * Complex.exp ((α : ℂ) * ζ)) * Complex.exp ζ / (Complex.exp ζ - (lam : ℂ))

private lemma slit_cauchy_rect_H {α t lam : ℝ} (hlam : 0 < lam)
    {a b c : ℝ} (ha : a < Real.log lam) (hb : Real.log lam < b) (hc : 0 < c) (hcpi : c < Real.pi) :
    ((∫ x in a..b, slitH α t lam ((x : ℂ) - (c : ℂ) * Complex.I)) -
      (∫ x in a..b, slitH α t lam ((x : ℂ) + (c : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-c)..c, slitH α t lam ((b : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (-c)..c, slitH α t lam ((a : ℂ) + (y : ℂ) * Complex.I))) =
      2 * (Real.pi : ℂ) * Complex.I * ((Real.exp (-t * lam ^ α) : ℝ) : ℂ) := by
  let x₀ : ℝ := Real.log lam
  have hexp_x₀ : Complex.exp (x₀ : ℂ) = (lam : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hlam]
  let res : ℂ := ((Real.exp (-t * lam ^ α) : ℝ) : ℂ)
  let H : ℂ → ℂ := slitH α t lam
  change ((∫ x in a..b, H ((x : ℂ) - (c : ℂ) * Complex.I)) -
      (∫ x in a..b, H ((x : ℂ) + (c : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-c)..c, H ((b : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (-c)..c, H ((a : ℂ) + (y : ℂ) * Complex.I))) =
      2 * (Real.pi : ℂ) * Complex.I * res
  suffices hrect_H : ∀ {a b c : ℝ}, a < x₀ → x₀ < b → 0 < c → c < Real.pi →
      ((∫ x in a..b, H ((x : ℂ) - (c : ℂ) * Complex.I)) -
        (∫ x in a..b, H ((x : ℂ) + (c : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-c)..c, H ((b : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-c)..c, H ((a : ℂ) + (y : ℂ) * Complex.I))) =
        2 * (Real.pi : ℂ) * Complex.I * res from hrect_H ha hb hc hcpi
  · intro a b c ha hb hc hcpi
    let S : Set ℂ := {ζ : ℂ | |ζ.im| < Real.pi}
    have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hx₀S : (x₀ : ℂ) ∈ S := by simp [S, Real.pi_pos]
    let q : ℂ → ℂ := dslope Complex.exp (x₀ : ℂ)
    have hq_diff : DifferentiableOn ℂ q S :=
      (Complex.differentiableOn_dslope (hS_open.mem_nhds hx₀S)).mpr Complex.differentiable_exp.differentiableOn
    have hq_x₀ : q (x₀ : ℂ) = (lam : ℂ) := by
      dsimp [q]; rw [dslope_same, Complex.deriv_exp, hexp_x₀]
    have hq_ne : ∀ ζ ∈ S, q ζ ≠ 0 := by
      intro ζ hζ
      by_cases h : ζ = (x₀ : ℂ)
      · rw [h, hq_x₀]; exact_mod_cast hlam.ne'
      · dsimp [q]
        rw [dslope_of_ne _ h, slope_def_field]
        refine div_ne_zero ?_ (sub_ne_zero.mpr h)
        intro hsub
        have heq : Complex.exp ζ = Complex.exp (x₀ : ℂ) := sub_eq_zero.mp hsub
        rw [Complex.exp_eq_exp_iff_exists_int] at heq
        obtain ⟨k, hk⟩ := heq
        have him : ζ.im = k * (2 * Real.pi) := by
          have := congrArg Complex.im hk
          simpa [Complex.add_im, Complex.mul_im, mul_comm, mul_assoc, mul_left_comm] using this
        have hlt : |ζ.im| < Real.pi := hζ
        rw [him, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hlt
        have hk0 : k = 0 := by
          by_contra hk0
          have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
            have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
            exact_mod_cast this
          nlinarith [Real.pi_pos]
        rw [hk0] at hk
        simp at hk
        exact h hk
    let φ : ℂ → ℂ := fun ζ =>
      Complex.exp (-(t : ℂ) * Complex.exp ((α : ℂ) * ζ)) * Complex.exp ζ / q ζ
    have hφ_diff : DifferentiableOn ℂ φ S := by
      have hnum : Differentiable ℂ (fun ζ : ℂ =>
          Complex.exp (-(t : ℂ) * Complex.exp ((α : ℂ) * ζ)) * Complex.exp ζ) :=
        (Complex.differentiable_exp.comp
          (differentiable_const _ |>.mul
            (Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)))).mul
          Complex.differentiable_exp
      exact hnum.differentiableOn.div hq_diff hq_ne
    have hφ_x₀ : φ (x₀ : ℂ) = res := by
      dsimp [φ, res]
      rw [hq_x₀, hexp_x₀, mul_div_cancel_right₀ _ (by exact_mod_cast hlam.ne')]
      rw [Complex.ofReal_exp]
      congr 1
      have hlam_pow : Complex.exp ((α : ℂ) * (x₀ : ℂ)) = ((lam ^ α : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm, Real.rpow_def_of_pos hlam]
      rw [hlam_pow]
      push_cast; ring
    let G : ℂ → ℂ := dslope φ (x₀ : ℂ)
    have hG_diff : DifferentiableOn ℂ G S :=
      (Complex.differentiableOn_dslope (hS_open.mem_nhds hx₀S)).mpr hφ_diff
    have hG_eq : ∀ ζ ∈ S, ζ ≠ (x₀ : ℂ) → G ζ = H ζ - res * (ζ - (x₀ : ℂ))⁻¹ := by
      intro ζ hζ hne
      dsimp only [G, H, slitH]
      rw [dslope_of_ne _ hne, slope_def_field, hφ_x₀]
      dsimp only [φ, q]
      rw [dslope_of_ne _ hne, slope_def_field, hexp_x₀]
      have hsub_ne : ζ - (x₀ : ℂ) ≠ 0 := sub_ne_zero.mpr hne
      have hexp_ne : Complex.exp ζ - (lam : ℂ) ≠ 0 := by
        have hq0 := hq_ne ζ hζ
        dsimp [q] at hq0
        rw [dslope_of_ne _ hne, slope_def_field, hexp_x₀] at hq0
        exact (div_ne_zero_iff.mp hq0).1
      field_simp [hsub_ne, hexp_ne]
    -- Apply Cauchy rectangle theorem to G on rectangle [a, b] × [-c, c] ⊆ S
    let z₁ : ℂ := (a : ℂ) - (c : ℂ) * Complex.I
    let w₁ : ℂ := (b : ℂ) + (c : ℂ) * Complex.I
    have hrect_sub : uIcc z₁.re w₁.re ×ℂ uIcc z₁.im w₁.im ⊆ S := by
      intro ζ hζ
      rcases hζ with ⟨_, him⟩
      have hzim : z₁.im = -c := by simp [z₁]
      have hwim : w₁.im = c := by simp [w₁]
      rw [hzim, hwim, uIcc_of_le (by linarith)] at him
      change |ζ.im| < Real.pi
      rw [abs_lt]
      exact ⟨by linarith [him.1], by linarith [him.2]⟩
    have hG_zero := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G z₁ w₁
      (hG_diff.mono hrect_sub)
    have hzre : z₁.re = a := by simp [z₁]
    have hwre : w₁.re = b := by simp [w₁]
    have hzim : z₁.im = -c := by simp [z₁]
    have hwim : w₁.im = c := by simp [w₁]
    rw [hzre, hwre, hzim, hwim] at hG_zero
    -- Simplify the 4 edges of hG_zero using hG_eq
    have hne_bot : ∀ x : ℝ, ((x : ℂ) - (c : ℂ) * Complex.I) ≠ (x₀ : ℂ) := by
      intro x h; have := congrArg Complex.im h; simp at this; linarith
    have hne_top : ∀ x : ℝ, ((x : ℂ) + (c : ℂ) * Complex.I) ≠ (x₀ : ℂ) := by
      intro x h; have := congrArg Complex.im h; simp at this; linarith
    have hne_right : ∀ y : ℝ, ((b : ℂ) + (y : ℂ) * Complex.I) ≠ (x₀ : ℂ) := by
      intro y h; have := congrArg Complex.re h; simp at this; linarith
    have hne_left : ∀ y : ℝ, ((a : ℂ) + (y : ℂ) * Complex.I) ≠ (x₀ : ℂ) := by
      intro y h; have := congrArg Complex.re h; simp at this; linarith
    have hmem_bot : ∀ x : ℝ, ((x : ℂ) - (c : ℂ) * Complex.I) ∈ S := fun x => by
      change |((x : ℂ) - (c : ℂ) * Complex.I).im| < Real.pi
      simp [abs_of_pos hc, hcpi]
    have hmem_top : ∀ x : ℝ, ((x : ℂ) + (c : ℂ) * Complex.I) ∈ S := fun x => by
      change |((x : ℂ) + (c : ℂ) * Complex.I).im| < Real.pi
      simp [abs_of_pos hc, hcpi]
    have hmem_vert : ∀ (x₀' y : ℝ), y ∈ uIcc (-c) c → ((x₀' : ℂ) + (y : ℂ) * Complex.I) ∈ S := by
      intro x₀' y hy
      rw [uIcc_of_le (by linarith)] at hy
      change |((x₀' : ℂ) + (y : ℂ) * Complex.I).im| < Real.pi
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
      rw [abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hH_cont_S : ContinuousOn H (S \ {(x₀ : ℂ)}) := by
      have hH_diff : DifferentiableOn ℂ H (S \ {(x₀ : ℂ)}) := by
        intro ζ hζ
        have h1 : DifferentiableAt ℂ (fun w : ℂ => G w + res * (w - (x₀ : ℂ))⁻¹) ζ := by
          refine (hG_diff.differentiableAt (hS_open.mem_nhds hζ.1)).add
            ((differentiableAt_const res).mul ((differentiableAt_id.sub (differentiableAt_const _)).inv
              (sub_ne_zero.mpr hζ.2)))
        have heq_nhds : H =ᶠ[𝓝 ζ] (fun w : ℂ => G w + res * (w - (x₀ : ℂ))⁻¹) := by
          have hopen : IsOpen (S \ {(x₀ : ℂ)}) := hS_open.sdiff isClosed_singleton
          filter_upwards [hopen.mem_nhds hζ] with w hw
          rw [hG_eq w hw.1 hw.2]; ring
        exact (h1.congr_of_eventuallyEq heq_nhds).differentiableWithinAt
      exact hH_diff.continuousOn
    have hI_cont_S : ContinuousOn (fun ζ : ℂ => res * (ζ - (x₀ : ℂ))⁻¹) (S \ {(x₀ : ℂ)}) :=
      continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ =>
        sub_ne_zero.mpr hζ.2)
    have h1 : ∫ x in a..b, G ((x : ℂ) + ((-c : ℝ) : ℂ) * Complex.I) =
        (∫ x in a..b, H ((x : ℂ) - (c : ℂ) * Complex.I)) -
        res * (∫ x in a..b, ((x : ℂ) - (c : ℂ) * Complex.I - (x₀ : ℂ))⁻¹) := by
      have hcongr : EqOn (fun x : ℝ => G ((x : ℂ) + ((-c : ℝ) : ℂ) * Complex.I))
          (fun x : ℝ => H ((x : ℂ) - (c : ℂ) * Complex.I) -
            res * ((x : ℂ) - (c : ℂ) * Complex.I - (x₀ : ℂ))⁻¹) (uIcc a b) := by
        intro x _
        dsimp only
        rw [show (x : ℂ) + ((-c : ℝ) : ℂ) * Complex.I = (x : ℂ) - (c : ℂ) * Complex.I by push_cast; ring]
        exact hG_eq _ (hmem_bot x) (hne_bot x)
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul]
      · refine ContinuousOn.intervalIntegrable (hH_cont_S.comp
          (Complex.continuous_ofReal.sub continuous_const).continuousOn
          fun x _ => ⟨hmem_bot x, hne_bot x⟩)
      · refine ContinuousOn.intervalIntegrable (hI_cont_S.comp
          (Complex.continuous_ofReal.sub continuous_const).continuousOn
          fun x _ => ⟨hmem_bot x, hne_bot x⟩)
    have h2 : ∫ x in a..b, G ((x : ℂ) + (c : ℂ) * Complex.I) =
        (∫ x in a..b, H ((x : ℂ) + (c : ℂ) * Complex.I)) -
        res * (∫ x in a..b, ((x : ℂ) + (c : ℂ) * Complex.I - (x₀ : ℂ))⁻¹) := by
      have hcongr : EqOn (fun x : ℝ => G ((x : ℂ) + (c : ℂ) * Complex.I))
          (fun x : ℝ => H ((x : ℂ) + (c : ℂ) * Complex.I) -
            res * ((x : ℂ) + (c : ℂ) * Complex.I - (x₀ : ℂ))⁻¹) (uIcc a b) :=
        fun x _ => hG_eq _ (hmem_top x) (hne_top x)
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul]
      · refine ContinuousOn.intervalIntegrable (hH_cont_S.comp
          (Complex.continuous_ofReal.add continuous_const).continuousOn
          fun x _ => ⟨hmem_top x, hne_top x⟩)
      · refine ContinuousOn.intervalIntegrable (hI_cont_S.comp
          (Complex.continuous_ofReal.add continuous_const).continuousOn
          fun x _ => ⟨hmem_top x, hne_top x⟩)
    have h3 : ∫ y in (-c)..c, G ((b : ℂ) + (y : ℂ) * Complex.I) =
        (∫ y in (-c)..c, H ((b : ℂ) + (y : ℂ) * Complex.I)) -
        res * (∫ y in (-c)..c, ((b : ℂ) + (y : ℂ) * Complex.I - (x₀ : ℂ))⁻¹) := by
      have hcongr : EqOn (fun y : ℝ => G ((b : ℂ) + (y : ℂ) * Complex.I))
          (fun y : ℝ => H ((b : ℂ) + (y : ℂ) * Complex.I) -
            res * ((b : ℂ) + (y : ℂ) * Complex.I - (x₀ : ℂ))⁻¹) (uIcc (-c) c) :=
        fun y hy => hG_eq _ (hmem_vert b y hy) (hne_right y)
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul]
      · refine ContinuousOn.intervalIntegrable (hH_cont_S.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun y hy => ⟨hmem_vert b y hy, hne_right y⟩)
      · refine ContinuousOn.intervalIntegrable (hI_cont_S.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun y hy => ⟨hmem_vert b y hy, hne_right y⟩)
    have h4 : ∫ y in (-c)..c, G ((a : ℂ) + (y : ℂ) * Complex.I) =
        (∫ y in (-c)..c, H ((a : ℂ) + (y : ℂ) * Complex.I)) -
        res * (∫ y in (-c)..c, ((a : ℂ) + (y : ℂ) * Complex.I - (x₀ : ℂ))⁻¹) := by
      have hcongr : EqOn (fun y : ℝ => G ((a : ℂ) + (y : ℂ) * Complex.I))
          (fun y : ℝ => H ((a : ℂ) + (y : ℂ) * Complex.I) -
            res * ((a : ℂ) + (y : ℂ) * Complex.I - (x₀ : ℂ))⁻¹) (uIcc (-c) c) :=
        fun y hy => hG_eq _ (hmem_vert a y hy) (hne_left y)
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul]
      · refine ContinuousOn.intervalIntegrable (hH_cont_S.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun y hy => ⟨hmem_vert a y hy, hne_left y⟩)
      · refine ContinuousOn.intervalIntegrable (hI_cont_S.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun y hy => ⟨hmem_vert a y hy, hne_left y⟩)
    simp only [smul_eq_mul] at hG_zero
    rw [h1, h2, h3, h4] at hG_zero
    have hpole := rect_integral_inv_sub ha hb hc
    linear_combination hG_zero + res * hpole

private lemma slit_cauchy_cont_strip {α t lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (slitH α t lam) ({ζ : ℂ | |ζ.im| ≤ Real.pi} \ {((Real.log lam : ℝ) : ℂ)}) := by
  let x₀ : ℝ := Real.log lam
  have hexp_x₀ : Complex.exp (x₀ : ℂ) = (lam : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hlam]
  have hden_ne : ∀ ζ ∈ ({ζ : ℂ | |ζ.im| ≤ Real.pi} \ {(x₀ : ℂ)}),
      Complex.exp ζ - (lam : ℂ) ≠ 0 := by
    intro ζ hζ hsub
    have heq : Complex.exp ζ = Complex.exp (x₀ : ℂ) := by
      rw [hexp_x₀]; exact sub_eq_zero.mp hsub
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨k, hk⟩ := heq
    have him : ζ.im = k * (2 * Real.pi) := by
      have := congrArg Complex.im hk
      simpa [Complex.add_im, Complex.mul_im, mul_comm, mul_assoc, mul_left_comm] using this
    have hle : |ζ.im| ≤ Real.pi := hζ.1
    rw [him, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hle
    have hk0 : k = 0 := by
      by_contra hk0
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      nlinarith [Real.pi_pos]
    rw [hk0] at hk; simp at hk
    exact hζ.2 hk
  have hnum : Continuous (fun ζ : ℂ =>
      Complex.exp (-(t : ℂ) * Complex.exp ((α : ℂ) * ζ)) * Complex.exp ζ) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul continuous_id)))).mul
      Complex.continuous_exp
  exact hnum.continuousOn.div (Complex.continuous_exp.sub continuous_const).continuousOn hden_ne

private lemma slit_cauchy_rect_pi {α t lam : ℝ} (hlam : 0 < lam)
    {a b : ℝ} (ha : a < Real.log lam) (hb : Real.log lam < b) :
    ((∫ x in a..b, slitH α t lam ((x : ℂ) - (Real.pi : ℂ) * Complex.I)) -
      (∫ x in a..b, slitH α t lam ((x : ℂ) + (Real.pi : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-Real.pi)..Real.pi, slitH α t lam ((b : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (-Real.pi)..Real.pi, slitH α t lam ((a : ℂ) + (y : ℂ) * Complex.I))) =
      2 * (Real.pi : ℂ) * Complex.I * ((Real.exp (-t * lam ^ α) : ℝ) : ℂ) := by
  let x₀ : ℝ := Real.log lam
  let res : ℂ := ((Real.exp (-t * lam ^ α) : ℝ) : ℂ)
  let H : ℂ → ℂ := slitH α t lam
  have hH_cont_strip : ContinuousOn H ({ζ : ℂ | |ζ.im| ≤ Real.pi} \ {(x₀ : ℂ)}) :=
    slit_cauchy_cont_strip hlam
  have hrect_H : ∀ {a b c : ℝ}, a < x₀ → x₀ < b → 0 < c → c < Real.pi →
      ((∫ x in a..b, H ((x : ℂ) - (c : ℂ) * Complex.I)) -
        (∫ x in a..b, H ((x : ℂ) + (c : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-c)..c, H ((b : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-c)..c, H ((a : ℂ) + (y : ℂ) * Complex.I))) =
        2 * (Real.pi : ℂ) * Complex.I * res :=
    fun ha' hb' hc' hcpi' => slit_cauchy_rect_H hlam ha' hb' hc' hcpi'
  suffices hrect_pi : ∀ {a b : ℝ}, a < x₀ → x₀ < b →
      ((∫ x in a..b, H ((x : ℂ) - (Real.pi : ℂ) * Complex.I)) -
        (∫ x in a..b, H ((x : ℂ) + (Real.pi : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-Real.pi)..Real.pi, H ((b : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-Real.pi)..Real.pi, H ((a : ℂ) + (y : ℂ) * Complex.I))) =
        2 * (Real.pi : ℂ) * Complex.I * res from hrect_pi ha hb
  · intro a b ha hb
    have hnb : (𝓝[<] Real.pi).NeBot := nhdsWithin_Iio_neBot le_rfl
    have hlim_rect : Tendsto (fun c : ℝ =>
        (∫ x in a..b, H ((x : ℂ) - (c : ℂ) * Complex.I)) -
          (∫ x in a..b, H ((x : ℂ) + (c : ℂ) * Complex.I)) +
          Complex.I * (∫ y in (-c)..c, H ((b : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (-c)..c, H ((a : ℂ) + (y : ℂ) * Complex.I)))
        (𝓝[<] Real.pi)
        (𝓝 ((∫ x in a..b, H ((x : ℂ) - (Real.pi : ℂ) * Complex.I)) -
          (∫ x in a..b, H ((x : ℂ) + (Real.pi : ℂ) * Complex.I)) +
          Complex.I * (∫ y in (-Real.pi)..Real.pi, H ((b : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (-Real.pi)..Real.pi, H ((a : ℂ) + (y : ℂ) * Complex.I)))) := by
      -- Show all 4 integrals converge as c → π⁻
      have hbot_tend : Tendsto (fun c : ℝ => ∫ x in a..b, H ((x : ℂ) - (c : ℂ) * Complex.I))
          (𝓝[<] Real.pi) (𝓝 (∫ x in a..b, H ((x : ℂ) - (Real.pi : ℂ) * Complex.I))) := by
        let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (Real.pi / 2) Real.pi
        have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
        have hK_cont : ContinuousOn (fun p : ℝ × ℝ => H ((p.1 : ℂ) - (p.2 : ℂ) * Complex.I)) K := by
          refine hH_cont_strip.comp
            ((Complex.continuous_ofReal.comp continuous_fst).sub
              ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn ?_
          intro p hp
          refine ⟨?_, ?_⟩
          · change |((p.1 : ℂ) - (p.2 : ℂ) * Complex.I).im| ≤ Real.pi
            simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, add_zero, abs_neg]
            rw [abs_of_pos (by linarith [hp.2.1, Real.pi_pos])]
            exact hp.2.2
          · intro h; have hi := congrArg Complex.im h; simp at hi; linarith [hp.2.1, Real.pi_pos]
        obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hK_cont
        have hIoo : Ioo (Real.pi / 2) Real.pi ∈ 𝓝[<] Real.pi :=
          mem_nhdsWithin.mpr ⟨Ioi (Real.pi / 2), isOpen_Ioi, mem_Ioi.mpr (by linarith [Real.pi_pos]),
            fun c hc => ⟨hc.1, hc.2⟩⟩
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
          intervalIntegrable_const ?_
        · filter_upwards [hIoo] with c hc
          have hc1 : ContinuousOn (fun x : ℝ => H ((x : ℂ) - (c : ℂ) * Complex.I)) (uIcc a b) :=
            hH_cont_strip.comp (Complex.continuous_ofReal.sub continuous_const).continuousOn
              fun x _ => ⟨by
                change |((x : ℂ) - (c : ℂ) * Complex.I).im| ≤ Real.pi
                simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
                  Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, add_zero, abs_neg]
                rw [abs_of_pos (by linarith [hc.1, Real.pi_pos])]; exact hc.2.le,
                fun h => by have hi := congrArg Complex.im h; simp at hi; linarith [hc.1, Real.pi_pos]⟩
          exact (hc1.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
        · filter_upwards [hIoo] with c hc
          filter_upwards with x hx
          have hx' : x ∈ Icc a b := by
            rw [uIoc_of_le (by linarith)] at hx; exact ⟨hx.1.le, hx.2⟩
          exact hM (x, c) ⟨hx', hc.1.le, hc.2.le⟩
        · filter_upwards with x hx
          have hx' : x ∈ Icc a b := by
            rw [uIoc_of_le (by linarith)] at hx; exact ⟨hx.1.le, hx.2⟩
          have hc_mem : ((x : ℂ) - (Real.pi : ℂ) * Complex.I) ∈ {ζ : ℂ | |ζ.im| ≤ Real.pi} \ {(x₀ : ℂ)} := by
            refine ⟨?_, ?_⟩
            · change |((x : ℂ) - (Real.pi : ℂ) * Complex.I).im| ≤ Real.pi
              simp [abs_of_pos Real.pi_pos]
            · intro h; have hi := congrArg Complex.im h; simp [Real.pi_pos.ne'] at hi
          have hcont_c : ContinuousWithinAt (fun c : ℝ => H ((x : ℂ) - (c : ℂ) * Complex.I)) (Iio Real.pi) Real.pi := by
            have hmaps : MapsTo (fun c : ℝ => ((x : ℂ) - (c : ℂ) * Complex.I)) (Ioo (Real.pi / 2) Real.pi)
                ({ζ : ℂ | |ζ.im| ≤ Real.pi} \ {(x₀ : ℂ)}) := by
              intro c hc
              refine ⟨?_, ?_⟩
              · change |((x : ℂ) - (c : ℂ) * Complex.I).im| ≤ Real.pi
                simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
                  Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, add_zero, abs_neg]
                rw [abs_of_pos (by linarith [hc.1, Real.pi_pos])]; exact hc.2.le
              · intro h; have hi := congrArg Complex.im h; simp at hi; linarith [hc.1, Real.pi_pos]
            have hlin : Continuous (fun c : ℝ => ((x : ℂ) - (c : ℂ) * Complex.I)) :=
              continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
            have h1 := (hH_cont_strip _ hc_mem).comp
              (f := fun c : ℝ => ((x : ℂ) - (c : ℂ) * Complex.I))
              (hlin.continuousWithinAt (s := Ioo (Real.pi / 2) Real.pi) (x := Real.pi)) hmaps
            exact h1.mono_of_mem_nhdsWithin hIoo
          exact hcont_c
      have htop_tend : Tendsto (fun c : ℝ => ∫ x in a..b, H ((x : ℂ) + (c : ℂ) * Complex.I))
          (𝓝[<] Real.pi) (𝓝 (∫ x in a..b, H ((x : ℂ) + (Real.pi : ℂ) * Complex.I))) := by
        let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (Real.pi / 2) Real.pi
        have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
        have hK_cont : ContinuousOn (fun p : ℝ × ℝ => H ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) K := by
          refine hH_cont_strip.comp
            ((Complex.continuous_ofReal.comp continuous_fst).add
              ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn ?_
          intro p hp
          refine ⟨?_, ?_⟩
          · change |((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im| ≤ Real.pi
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
            rw [abs_of_pos (by linarith [hp.2.1, Real.pi_pos])]; exact hp.2.2
          · intro h; have hi := congrArg Complex.im h; simp at hi; linarith [hp.2.1, Real.pi_pos]
        obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hK_cont
        have hIoo : Ioo (Real.pi / 2) Real.pi ∈ 𝓝[<] Real.pi :=
          mem_nhdsWithin.mpr ⟨Ioi (Real.pi / 2), isOpen_Ioi, mem_Ioi.mpr (by linarith [Real.pi_pos]),
            fun c hc => ⟨hc.1, hc.2⟩⟩
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
          intervalIntegrable_const ?_
        · filter_upwards [hIoo] with c hc
          have hc1 : ContinuousOn (fun x : ℝ => H ((x : ℂ) + (c : ℂ) * Complex.I)) (uIcc a b) :=
            hH_cont_strip.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
              fun x _ => ⟨by
                change |((x : ℂ) + (c : ℂ) * Complex.I).im| ≤ Real.pi
                simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
                  Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
                rw [abs_of_pos (by linarith [hc.1, Real.pi_pos])]; exact hc.2.le,
                fun h => by have hi := congrArg Complex.im h; simp at hi; linarith [hc.1, Real.pi_pos]⟩
          exact (hc1.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
        · filter_upwards [hIoo] with c hc
          filter_upwards with x hx
          have hx' : x ∈ Icc a b := by
            rw [uIoc_of_le (by linarith)] at hx; exact ⟨hx.1.le, hx.2⟩
          exact hM (x, c) ⟨hx', hc.1.le, hc.2.le⟩
        · filter_upwards with x hx
          have hc_mem : ((x : ℂ) + (Real.pi : ℂ) * Complex.I) ∈ {ζ : ℂ | |ζ.im| ≤ Real.pi} \ {(x₀ : ℂ)} := by
            refine ⟨?_, ?_⟩
            · change |((x : ℂ) + (Real.pi : ℂ) * Complex.I).im| ≤ Real.pi
              simp [abs_of_pos Real.pi_pos]
            · intro h; have hi := congrArg Complex.im h; simp [Real.pi_pos.ne'] at hi
          have hmaps : MapsTo (fun c : ℝ => ((x : ℂ) + (c : ℂ) * Complex.I)) (Ioo (Real.pi / 2) Real.pi)
              ({ζ : ℂ | |ζ.im| ≤ Real.pi} \ {(x₀ : ℂ)}) := by
            intro c hc
            refine ⟨?_, ?_⟩
            · change |((x : ℂ) + (c : ℂ) * Complex.I).im| ≤ Real.pi
              simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
                Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
              rw [abs_of_pos (by linarith [hc.1, Real.pi_pos])]; exact hc.2.le
            · intro h; have hi := congrArg Complex.im h; simp at hi; linarith [hc.1, Real.pi_pos]
          have hlin : Continuous (fun c : ℝ => ((x : ℂ) + (c : ℂ) * Complex.I)) :=
            continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
          have h1 := (hH_cont_strip _ hc_mem).comp
            (f := fun c : ℝ => ((x : ℂ) + (c : ℂ) * Complex.I))
            (hlin.continuousWithinAt (s := Ioo (Real.pi / 2) Real.pi) (x := Real.pi)) hmaps
          exact h1.mono_of_mem_nhdsWithin hIoo
      have hvert_tend (x₁ : ℝ) (hx₁ : x₁ ≠ x₀) :
          Tendsto (fun c : ℝ => ∫ y in (-c)..c, H ((x₁ : ℂ) + (y : ℂ) * Complex.I))
            (𝓝[<] Real.pi) (𝓝 (∫ y in (-Real.pi)..Real.pi, H ((x₁ : ℂ) + (y : ℂ) * Complex.I))) := by
        have hcont_y : ContinuousOn (fun y : ℝ => H ((x₁ : ℂ) + (y : ℂ) * Complex.I)) (Icc (-Real.pi) Real.pi) := by
          refine hH_cont_strip.comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_
          intro y hy
          refine ⟨?_, ?_⟩
          · change |((x₁ : ℂ) + (y : ℂ) * Complex.I).im| ≤ Real.pi
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
            exact abs_le.mpr hy
          · intro h; have hr := congrArg Complex.re h; simp at hr; exact hx₁ hr
        have hint_pi : IntervalIntegrable (fun y : ℝ => H ((x₁ : ℂ) + (y : ℂ) * Complex.I)) volume (-Real.pi) Real.pi :=
          hcont_y.intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
        have h1 : ContinuousOn (fun t : ℝ => ∫ y in (0 : ℝ)..t, H ((x₁ : ℂ) + (y : ℂ) * Complex.I))
            (Icc (-Real.pi) Real.pi) := by
          have h0mem : (0 : ℝ) ∈ uIcc (-Real.pi) Real.pi := by
            rw [uIcc_of_le (by linarith [Real.pi_pos])]
            exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          have h1' := intervalIntegral.continuousOn_primitive_interval' hint_pi h0mem
          rwa [uIcc_of_le (by linarith [Real.pi_pos])] at h1'
        have hsplit : ∀ c ∈ Ioo (0 : ℝ) Real.pi,
            (∫ y in (-c)..c, H ((x₁ : ℂ) + (y : ℂ) * Complex.I)) =
            (∫ y in (0 : ℝ)..c, H ((x₁ : ℂ) + (y : ℂ) * Complex.I)) -
            (∫ y in (0 : ℝ)..(-c), H ((x₁ : ℂ) + (y : ℂ) * Complex.I)) := by
          intro c hc
          have hi1 : IntervalIntegrable (fun y : ℝ => H ((x₁ : ℂ) + (y : ℂ) * Complex.I)) volume (-c) 0 :=
            (hcont_y.mono (by rw [uIcc_of_le (by linarith [hc.1])]; intro y hy; exact ⟨by linarith [hy.1, hc.2], by linarith [hy.2, Real.pi_pos]⟩)).intervalIntegrable
          have hi2 : IntervalIntegrable (fun y : ℝ => H ((x₁ : ℂ) + (y : ℂ) * Complex.I)) volume 0 c :=
            (hcont_y.mono (by rw [uIcc_of_le hc.1.le]; intro y hy; exact ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, hc.2]⟩)).intervalIntegrable
          rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
            intervalIntegral.integral_symm 0 (-c)]
          ring
        have hsplit_pi : (∫ y in (-Real.pi)..Real.pi, H ((x₁ : ℂ) + (y : ℂ) * Complex.I)) =
            (∫ y in (0 : ℝ)..Real.pi, H ((x₁ : ℂ) + (y : ℂ) * Complex.I)) -
            (∫ y in (0 : ℝ)..(-Real.pi), H ((x₁ : ℂ) + (y : ℂ) * Complex.I)) := by
          have hi1 : IntervalIntegrable (fun y : ℝ => H ((x₁ : ℂ) + (y : ℂ) * Complex.I)) volume (-Real.pi) 0 :=
            (hcont_y.mono (by rw [uIcc_of_le (by linarith [Real.pi_pos])]; intro y hy; exact ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩)).intervalIntegrable
          have hi2 : IntervalIntegrable (fun y : ℝ => H ((x₁ : ℂ) + (y : ℂ) * Complex.I)) volume 0 Real.pi :=
            (hcont_y.mono (by rw [uIcc_of_le Real.pi_pos.le]; intro y hy; exact ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩)).intervalIntegrable
          rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
            intervalIntegral.integral_symm 0 (-Real.pi)]
          ring
        have hIoo : Ioo (0 : ℝ) Real.pi ∈ 𝓝[<] Real.pi :=
          mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, Real.pi_pos, fun c hc => ⟨hc.1, hc.2⟩⟩
        rw [hsplit_pi]
        refine Filter.Tendsto.congr' (by filter_upwards [hIoo] with c hc; exact (hsplit c hc).symm) ?_
        have hp1 : Tendsto (fun c : ℝ => ∫ y in (0 : ℝ)..c, H ((x₁ : ℂ) + (y : ℂ) * Complex.I))
            (𝓝[<] Real.pi) (𝓝 (∫ y in (0 : ℝ)..Real.pi, H ((x₁ : ℂ) + (y : ℂ) * Complex.I))) :=
          (h1 Real.pi ⟨by linarith [Real.pi_pos], le_rfl⟩).tendsto.mono_left
            (nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, Real.pi_pos,
              fun c hc => ⟨by have hc1 : 0 < c := hc.1; linarith [Real.pi_pos], le_of_lt hc.2⟩⟩))
        have hneg : Tendsto (fun c : ℝ => -c) (𝓝[<] Real.pi) (𝓝[Icc (-Real.pi) Real.pi] (-Real.pi)) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            by filter_upwards [hIoo] with c hc; exact ⟨by linarith [hc.2], by linarith [hc.1, Real.pi_pos]⟩⟩
        have hp2 : Tendsto (fun c : ℝ => ∫ y in (0 : ℝ)..(-c), H ((x₁ : ℂ) + (y : ℂ) * Complex.I))
            (𝓝[<] Real.pi) (𝓝 (∫ y in (0 : ℝ)..(-Real.pi), H ((x₁ : ℂ) + (y : ℂ) * Complex.I))) :=
          (h1 (-Real.pi) ⟨le_rfl, by linarith [Real.pi_pos]⟩).tendsto.comp hneg
        exact hp1.sub hp2
      exact ((hbot_tend.sub htop_tend).add (tendsto_const_nhds.mul (hvert_tend b hb.ne'))).sub
        (tendsto_const_nhds.mul (hvert_tend a ha.ne))
    refine tendsto_nhds_unique hlim_rect (tendsto_const_nhds.congr' ?_)
    have hIoo : Ioo (0 : ℝ) Real.pi ∈ 𝓝[<] Real.pi :=
      mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, Real.pi_pos, fun c hc => ⟨hc.1, hc.2⟩⟩
    filter_upwards [hIoo] with c hc
    exact (hrect_H ha hb hc.1 hc.2).symm

/-- Slit-plane Cauchy formula: for `0 < α < 1/2`, `t > 0`, `lam > 0`,
`exp(-t * lam^α) = (1 / π) * ∫ u in Ioi 0, Im(exp(-t * u^α * exp(-i π α))) / (u + lam)`. -/
lemma slit_cauchy_formula {α t lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (ht : 0 < t) (hlam : 0 < lam) :
    Real.exp (-t * lam ^ α) =
      (1 / Real.pi) *
        ∫ u in Ioi (0 : ℝ),
          (Complex.exp (-(t : ℂ) * ((u ^ α : ℝ) : ℂ) *
            Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I))).im / (u + lam) := by
  let x₀ : ℝ := Real.log lam
  have hcos_pos : 0 < Real.cos (Real.pi * α) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  let res : ℂ := ((Real.exp (-t * lam ^ α) : ℝ) : ℂ)
  let H : ℂ → ℂ := slitH α t lam
  have hH_norm_le : ∀ {x y : ℝ}, |y| ≤ Real.pi →
      ‖Complex.exp (-(t : ℂ) * Complex.exp ((α : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
        Real.exp (-t * Real.exp (α * x) * Real.cos (Real.pi * α)) := by
    intro x y hy
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre_inner : (-(t : ℂ) * Complex.exp ((α : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))).re =
        -t * Real.exp (α * x) * Real.cos (α * y) := by
      have hmul : (α : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) =
          ((α * x : ℝ) : ℂ) + ((α * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hmul, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_re]
      simp [mul_assoc]
    rw [hre_inner]
    have hcos_le : Real.cos (Real.pi * α) ≤ Real.cos (α * y) := by
      have habs : |α * y| ≤ Real.pi * α := by
        rw [abs_mul, abs_of_pos hα0]; nlinarith
      rw [← Real.cos_abs (α * y)]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, by nlinarith [Real.pi_pos]⟩
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ habs
    have hfac : 0 ≤ t * Real.exp (α * x) := by positivity
    nlinarith
  have hH_cont_strip : ContinuousOn H ({ζ : ℂ | |ζ.im| ≤ Real.pi} \ {(x₀ : ℂ)}) :=
    slit_cauchy_cont_strip hlam
  have hrect_pi : ∀ {a b : ℝ}, a < x₀ → x₀ < b →
      ((∫ x in a..b, H ((x : ℂ) - (Real.pi : ℂ) * Complex.I)) -
        (∫ x in a..b, H ((x : ℂ) + (Real.pi : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-Real.pi)..Real.pi, H ((b : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-Real.pi)..Real.pi, H ((a : ℂ) + (y : ℂ) * Complex.I))) =
        2 * (Real.pi : ℂ) * Complex.I * res :=
    fun ha' hb' => slit_cauchy_rect_pi hlam ha' hb'
  -- Step 3: Identify H(x - πI) - H(x + πI), bound vertical edges as N → ∞, substitute u = exp x
  let fReal : ℝ → ℝ := fun x =>
    (Complex.exp (-(t : ℂ) * ((Real.exp (α * x) : ℝ) : ℂ) *
      Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I))).im * (Real.exp x / (Real.exp x + lam))
  have hdiff_pt (x : ℝ) : H ((x : ℂ) - (Real.pi : ℂ) * Complex.I) - H ((x : ℂ) + (Real.pi : ℂ) * Complex.I) =
      2 * Complex.I * (fReal x : ℂ) := by
    let w : ℂ := Complex.exp (-(t : ℂ) * ((Real.exp (α * x) : ℝ) : ℂ) *
      Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I))
    have hexp_m : Complex.exp ((x : ℂ) - (Real.pi : ℂ) * Complex.I) = -((Real.exp x : ℝ) : ℂ) := by
      rw [show (x : ℂ) - (Real.pi : ℂ) * Complex.I = (x : ℂ) + (-(Real.pi : ℂ)) * Complex.I by ring,
        Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
      simp [Complex.cos_pi, Complex.sin_pi]
    have hexp_p : Complex.exp ((x : ℂ) + (Real.pi : ℂ) * Complex.I) = -((Real.exp x : ℝ) : ℂ) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
      simp [Complex.cos_pi, Complex.sin_pi]
    have hfac : (-((Real.exp x : ℝ) : ℂ)) / (-((Real.exp x : ℝ) : ℂ) - (lam : ℂ)) =
        ((Real.exp x / (Real.exp x + lam) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_add]
      rw [show -((Real.exp x : ℝ) : ℂ) - (lam : ℂ) = -(((Real.exp x : ℝ) : ℂ) + (lam : ℂ)) by ring,
        div_neg, neg_div, neg_neg]
    have hw_m : Complex.exp (-(t : ℂ) * Complex.exp ((α : ℂ) * ((x : ℂ) - (Real.pi : ℂ) * Complex.I))) = w := by
      dsimp only [w]
      congr 1
      rw [show (α : ℂ) * ((x : ℂ) - (Real.pi : ℂ) * Complex.I) =
        ((α * x : ℝ) : ℂ) + (-((Real.pi * α : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_add, ← Complex.ofReal_exp]; ring
    have hw_p : Complex.exp (-(t : ℂ) * Complex.exp ((α : ℂ) * ((x : ℂ) + (Real.pi : ℂ) * Complex.I))) =
        starRingEnd ℂ w := by
      dsimp only [w]
      rw [← Complex.exp_conj, map_mul, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofReal,
        ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      congr 1
      rw [show (α : ℂ) * ((x : ℂ) + (Real.pi : ℂ) * Complex.I) =
        ((α * x : ℝ) : ℂ) + ((Real.pi * α : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, ← Complex.ofReal_exp]; ring
    change H ((x : ℂ) - (Real.pi : ℂ) * Complex.I) - H ((x : ℂ) + (Real.pi : ℂ) * Complex.I) =
      2 * Complex.I * ((w.im * (Real.exp x / (Real.exp x + lam)) : ℝ) : ℂ)
    dsimp only [H, slitH]
    rw [hexp_m, hexp_p, hw_m, hw_p, mul_div_assoc, mul_div_assoc, hfac, ← sub_mul,
      Complex.sub_conj, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hfReal_int : Integrable fReal volume := by
    have hf_cont : Continuous fReal := by
      dsimp [fReal]
      refine (Complex.continuous_im.comp (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).mul continuous_const))).mul
        (Real.continuous_exp.div (Real.continuous_exp.add continuous_const)
          fun x => (by positivity : (0 : ℝ) < Real.exp x + lam).ne')
    have hint_neg : IntegrableOn fReal (Iic 0) := by
      have hdom : IntegrableOn (fun x : ℝ => Real.exp x / lam) (Iic 0) := by
        have h1 : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ici 0) := by
          rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
          exact (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
            (fun x _ => by simp) measurableSet_Ioi
        have h2 : IntegrableOn (fun x : ℝ => Real.exp x) (Iic 0) := by
          have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ))
          have hpre : Neg.neg ⁻¹' Ici (0 : ℝ) = Iic (0 : ℝ) := by ext x; simp
          have := hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
            (s := Ici 0) (f := fun x : ℝ => Real.exp (-x)) |>.mpr h1
          rw [hpre] at this
          exact this.congr_fun (fun x _ => by simp) measurableSet_Iic
        exact h2.div_const lam
      refine hdom.mono' hf_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x _
      dsimp [fReal]
      rw [abs_mul, abs_of_pos (by positivity : 0 < Real.exp x / (Real.exp x + lam))]
      have him_le : |(Complex.exp (-(t : ℂ) * ((Real.exp (α * x) : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I))).im| ≤ 1 := by
        have h2 : Complex.exp (-(t : ℂ) * ((Real.exp (α * x) : ℝ) : ℂ) *
            Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)) =
            Complex.exp (-(t : ℂ) * Complex.exp ((α : ℂ) * ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I))) := by
          congr 1
          rw [show (α : ℂ) * ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I) =
            ((α * x : ℝ) : ℂ) + (-((Real.pi * α : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            Complex.exp_add, ← Complex.ofReal_exp]; ring
        rw [h2]
        have h1 := Complex.abs_im_le_norm (Complex.exp (-(t : ℂ) * Complex.exp ((α : ℂ) * ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I))))
        have h3 := hH_norm_le (x := x) (y := -Real.pi) (by simp [abs_of_pos Real.pi_pos])
        have h4 : Real.exp (-t * Real.exp (α * x) * Real.cos (Real.pi * α)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have : 0 ≤ t * Real.exp (α * x) * Real.cos (Real.pi * α) := by positivity
            linarith)
        exact h1.trans (h3.trans h4)
      have hfrac : Real.exp x / (Real.exp x + lam) ≤ Real.exp x / lam :=
        div_le_div_of_nonneg_left (Real.exp_pos x).le hlam (by linarith [Real.exp_pos x])
      calc _ ≤ 1 * (Real.exp x / (Real.exp x + lam)) :=
            mul_le_mul_of_nonneg_right him_le (by positivity)
        _ ≤ Real.exp x / lam := by rw [one_mul]; exact hfrac
    have hint_pos : IntegrableOn fReal (Ioi 0) := by
      let c₀ : ℝ := t * Real.cos (Real.pi * α) * α
      have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
      have hdom : IntegrableOn (fun x : ℝ => Real.exp (-c₀ * x)) (Ioi 0) :=
        integrableOn_exp_mul_Ioi (by linarith) 0
      refine hdom.mono' hf_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      dsimp [fReal]
      rw [abs_mul, abs_of_pos (by positivity : 0 < Real.exp x / (Real.exp x + lam))]
      have hfrac : Real.exp x / (Real.exp x + lam) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      have him_le : |(Complex.exp (-(t : ℂ) * ((Real.exp (α * x) : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I))).im| ≤ Real.exp (-c₀ * x) := by
        have h2 : Complex.exp (-(t : ℂ) * ((Real.exp (α * x) : ℝ) : ℂ) *
            Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)) =
            Complex.exp (-(t : ℂ) * Complex.exp ((α : ℂ) * ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I))) := by
          congr 1
          rw [show (α : ℂ) * ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I) =
            ((α * x : ℝ) : ℂ) + (-((Real.pi * α : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            Complex.exp_add, ← Complex.ofReal_exp]; ring
        rw [h2]
        have h1 := Complex.abs_im_le_norm (Complex.exp (-(t : ℂ) * Complex.exp ((α : ℂ) * ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I))))
        have h3 := hH_norm_le (x := x) (y := -Real.pi) (by simp [abs_of_pos Real.pi_pos])
        have hexp_ge : α * x ≤ Real.exp (α * x) := by linarith [Real.add_one_le_exp (α * x)]
        have h4 : Real.exp (-t * Real.exp (α * x) * Real.cos (Real.pi * α)) ≤ Real.exp (-c₀ * x) :=
          Real.exp_le_exp.mpr (by dsimp [c₀]; nlinarith [ht, hcos_pos])
        exact h1.trans (h3.trans h4)
      calc _ ≤ Real.exp (-c₀ * x) * 1 := mul_le_mul him_le hfrac (by positivity) (Real.exp_pos _).le
        _ = Real.exp (-c₀ * x) := mul_one _
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hint_neg.union hint_pos
  -- Take N → ∞ in hrect_pi (-N) N
  have hhoriz_tend : Tendsto (fun N : ℕ =>
      (∫ x in (-(N : ℝ))..(N : ℝ), H ((x : ℂ) - (Real.pi : ℂ) * Complex.I)) -
      (∫ x in (-(N : ℝ))..(N : ℝ), H ((x : ℂ) + (Real.pi : ℂ) * Complex.I)))
      atTop (𝓝 (2 * Complex.I * ((∫ x : ℝ, fReal x : ℝ) : ℂ))) := by
    have hrew (N : ℕ) :
        (∫ x in (-(N : ℝ))..(N : ℝ), H ((x : ℂ) - (Real.pi : ℂ) * Complex.I)) -
        (∫ x in (-(N : ℝ))..(N : ℝ), H ((x : ℂ) + (Real.pi : ℂ) * Complex.I)) =
        2 * Complex.I * ((∫ x in (-(N : ℝ))..(N : ℝ), fReal x : ℝ) : ℂ) := by
      have hi_m : IntervalIntegrable (fun x : ℝ => H ((x : ℂ) - (Real.pi : ℂ) * Complex.I))
          volume (-(N : ℝ)) (N : ℝ) :=
        (hH_cont_strip.comp (Complex.continuous_ofReal.sub continuous_const).continuousOn
          fun x _ => ⟨by change |((x : ℂ) - (Real.pi : ℂ) * Complex.I).im| ≤ Real.pi; simp [abs_of_pos Real.pi_pos],
            fun h => by have hi := congrArg Complex.im h; simp [Real.pi_pos.ne'] at hi⟩).intervalIntegrable
      have hi_p : IntervalIntegrable (fun x : ℝ => H ((x : ℂ) + (Real.pi : ℂ) * Complex.I))
          volume (-(N : ℝ)) (N : ℝ) :=
        (hH_cont_strip.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
          fun x _ => ⟨by change |((x : ℂ) + (Real.pi : ℂ) * Complex.I).im| ≤ Real.pi; simp [abs_of_pos Real.pi_pos],
            fun h => by have hi := congrArg Complex.im h; simp [Real.pi_pos.ne'] at hi⟩).intervalIntegrable
      rw [← intervalIntegral.integral_sub hi_m hi_p]
      simp_rw [hdiff_pt]
      rw [intervalIntegral.integral_const_mul]
      congr 1
      change ∫ x in (-(N : ℝ))..(N : ℝ), Complex.ofRealLI (fReal x) = Complex.ofRealLI _
      exact Complex.ofRealLI.intervalIntegral_comp_comm fReal
    simp_rw [hrew]
    have hlim : Tendsto (fun N : ℕ => ∫ x in (-(N : ℝ))..(N : ℝ), fReal x) atTop (𝓝 (∫ x : ℝ, fReal x)) :=
      MeasureTheory.intervalIntegral_tendsto_integral hfReal_int
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim)
  have hleft_tend : Tendsto (fun N : ℕ => ∫ y in (-Real.pi)..Real.pi, H (((-(N : ℝ)) : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun N : ℕ => (2 * Real.pi) * ((2 / lam) * Real.exp (-(N : ℝ)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => Real.exp (-(N : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      simpa using (h1.const_mul (2 / lam)).const_mul (2 * Real.pi)
    refine squeeze_zero_norm' ?_ hdom
    have hN0 : ∀ᶠ N : ℕ in atTop, Real.exp (-(N : ℝ)) ≤ lam / 2 :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).eventually
        (Iic_mem_nhds (by positivity))
    filter_upwards [hN0] with N hN
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (2 / lam) * Real.exp (-(N : ℝ))) ?_).trans ?_
    · intro y hy
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hy
      have hy_abs : |y| ≤ Real.pi := abs_le.mpr ⟨hy.1.le, hy.2⟩
      dsimp only [H, slitH]
      have hnorm_e : ‖Complex.exp (((-(N : ℝ)) : ℂ) + (y : ℂ) * Complex.I)‖ = Real.exp (-(N : ℝ)) := by
        rw [Complex.norm_exp]; simp
      rw [norm_div, norm_mul, hnorm_e]
      have h1 : ‖Complex.exp (-(t : ℂ) * Complex.exp ((α : ℂ) * (((-(N : ℝ)) : ℂ) + (y : ℂ) * Complex.I)))‖ ≤ 1 := by
        have h1' := (hH_norm_le (x := -(N : ℝ)) (y := y) hy_abs).trans (Real.exp_le_one_iff.mpr (by
          have : 0 ≤ t * Real.exp (α * -(N : ℝ)) * Real.cos (Real.pi * α) := by positivity
          linarith))
        simpa only [Complex.ofReal_neg] using h1'
      have hden : lam / 2 ≤ ‖Complex.exp (((-(N : ℝ)) : ℂ) + (y : ℂ) * Complex.I) - (lam : ℂ)‖ := by
        have hrev := norm_sub_norm_le (lam : ℂ) (Complex.exp (((-(N : ℝ)) : ℂ) + (y : ℂ) * Complex.I))
        rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hlam.le, hnorm_e] at hrev
        linarith
      calc _ ≤ (1 * Real.exp (-(N : ℝ))) / (lam / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
              (by positivity) hden
        _ = (2 / lam) * Real.exp (-(N : ℝ)) := by ring
    · rw [sub_neg_eq_add, abs_of_pos (by linarith [Real.pi_pos])]
      ring_nf; exact le_rfl
  have hright_tend : Tendsto (fun N : ℕ => ∫ y in (-Real.pi)..Real.pi, H (((N : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun N : ℕ => (2 * Real.pi) * (2 * Real.exp (-t * Real.exp (α * (N : ℝ)) * Real.cos (Real.pi * α))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => -t * Real.exp (α * (N : ℝ)) * Real.cos (Real.pi * α)) atTop atBot := by
        have he : Tendsto (fun N : ℕ => Real.exp (α * (N : ℝ))) atTop atTop :=
          Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hα0)
        have hm : Tendsto (fun N : ℕ => (t * Real.cos (Real.pi * α)) * Real.exp (α * (N : ℝ))) atTop atTop :=
          he.const_mul_atTop (mul_pos ht hcos_pos)
        exact (tendsto_neg_atTop_atBot.comp hm).congr fun N => by dsimp; ring
      simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul 2).const_mul (2 * Real.pi)
    refine squeeze_zero_norm' ?_ hdom
    have hN0 : ∀ᶠ N : ℕ in atTop, 2 * lam ≤ Real.exp (N : ℝ) :=
      (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 * lam))
    filter_upwards [hN0] with N hN
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 2 * Real.exp (-t * Real.exp (α * (N : ℝ)) * Real.cos (Real.pi * α))) ?_).trans ?_
    · intro y hy
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hy
      have hy_abs : |y| ≤ Real.pi := abs_le.mpr ⟨hy.1.le, hy.2⟩
      dsimp only [H, slitH]
      have hnorm_e : ‖Complex.exp (((N : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ = Real.exp (N : ℝ) := by
        rw [Complex.norm_exp]; simp
      rw [norm_div, norm_mul, hnorm_e]
      have h1 := hH_norm_le (x := (N : ℝ)) (y := y) hy_abs
      have hden : Real.exp (N : ℝ) / 2 ≤ ‖Complex.exp (((N : ℝ) : ℂ) + (y : ℂ) * Complex.I) - (lam : ℂ)‖ := by
        have hrev := norm_sub_norm_le (Complex.exp (((N : ℝ) : ℂ) + (y : ℂ) * Complex.I)) (lam : ℂ)
        rw [Complex.norm_real, Real.norm_of_nonneg hlam.le, hnorm_e] at hrev
        linarith
      calc _ ≤ (Real.exp (-t * Real.exp (α * (N : ℝ)) * Real.cos (Real.pi * α)) * Real.exp (N : ℝ)) /
            (Real.exp (N : ℝ) / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
              (by positivity) hden
        _ = 2 * Real.exp (-t * Real.exp (α * (N : ℝ)) * Real.cos (Real.pi * α)) := by
            field_simp [(Real.exp_pos (N : ℝ)).ne']
    · rw [sub_neg_eq_add, abs_of_pos (by linarith [Real.pi_pos])]
      ring_nf; exact le_rfl
  have heq_lim : 2 * Complex.I * ((∫ x : ℝ, fReal x : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * Complex.I * res := by
    have htotal : Tendsto (fun N : ℕ =>
        (∫ x in (-(N : ℝ))..(N : ℝ), H ((x : ℂ) - (Real.pi : ℂ) * Complex.I)) -
        (∫ x in (-(N : ℝ))..(N : ℝ), H ((x : ℂ) + (Real.pi : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-Real.pi)..Real.pi, H (((N : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-Real.pi)..Real.pi, H (((-(N : ℝ)) : ℂ) + (y : ℂ) * Complex.I)))
        atTop (𝓝 (2 * Complex.I * ((∫ x : ℝ, fReal x : ℝ) : ℂ))) := by
      simpa using (hhoriz_tend.add (tendsto_const_nhds.mul hright_tend)).sub
        (tendsto_const_nhds.mul hleft_tend)
    have hconst : Tendsto (fun N : ℕ =>
        (∫ x in (-(N : ℝ))..(N : ℝ), H ((x : ℂ) - (Real.pi : ℂ) * Complex.I)) -
        (∫ x in (-(N : ℝ))..(N : ℝ), H ((x : ℂ) + (Real.pi : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-Real.pi)..Real.pi, H (((N : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-Real.pi)..Real.pi, H (((-(N : ℝ)) : ℂ) + (y : ℂ) * Complex.I)))
        atTop (𝓝 (2 * (Real.pi : ℂ) * Complex.I * res)) := by
      refine tendsto_const_nhds.congr' ?_
      have h1 : ∀ᶠ N : ℕ in atTop, -(N : ℝ) < x₀ :=
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).eventually (eventually_lt_atBot x₀)
      have h2 : ∀ᶠ N : ℕ in atTop, x₀ < (N : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop x₀)
      filter_upwards [h1, h2] with N hN1 hN2
      simpa using (hrect_pi hN1 hN2).symm
    exact tendsto_nhds_unique htotal hconst
  have hreal_eq : Real.exp (-t * lam ^ α) = (1 / Real.pi) * ∫ x : ℝ, fReal x := by
    have hdiv : ((∫ x : ℝ, fReal x : ℝ) : ℂ) = (Real.pi : ℂ) * res := by
      have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
      apply mul_left_cancel₀ h2I
      calc (2 : ℂ) * Complex.I * ((∫ x : ℝ, fReal x : ℝ) : ℂ)
          = 2 * (Real.pi : ℂ) * Complex.I * res := heq_lim
        _ = (2 : ℂ) * Complex.I * ((Real.pi : ℂ) * res) := by ring
    have hR : ∫ x : ℝ, fReal x = Real.pi * Real.exp (-t * lam ^ α) :=
      Complex.ofReal_injective (by simpa [res] using hdiv)
    rw [hR]; field_simp [Real.pi_pos.ne']
  rw [hreal_eq]
  congr 1
  -- Substitute u = Real.exp x
  have hexp_img : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_univ, true_and, mem_Ioi]
    exact ⟨fun ⟨x, hx⟩ => hx ▸ Real.exp_pos x, fun hu => ⟨Real.log u, Real.exp_log hu⟩⟩
  have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := (univ : Set ℝ)) (f := Real.exp) (f' := Real.exp)
    (g := fun u : ℝ => (Complex.exp (-(t : ℂ) * ((u ^ α : ℝ) : ℂ) *
      Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I))).im / (u + lam))
    MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn
  rw [hexp_img, Measure.restrict_univ] at hch
  rw [hch]
  congr 1; ext x
  simp only [smul_eq_mul, abs_of_pos (Real.exp_pos x), fReal]
  have hpow : (Real.exp x) ^ α = Real.exp (α * x) := by
    rw [← Real.exp_mul, mul_comm]
  rw [hpow]; ring

/-- Elementary uniform bound: `w^(-n/2) * exp(-A / w) ≤ (1 / A)^(n/2) * (n! + 1)` for `w > 0, A > 0`. -/
lemma rpow_neg_half_mul_exp_neg_div_le (n : ℕ) {A w : ℝ} (hA : 0 < A) (hw : 0 < w) :
    w ^ (-((n : ℝ) / 2)) * Real.exp (-A / w) ≤ (1 / A) ^ ((n : ℝ) / 2) * ((n.factorial : ℝ) + 1) := by
  let v : ℝ := A / w
  have hv : 0 < v := div_pos hA hw
  have hw_eq : w ^ (-((n : ℝ) / 2)) = (1 / A) ^ ((n : ℝ) / 2) * v ^ ((n : ℝ) / 2) := by
    have hv_eq : w = A / v := by dsimp [v]; field_simp [hA.ne', hw.ne']
    rw [hv_eq, Real.div_rpow hA.le hv.le, Real.rpow_neg hA.le, Real.rpow_neg hv.le,
      Real.div_rpow zero_le_one hA.le, Real.one_rpow]
    field_simp [(Real.rpow_pos_of_pos hA _).ne', (Real.rpow_pos_of_pos hv _).ne']
  rw [hw_eq, show -A / w = -v by dsimp [v]; ring, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos (one_div_pos.mpr hA) _).le
  have hv_le : v ^ ((n : ℝ) / 2) ≤ ((n.factorial : ℝ) + 1) * Real.exp v := by
    have hpow : v ^ n / (n.factorial : ℝ) ≤ Real.exp v := Real.pow_div_factorial_le_exp v hv.le n
    have h1 : (1 : ℝ) ≤ Real.exp v := Real.one_le_exp hv.le
    have hvn : v ^ n ≤ (n.factorial : ℝ) * Real.exp v := by
      have hfac : (0 : ℝ) < n.factorial := by positivity
      rwa [div_le_iff₀ hfac, mul_comm] at hpow
    rcases le_total v 1 with hv1 | h1v
    · have hle1 : v ^ ((n : ℝ) / 2) ≤ 1 := Real.rpow_le_one hv.le hv1 (by positivity)
      have hfac : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
      nlinarith
    · have hle_n : v ^ ((n : ℝ) / 2) ≤ v ^ n := by
        rw [← Real.rpow_natCast v n]
        exact Real.rpow_le_rpow_of_exponent_le h1v (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
  rw [Real.exp_neg]
  calc v ^ ((n : ℝ) / 2) * (Real.exp v)⁻¹
      ≤ (((n.factorial : ℝ) + 1) * Real.exp v) * (Real.exp v)⁻¹ :=
        mul_le_mul_of_nonneg_right hv_le (inv_nonneg.mpr (Real.exp_pos v).le)
    _ = (n.factorial : ℝ) + 1 := mul_inv_cancel_right₀ (Real.exp_pos v).ne' _

/-- Gamma scaling integral: `∫ u in Ioi 0, u^b * exp(-s * u) = Γ(b + 1) * s^(-(b + 1))` for `b ≥ 0, s > 0`. -/
lemma integral_rpow_mul_exp_neg_mul {b s : ℝ} (hb : 0 ≤ b) (hs : 0 < s) :
    ∫ u in Ioi (0 : ℝ), u ^ b * Real.exp (-s * u) = Real.Gamma (b + 1) * s ^ (-(b + 1)) := by
  let ψ : ℝ → ℝ := fun v => v / s
  have hψ_deriv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (1 / s) (Ioi 0) v := fun v _ => by
    have h := (hasDerivAt_id v).div_const s
    simpa [ψ, one_div] using h.hasDerivWithinAt
  have hψ_inj : InjOn ψ (Ioi 0) := fun x _ y _ hxy => by
    dsimp [ψ] at hxy; field_simp [hs.ne'] at hxy; exact hxy
  have hψ_img : ψ '' Ioi 0 = Ioi 0 := by
    ext u; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨v, hv, h⟩ => h ▸ div_pos hv hs, fun hu => ⟨s * u, mul_pos hs hu, by dsimp [ψ]; field_simp [hs.ne']⟩⟩
  have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Ioi (0 : ℝ)) (f := ψ) (f' := fun _ => 1 / s)
    (g := fun u => u ^ b * Real.exp (-s * u))
    measurableSet_Ioi hψ_deriv hψ_inj
  rw [hψ_img] at hch
  rw [hch, Real.Gamma_eq_integral (by linarith), mul_comm, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => ?_
  dsimp only [ψ]
  rw [smul_eq_mul, abs_of_pos (one_div_pos.mpr hs), Real.div_rpow hv.le hs.le,
    show -s * (v / s) = -v by field_simp [hs.ne'],
    show b + 1 - 1 = b by ring, Real.rpow_neg hs.le, Real.rpow_add hs, Real.rpow_one]
  field_simp [hs.ne', (Real.rpow_pos_of_pos hs b).ne']

/-- Real positive case `z = (t : ℂ)` (`t > 0`) of Part A (`0 < q < 1`, `x ≠ 0`). -/
lemma radialBelow_real (n : ℕ) (hn : 0 < n) {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : 0 < t) {x : Space n} (hx : x ≠ 0) :
    HasSum (fun k : ℕ => radialTermBelow n q (t : ℂ) ‖x‖ (k + 1))
      ((1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q (t : ℂ) ξ) := by
  have : Nontrivial (Space n) := Module.nontrivial_of_finrank_pos
    (by simpa [finrank_euclideanSpace_fin] using hn : 0 < Module.finrank ℝ (Space n))
  let α : ℝ := q / 2
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 / 2 := by dsimp [α]; linarith
  have hcos_pos : 0 < Real.cos (Real.pi * α) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hsin_nn : 0 ≤ Real.sin (Real.pi * α) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsin_le : Real.sin (Real.pi * α) ≤ 1 := Real.sin_le_one _
  let r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let K : ℝ → ℝ := fun u =>
    (1 / Real.pi) * (Complex.exp (-(t : ℂ) * ((u ^ α : ℝ) : ℂ) *
      Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I))).im
  -- Pointwise bound |K u| ≤ (t / π) * u^α * exp(-t * cos(πα) * u^α) for u > 0
  have hK_eq (u : ℝ) (hu : 0 < u) :
      K u = (1 / Real.pi) * (Real.exp (-t * u ^ α * Real.cos (Real.pi * α)) *
        Real.sin (t * u ^ α * Real.sin (Real.pi * α))) := by
    dsimp [K]
    congr 1
    have he : -(t : ℂ) * ((u ^ α : ℝ) : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) =
        ((-t * u ^ α * Real.cos (Real.pi * α) : ℝ) : ℂ) +
        ((t * u ^ α * Real.sin (Real.pi * α) : ℝ) : ℂ) * Complex.I := by
      rw [show -((Real.pi * α : ℝ) : ℂ) * Complex.I = ((-(Real.pi * α) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [he, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add]
  have hK_abs (u : ℝ) (hu : 0 < u) :
      |K u| ≤ (t / Real.pi) * (u ^ α * Real.exp (-(t * Real.cos (Real.pi * α)) * u ^ α)) := by
    rw [hK_eq u hu, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos),
      abs_of_pos (Real.exp_pos _)]
    have hsin_b : |Real.sin (t * u ^ α * Real.sin (Real.pi * α))| ≤ t * u ^ α := by
      calc |Real.sin (t * u ^ α * Real.sin (Real.pi * α))|
          ≤ |t * u ^ α * Real.sin (Real.pi * α)| := Real.abs_sin_le_abs
        _ = t * u ^ α * Real.sin (Real.pi * α) := abs_of_nonneg (by positivity)
        _ ≤ t * u ^ α * 1 := mul_le_mul_of_nonneg_left hsin_le (by positivity)
        _ = t * u ^ α := mul_one _
    have h1 := mul_le_mul_of_nonneg_left hsin_b (Real.exp_pos (-t * u ^ α * Real.cos (Real.pi * α))).le
    have h2 := mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr Real.pi_pos).le
    refine h2.trans_eq ?_
    rw [show -t * u ^ α * Real.cos (Real.pi * α) = -(t * Real.cos (Real.pi * α)) * u ^ α by ring]
    ring
  have hK_cont : ContinuousOn K (Ioi 0) := by
    dsimp [K]
    exact continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
      (Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_id.rpow_const fun _ _ => Or.inr hα0.le))).mul continuousOn_const)))
  -- Integrability of |K u| / u on Ioi 0
  have hK_div_int : IntegrableOn (fun u : ℝ => |K u| / u) (Ioi 0) := by
    have hdom : IntegrableOn (fun u : ℝ => (t / Real.pi) * (u ^ (α - 1) * Real.exp (-(t * Real.cos (Real.pi * α)) * u ^ α)))
        (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := α - 1) (by linarith) hα0 (mul_pos ht hcos_pos)).const_mul (t / Real.pi)
    refine hdom.mono' ((hK_cont.abs.div continuousOn_id fun u hu => ne_of_gt hu).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) hu.le)]
    have h1 := div_le_div_of_nonneg_right (hK_abs u hu) hu.le
    refine h1.trans_eq ?_
    rw [Real.rpow_sub hu, Real.rpow_one]
    ring
  -- Joint integrability of `(u, s) ↦ |K u| * exp(-s * u)` on `Ioi 0 ×ˢ Ioi 0`
  have hKu_int : Integrable (fun p : ℝ × ℝ => |K p.1| * Real.exp (-p.2 * p.1))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hprod_eq : (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) =
        ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
      Measure.prod_restrict _ _
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => |K p.1| * Real.exp (-p.2 * p.1))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rw [hprod_eq]
      exact ((hK_cont.abs.comp continuousOn_fst fun p hp => hp.1).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_snd.neg.mul continuousOn_fst))).aestronglyMeasurable
        (measurableSet_Ioi.prod measurableSet_Ioi)
    rw [integrable_prod_iff hmeas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have he : IntegrableOn (fun s : ℝ => Real.exp (-u * s)) (Ioi 0) :=
        integrableOn_exp_mul_Ioi (by linarith) 0
      exact (he.congr_fun (fun s _ => by congr 1; ring) measurableSet_Ioi).const_mul |K u|
    · refine hK_div_int.congr_fun (fun u (hu : 0 < u) => ?_) measurableSet_Ioi
      have hnn : ∀ s : ℝ, 0 ≤ |K u| * Real.exp (-s * u) := fun s => by positivity
      simp_rw [Real.norm_of_nonneg (hnn _), integral_const_mul]
      have hint_s : ∫ s in Ioi (0 : ℝ), Real.exp (-s * u) = u⁻¹ := by
        have h := integral_rpow_mul_exp_neg_mul (b := 0) le_rfl hu
        simpa [Real.rpow_zero, Real.Gamma_one, Real.rpow_neg_one, mul_comm] using h
      rw [hint_s, div_eq_mul_inv]
  -- Step 1: For every δ > 0, Gaussian-regularized Fubini identity
  have hreg (δ : ℝ) (hδ : 0 < δ) :
      ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
        ∫ ξ : Space n, inversePhase x ξ * ((Real.exp (-δ * ‖ξ‖ ^ 2) : ℝ) : ℂ) * dampedMultiplier q (t : ℂ) ξ =
      ((∫ p : ℝ × ℝ, K p.1 * Real.exp (-p.2 * p.1) *
          ((4 * Real.pi * (p.2 + δ)) ^ (-((n : ℝ) / 2)) * Real.exp (-r ^ 2 / (4 * (p.2 + δ))))
          ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) : ℝ) : ℂ) := by
    let μP := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))
    let F : Space n → (ℝ × ℝ) → ℂ := fun ξ p =>
      inversePhase x ξ * ((K p.1 * Real.exp (-p.2 * p.1) * Real.exp (-(p.2 + δ) * ‖ξ‖ ^ 2) : ℝ) : ℂ)
    -- Express integrand for ξ ≠ 0 via slit_cauchy_formula + 1/(u + ‖ξ‖²) = ∫_s exp(-s(u + ‖ξ‖²))
    have hpt (ξ : Space n) (hξ : ξ ≠ 0) :
        inversePhase x ξ * ((Real.exp (-δ * ‖ξ‖ ^ 2) : ℝ) : ℂ) * dampedMultiplier q (t : ℂ) ξ =
        ∫ p : ℝ × ℝ, F ξ p ∂μP := by
      have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hsq_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos hnorm_pos
      have hdamp : dampedMultiplier q (t : ℂ) ξ = ((Real.exp (-t * (‖ξ‖ ^ 2) ^ α) : ℝ) : ℂ) := by
        unfold dampedMultiplier
        have hpow_q : (‖ξ‖ ^ 2) ^ α = ‖ξ‖ ^ q := by
          rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ)]
          congr 1; dsimp [α]; push_cast; ring
        rw [hpow_q, show -(t : ℂ) * ((‖ξ‖ ^ q : ℝ) : ℂ) = ((-t * ‖ξ‖ ^ q : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp]
      rw [hdamp, slit_cauchy_formula hα0 hα1 ht hsq_pos]
      have hreal_int : Real.exp (-δ * ‖ξ‖ ^ 2) *
          ((1 / Real.pi) * ∫ u in Ioi (0 : ℝ),
            (Complex.exp (-(t : ℂ) * ((u ^ α : ℝ) : ℂ) *
              Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I))).im / (u + ‖ξ‖ ^ 2)) =
          ∫ p : ℝ × ℝ, K p.1 * Real.exp (-p.2 * p.1) * Real.exp (-(p.2 + δ) * ‖ξ‖ ^ 2) ∂μP := by
        have h1 : ∀ u ∈ Ioi (0 : ℝ),
            K u / (u + ‖ξ‖ ^ 2) * Real.exp (-δ * ‖ξ‖ ^ 2) =
            ∫ s in Ioi (0 : ℝ), K u * Real.exp (-s * u) * Real.exp (-(s + δ) * ‖ξ‖ ^ 2) := by
          intro u (hu : 0 < u)
          have hint_s : ∫ s in Ioi (0 : ℝ), Real.exp (-s * (u + ‖ξ‖ ^ 2)) = (u + ‖ξ‖ ^ 2)⁻¹ := by
            have h := integral_rpow_mul_exp_neg_mul (b := 0) le_rfl (add_pos hu hsq_pos)
            simp only [Real.rpow_zero, zero_add, Real.Gamma_one, one_mul, Real.rpow_neg_one] at h
            refine (setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_).trans h
            congr 1; ring
          have hrew : ∀ s : ℝ, K u * Real.exp (-s * u) * Real.exp (-(s + δ) * ‖ξ‖ ^ 2) =
              (K u * Real.exp (-δ * ‖ξ‖ ^ 2)) * Real.exp (-s * (u + ‖ξ‖ ^ 2)) := by
            intro s
            rw [mul_assoc (K u), ← Real.exp_add, mul_assoc (K u), ← Real.exp_add]
            congr 2; ring
          simp_rw [hrew, integral_const_mul, hint_s]
          ring
        have hint_p : Integrable (fun p : ℝ × ℝ => K p.1 * Real.exp (-p.2 * p.1) * Real.exp (-(p.2 + δ) * ‖ξ‖ ^ 2)) μP := by
          refine hKu_int.mono' ?_ ?_
          · change AEStronglyMeasurable _ μP
            have hprod_eq : μP = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
              Measure.prod_restrict _ _
            rw [hprod_eq]
            exact (((hK_cont.comp continuousOn_fst fun p hp => hp.1).mul
              (Real.continuous_exp.comp_continuousOn (continuousOn_snd.neg.mul continuousOn_fst))).mul
              (Real.continuous_exp.comp_continuousOn ((continuousOn_snd.add continuousOn_const).neg.mul continuousOn_const))).aestronglyMeasurable
              (measurableSet_Ioi.prod measurableSet_Ioi)
          · have hae : ∀ᵐ p : ℝ × ℝ ∂μP, p.1 ∈ Ioi (0 : ℝ) ∧ p.2 ∈ Ioi (0 : ℝ) :=
              (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
                (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
            filter_upwards [hae] with p hp
            have hp2 : 0 < p.2 := hp.2
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
            have he1 : Real.exp (-(p.2 + δ) * ‖ξ‖ ^ 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [hp2, hδ, sq_nonneg ‖ξ‖])
            simpa using mul_le_mul_of_nonneg_left he1 (mul_nonneg (abs_nonneg (K p.1)) (Real.exp_pos (-p.2 * p.1)).le)
        rw [MeasureTheory.integral_prod _ hint_p]
        have hcongr : ∫ u in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
            K u * Real.exp (-s * u) * Real.exp (-(s + δ) * ‖ξ‖ ^ 2) =
            ∫ u in Ioi (0 : ℝ), K u / (u + ‖ξ‖ ^ 2) * Real.exp (-δ * ‖ξ‖ ^ 2) :=
          setIntegral_congr_fun measurableSet_Ioi fun u hu => (h1 u hu).symm
        rw [hcongr, integral_mul_const, mul_comm, ← integral_const_mul]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        dsimp [K]; ring
      rw [mul_assoc, ← Complex.ofReal_mul, hreal_int]
      have hofR : ((∫ p : ℝ × ℝ, K p.1 * Real.exp (-p.2 * p.1) * Real.exp (-(p.2 + δ) * ‖ξ‖ ^ 2) ∂μP : ℝ) : ℂ) =
          ∫ p : ℝ × ℝ, ((K p.1 * Real.exp (-p.2 * p.1) * Real.exp (-(p.2 + δ) * ‖ξ‖ ^ 2) : ℝ) : ℂ) ∂μP := by
        change Complex.ofRealLI _ = _; rw [← Complex.ofRealLI.integral_comp_comm]; rfl
      rw [hofR, ← integral_const_mul]
    -- Joint integrability of F on volume × μP
    have hF_int : Integrable (Function.uncurry F) ((volume : Measure (Space n)).prod μP) := by
      let G : (ℝ × ℝ) → Space n → ℝ := fun p ξ =>
        |K p.1| * Real.exp (-p.2 * p.1) * Real.exp (-(p.2 + δ) * ‖ξ‖ ^ 2)
      have hG_meas : AEStronglyMeasurable (Function.uncurry G) (μP.prod (volume : Measure (Space n))) := by
        have hprod_eq : μP.prod (volume : Measure (Space n)) =
            (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod (volume : Measure (Space n))).restrict
              ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ univ) := by
          dsimp only [μP]
          calc ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))).prod (volume : Measure (Space n))
              = (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))).prod
                  ((volume : Measure (Space n)).restrict univ) := by
                  rw [Measure.prod_restrict, Measure.restrict_univ]
            _ = _ := Measure.prod_restrict _ _
        rw [hprod_eq]
        refine (((hK_cont.abs.comp (continuous_fst.comp continuous_fst).continuousOn fun q hq => hq.1.1).mul
          (Real.continuous_exp.comp_continuousOn
            ((continuous_snd.comp continuous_fst).continuousOn.neg.mul (continuous_fst.comp continuous_fst).continuousOn))).mul
          (Real.continuous_exp.comp_continuousOn
            (((continuous_snd.comp continuous_fst).continuousOn.add continuousOn_const).neg.mul
              (continuous_norm.pow 2 |>.comp continuous_snd).continuousOn))).aestronglyMeasurable
          ((measurableSet_Ioi.prod measurableSet_Ioi).prod MeasurableSet.univ)
      have hG_int : Integrable (Function.uncurry G) (μP.prod (volume : Measure (Space n))) := by
        rw [integrable_prod_iff hG_meas]
        constructor
        · have hae : ∀ᵐ p : ℝ × ℝ ∂μP, 0 < p.2 :=
            Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
          filter_upwards [hae] with p hp
          have hgauss : Integrable (fun ξ : Space n => Real.exp (-(p.2 + δ) * ‖ξ‖ ^ 2)) volume := by
            refine (integrable_fun_norm_addHaar (volume : Measure (Space n))
              (f := fun y : ℝ => Real.exp (-(p.2 + δ) * y ^ 2))).mpr ?_
            have h2 := integrableOn_rpow_mul_exp_neg_mul_sq (add_pos hp hδ)
              (s := ((Module.finrank ℝ (Space n) - 1 : ℕ) : ℝ))
              (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _))
            simpa only [Real.rpow_natCast, smul_eq_mul] using h2
          exact hgauss.const_mul (|K p.1| * Real.exp (-p.2 * p.1))
        · refine (hKu_int.const_mul ((Real.pi / δ) ^ ((n : ℝ) / 2))).mono' ?_ ?_
          · exact hG_meas.norm.integral_prod_right'
          · have hae : ∀ᵐ p : ℝ × ℝ ∂μP, 0 < p.2 :=
              Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
            filter_upwards [hae] with p hp
            have hnn : ∀ ξ : Space n, 0 ≤ G p ξ := fun ξ => by dsimp [G]; positivity
            simp_rw [Function.uncurry, Real.norm_of_nonneg (hnn _), G, integral_const_mul,
              GaussianFourier.integral_rexp_neg_mul_sq_norm (add_pos hp hδ), finrank_euclideanSpace_fin]
            rw [Real.norm_of_nonneg (by positivity)]
            have hdiv_le : (Real.pi / (p.2 + δ)) ^ ((n : ℝ) / 2) ≤ (Real.pi / δ) ^ ((n : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left Real.pi_pos.le hδ (by linarith [hp])) (by positivity)
            calc |K p.1| * Real.exp (-p.2 * p.1) * (Real.pi / (p.2 + δ)) ^ ((n : ℝ) / 2)
                ≤ |K p.1| * Real.exp (-p.2 * p.1) * (Real.pi / δ) ^ ((n : ℝ) / 2) :=
                  mul_le_mul_of_nonneg_left hdiv_le (by positivity)
              _ = (Real.pi / δ) ^ ((n : ℝ) / 2) * (|K p.1| * Real.exp (-p.2 * p.1)) := mul_comm _ _
      have hG_swap : Integrable (fun q : Space n × (ℝ × ℝ) => G q.2 q.1) ((volume : Measure (Space n)).prod μP) :=
        hG_int.swap
      refine hG_swap.mono' ?_ ?_
      · have hphase : Continuous (fun q : Space n × (ℝ × ℝ) => inversePhase x q.1) := by
          unfold inversePhase
          exact Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.inner continuous_fst)))
        have hreal_meas : AEStronglyMeasurable
            (fun q : Space n × (ℝ × ℝ) => K q.2.1 * Real.exp (-q.2.2 * q.2.1) * Real.exp (-(q.2.2 + δ) * ‖q.1‖ ^ 2))
            ((volume : Measure (Space n)).prod μP) := by
          have hprod_eq : (volume : Measure (Space n)).prod μP =
              ((volume : Measure (Space n)).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))).restrict
                (univ ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := by
            dsimp only [μP]
            calc (volume : Measure (Space n)).prod ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))
                = ((volume : Measure (Space n)).restrict univ).prod
                    (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := by
                    rw [Measure.prod_restrict, Measure.restrict_univ]
              _ = _ := Measure.prod_restrict _ _
          rw [hprod_eq]
          exact (((hK_cont.comp (continuous_fst.comp continuous_snd).continuousOn fun q hq => hq.2.1).mul
            (Real.continuous_exp.comp_continuousOn
              ((continuous_snd.comp continuous_snd).continuousOn.neg.mul (continuous_fst.comp continuous_snd).continuousOn))).mul
            (Real.continuous_exp.comp_continuousOn
              (((continuous_snd.comp continuous_snd).continuousOn.add continuousOn_const).neg.mul
                (continuous_norm.pow 2 |>.comp continuous_fst).continuousOn))).aestronglyMeasurable
            (MeasurableSet.univ.prod (measurableSet_Ioi.prod measurableSet_Ioi))
        exact hphase.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hreal_meas)
      · refine Eventually.of_forall fun q => ?_
        dsimp [Function.uncurry, F, G]
        rw [norm_mul, inversePhase, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    -- Apply Fubini and Gaussian Fourier transform
    have hcongr_ae : ∫ ξ : Space n, inversePhase x ξ * ((Real.exp (-δ * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
        dampedMultiplier q (t : ℂ) ξ = ∫ ξ : Space n, ∫ p : ℝ × ℝ, F ξ p ∂μP := by
      refine integral_congr_ae ?_
      filter_upwards [(volume : Measure (Space n)).ae_ne 0] with ξ hξ
      exact hpt ξ hξ
    rw [hcongr_ae, integral_integral_swap hF_int]
    have hinner : ∀ᵐ p : ℝ × ℝ ∂μP,
        ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) * (∫ ξ : Space n, F ξ p) =
        ((K p.1 * Real.exp (-p.2 * p.1) *
          ((4 * Real.pi * (p.2 + δ)) ^ (-((n : ℝ) / 2)) * Real.exp (-r ^ 2 / (4 * (p.2 + δ)))) : ℝ) : ℂ) := by
      have hae : ∀ᵐ p : ℝ × ℝ ∂μP, 0 < p.2 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hae] with p hp
      have hsδ : 0 < p.2 + δ := add_pos hp hδ
      have hrew : ∀ ξ : Space n, F ξ p =
          ((K p.1 * Real.exp (-p.2 * p.1) : ℝ) : ℂ) *
            (inversePhase x ξ * Complex.exp (-((p.2 + δ : ℝ) : ℂ) * (‖ξ‖ ^ 2 : ℝ))) := by
        intro ξ; dsimp [F]
        rw [Complex.ofReal_mul, Complex.ofReal_exp]
        have : -((p.2 + δ : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) = ((-(p.2 + δ) * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [this]; ring
      simp_rw [hrew, integral_const_mul, gaussian_fourier_space n hsδ x]
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      have hfac : (1 / (2 * Real.pi) ^ n) * (Real.pi / (p.2 + δ)) ^ ((n : ℝ) / 2) =
          (4 * Real.pi * (p.2 + δ)) ^ (-((n : ℝ) / 2)) := by
        rw [Real.div_rpow Real.pi_pos.le hsδ.le, Real.rpow_neg (by positivity),
          Real.mul_rpow (by positivity) hsδ.le, Real.mul_rpow (by norm_num) Real.pi_pos.le,
          show (4 : ℝ) ^ ((n : ℝ) / 2) = (2 : ℝ) ^ n by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
              show (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by ring, Real.rpow_natCast],
          mul_pow, ← Real.rpow_natCast Real.pi n,
          show (Real.pi ^ (n : ℝ)) = Real.pi ^ ((n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2) by
            rw [← Real.rpow_add Real.pi_pos]; congr 1; ring]
        have h1 : (2 : ℝ) ^ n ≠ 0 := by positivity
        have h2 : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
        have h3 : (p.2 + δ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hsδ _).ne'
        field_simp [h1, h2, h3]
      calc (1 / (2 * Real.pi) ^ n) * (K p.1 * Real.exp (-p.2 * p.1) *
            ((Real.pi / (p.2 + δ)) ^ ((n : ℝ) / 2) * Real.exp (-(r ^ 2 / (4 * (p.2 + δ))))))
          = K p.1 * Real.exp (-p.2 * p.1) *
            (((1 / (2 * Real.pi) ^ n) * (Real.pi / (p.2 + δ)) ^ ((n : ℝ) / 2)) *
              Real.exp (-r ^ 2 / (4 * (p.2 + δ)))) := by rw [neg_div]; ring
        _ = _ := by rw [hfac]
    rw [← integral_const_mul, integral_congr_ae hinner]
    change ∫ p : ℝ × ℝ, Complex.ofRealLI _ ∂μP = Complex.ofRealLI _
    exact Complex.ofRealLI.integral_comp_comm _
  -- Step 2: Take δ → 0+ via DCT on both sides
  let μP := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))
  have hC : ∀ w > 0, (4 * Real.pi * w) ^ (-((n : ℝ) / 2)) * Real.exp (-r ^ 2 / (4 * w)) ≤
      (4 * Real.pi) ^ (-((n : ℝ) / 2)) * ((4 / r ^ 2) ^ ((n : ℝ) / 2) * ((n.factorial : ℝ) + 1)) := by
    intro w hw
    rw [Real.mul_rpow (by positivity) hw.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos (by positivity) _).le
    have h := rpow_neg_half_mul_exp_neg_div_le n (A := r ^ 2 / 4) (by positivity) hw
    rw [show -(r ^ 2 / 4) / w = -r ^ 2 / (4 * w) by ring,
      show 1 / (r ^ 2 / 4) = 4 / r ^ 2 by ring] at h
    exact h
  let C₀ : ℝ := (4 * Real.pi) ^ (-((n : ℝ) / 2)) * ((4 / r ^ 2) ^ ((n : ℝ) / 2) * ((n.factorial : ℝ) + 1))
  have hlim_eq :
      ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
        ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q (t : ℂ) ξ =
      ((∫ p : ℝ × ℝ, K p.1 * Real.exp (-p.2 * p.1) *
          ((4 * Real.pi * p.2) ^ (-((n : ℝ) / 2)) * Real.exp (-r ^ 2 / (4 * p.2))) ∂μP : ℝ) : ℂ) := by
    have hnb : (𝓝[Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hlhs_tend : Tendsto (fun δ : ℝ =>
        ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
          ∫ ξ : Space n, inversePhase x ξ * ((Real.exp (-δ * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
            dampedMultiplier q (t : ℂ) ξ)
        (𝓝[Ioi 0] 0) (𝓝 (((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
          ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q (t : ℂ) ξ)) := by
      refine tendsto_const_nhds.mul ?_
      have hdom : Integrable (fun ξ : Space n => Real.exp (-t * ‖ξ‖ ^ q)) volume := by
        refine (integrable_fun_norm_addHaar (volume : Measure (Space n))
          (f := fun y : ℝ => Real.exp (-t * y ^ q))).mpr ?_
        have h := integrableOn_rpow_mul_exp_neg_mul_rpow
          (s := ((Module.finrank ℝ (Space n) - 1 : ℕ) : ℝ)) (p := q)
          (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)) hq0 ht
        simpa only [Real.rpow_natCast, smul_eq_mul] using h
      refine tendsto_integral_filter_of_dominated_convergence (fun ξ => Real.exp (-t * ‖ξ‖ ^ q)) ?_ ?_ hdom ?_
      · refine Eventually.of_forall fun δ => ?_
        have h1 : Continuous (fun ξ : Space n => inversePhase x ξ) := by
          unfold inversePhase
          exact Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
        have h2 : Continuous (fun ξ : Space n => ((Real.exp (-δ * ‖ξ‖ ^ 2) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
        have h3 : Continuous (dampedMultiplier (n := n) q (t : ℂ)) := by
          unfold dampedMultiplier
          exact Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_norm.rpow_const fun _ => Or.inr hq0.le)))
        exact ((h1.mul h2).mul h3).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        refine Eventually.of_forall fun ξ => ?_
        rw [norm_mul, norm_mul, inversePhase, Complex.norm_exp_I_mul_ofReal, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, dampedMultiplier, Complex.norm_exp]
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        have he1 : Real.exp (-δ * ‖ξ‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hδ, sq_nonneg ‖ξ‖])
        simpa using mul_le_mul_of_nonneg_right he1 (Real.exp_pos (-t * ‖ξ‖ ^ q)).le
      · refine Eventually.of_forall fun ξ => ?_
        have hc : Continuous (fun δ : ℝ => inversePhase x ξ *
            ((Real.exp (-δ * ‖ξ‖ ^ 2) : ℝ) : ℂ) * dampedMultiplier q (t : ℂ) ξ) :=
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)))).mul continuous_const
        have hc0 := hc.continuousAt.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
        unfold ContinuousWithinAt at hc0
        simpa using hc0
    have hrhs_tend : Tendsto (fun δ : ℝ =>
        ((∫ p : ℝ × ℝ, K p.1 * Real.exp (-p.2 * p.1) *
          ((4 * Real.pi * (p.2 + δ)) ^ (-((n : ℝ) / 2)) * Real.exp (-r ^ 2 / (4 * (p.2 + δ)))) ∂μP : ℝ) : ℂ))
        (𝓝[Ioi 0] 0) (𝓝 ((∫ p : ℝ × ℝ, K p.1 * Real.exp (-p.2 * p.1) *
          ((4 * Real.pi * p.2) ^ (-((n : ℝ) / 2)) * Real.exp (-r ^ 2 / (4 * p.2))) ∂μP : ℝ) : ℂ)) := by
      refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
      refine tendsto_integral_filter_of_dominated_convergence (fun p : ℝ × ℝ => C₀ * (|K p.1| * Real.exp (-p.2 * p.1)))
        ?_ ?_ (hKu_int.const_mul C₀) ?_
      · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        have hprod_eq : μP = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
          Measure.prod_restrict _ _
        rw [hprod_eq]
        exact (((hK_cont.comp continuousOn_fst fun p hp => hp.1).mul
          (Real.continuous_exp.comp_continuousOn (continuousOn_snd.neg.mul continuousOn_fst))).mul
          (((continuousOn_const.mul (continuousOn_snd.add continuousOn_const)).rpow_const
            fun p hp => Or.inl (by have hp2 : 0 < p.2 := hp.2; exact (by positivity : (0 : ℝ) < 4 * Real.pi * (p.2 + δ)).ne')).mul
            (Real.continuous_exp.comp_continuousOn
              (continuousOn_const.div (continuousOn_const.mul (continuousOn_snd.add continuousOn_const))
                fun p hp => (by have hp2 : 0 < p.2 := hp.2; exact (by positivity : (0 : ℝ) < 4 * (p.2 + δ)).ne'))))).aestronglyMeasurable
          (measurableSet_Ioi.prod measurableSet_Ioi)
      · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        have hae : ∀ᵐ p : ℝ × ℝ ∂μP, 0 < p.2 :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
        filter_upwards [hae] with p hp
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _))]
        have hb := hC (p.2 + δ) (add_pos hp hδ)
        calc |K p.1| * Real.exp (-p.2 * p.1) *
              ((4 * Real.pi * (p.2 + δ)) ^ (-((n : ℝ) / 2)) * Real.exp (-r ^ 2 / (4 * (p.2 + δ))))
            ≤ |K p.1| * Real.exp (-p.2 * p.1) * C₀ :=
              mul_le_mul_of_nonneg_left hb (by positivity)
          _ = C₀ * (|K p.1| * Real.exp (-p.2 * p.1)) := mul_comm _ _
      · have hae : ∀ᵐ p : ℝ × ℝ ∂μP, 0 < p.2 :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
        filter_upwards [hae] with p hp
        have hc1 : ContinuousAt (fun δ : ℝ => (4 * Real.pi * (p.2 + δ)) ^ (-((n : ℝ) / 2))) 0 :=
          ((continuous_const.mul (continuous_const.add continuous_id)).continuousAt.rpow_const
            (Or.inl (by change 4 * Real.pi * (p.2 + 0) ≠ 0; rw [add_zero]; exact (by positivity : (0 : ℝ) < 4 * Real.pi * p.2).ne')))
        have hc2 : ContinuousAt (fun δ : ℝ => Real.exp (-r ^ 2 / (4 * (p.2 + δ)))) 0 :=
          Real.continuous_exp.continuousAt.comp
            (continuousAt_const.div (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
              (by change 4 * (p.2 + 0) ≠ 0; rw [add_zero]; exact (by positivity : (0 : ℝ) < 4 * p.2).ne'))
        have hc1' : Tendsto (fun δ : ℝ => (4 * Real.pi * (p.2 + δ)) ^ (-((n : ℝ) / 2)))
            (𝓝[Ioi 0] 0) (𝓝 ((4 * Real.pi * p.2) ^ (-((n : ℝ) / 2)))) := by
          simpa [ContinuousWithinAt] using hc1.continuousWithinAt (s := Ioi (0 : ℝ))
        have hc2' : Tendsto (fun δ : ℝ => Real.exp (-r ^ 2 / (4 * (p.2 + δ))))
            (𝓝[Ioi 0] 0) (𝓝 (Real.exp (-r ^ 2 / (4 * p.2)))) := by
          simpa [ContinuousWithinAt] using hc2.continuousWithinAt (s := Ioi (0 : ℝ))
        exact tendsto_const_nhds.mul (hc1'.mul hc2')
    have hcongr : (fun δ : ℝ =>
        ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
          ∫ ξ : Space n, inversePhase x ξ * ((Real.exp (-δ * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
            dampedMultiplier q (t : ℂ) ξ) =ᶠ[𝓝[Ioi 0] 0]
        (fun δ : ℝ =>
        ((∫ p : ℝ × ℝ, K p.1 * Real.exp (-p.2 * p.1) *
          ((4 * Real.pi * (p.2 + δ)) ^ (-((n : ℝ) / 2)) * Real.exp (-r ^ 2 / (4 * (p.2 + δ)))) ∂μP : ℝ) : ℂ)) := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact hreg δ hδ
    exact tendsto_nhds_unique hlhs_tend (hrhs_tend.congr' hcongr.symm)
  -- Step 3: Expand K u in power series and swap ∑_k with ∫_p via MeasureTheory.integral_tsum
  rw [hlim_eq]
  -- Define term_k(u, s) for k : ℕ (real-valued)
  let termR : ℕ → (ℝ × ℝ) → ℝ := fun k p =>
    ((-Real.sin (Real.pi * (α * (k : ℝ))) * (-t) ^ k / (Real.pi * (k.factorial : ℝ))) *
      p.1 ^ (α * (k : ℝ))) * Real.exp (-p.2 * p.1) *
      ((4 * Real.pi * p.2) ^ (-((n : ℝ) / 2)) * Real.exp (-r ^ 2 / (4 * p.2)))
  have hK_sum (u : ℝ) (hu : 0 < u) :
      HasSum (fun k : ℕ => (-Real.sin (Real.pi * (α * (k : ℝ))) * (-t) ^ k /
        (Real.pi * (k.factorial : ℝ))) * u ^ (α * (k : ℝ))) (K u) := by
    let w : ℂ := -(t : ℂ) * ((u ^ α : ℝ) : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)
    have hexp := NormedSpace.expSeries_div_hasSum_exp w
    rw [← Complex.exp_eq_exp_ℂ] at hexp
    have him := (Complex.imCLM.hasSum hexp).mul_left (1 / Real.pi)
    refine him.congr_fun fun k => ?_
    change _ = (1 / Real.pi) * (w ^ k / (k.factorial : ℂ)).im
    have hw_pow : w ^ k = (((-t) ^ k * u ^ (α * (k : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-((Real.pi * (α * (k : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      dsimp [w]
      rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
        ← Complex.ofReal_pow, ← Real.rpow_natCast (u ^ α) k, ← Real.rpow_mul hu.le, ← Complex.ofReal_mul]
      congr 2; push_cast; ring
    rw [hw_pow, show -((Real.pi * (α * (k : ℝ)) : ℝ) : ℂ) * Complex.I =
      ((-(Real.pi * (α * (k : ℝ))) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      ← Complex.ofReal_natCast]
    simp only [Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.add_re, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, zero_add, add_zero]
    ring
  -- Evaluate the integral of each term k and its absolute value bound
  have hterm_int_abs (k : ℕ) :
      Integrable (fun p : ℝ × ℝ => p.1 ^ (α * (k : ℝ)) * Real.exp (-p.2 * p.1) *
        ((4 * Real.pi * p.2) ^ (-((n : ℝ) / 2)) * Real.exp (-r ^ 2 / (4 * p.2)))) μP ∧
      ∫ p : ℝ × ℝ, p.1 ^ (α * (k : ℝ)) * Real.exp (-p.2 * p.1) *
        ((4 * Real.pi * p.2) ^ (-((n : ℝ) / 2)) * Real.exp (-r ^ 2 / (4 * p.2))) ∂μP =
        Real.Gamma (1 + α * (k : ℝ)) * Real.Gamma ((n : ℝ) / 2 + α * (k : ℝ)) *
          (4 : ℝ) ^ (α * (k : ℝ)) / (Real.pi ^ ((n : ℝ) / 2) * r ^ ((n : ℝ) + 2 * (α * (k : ℝ)))) := by
    let g : ℝ × ℝ → ℝ := fun p => p.1 ^ (α * (k : ℝ)) * Real.exp (-p.2 * p.1) *
      ((4 * Real.pi * p.2) ^ (-((n : ℝ) / 2)) * Real.exp (-r ^ 2 / (4 * p.2)))
    have hg_meas : AEStronglyMeasurable g μP := by
      have hprod_eq : μP = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
        Measure.prod_restrict _ _
      rw [hprod_eq]
      exact (((continuousOn_fst.rpow_const fun p hp => Or.inl (ne_of_gt hp.1)).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_snd.neg.mul continuousOn_fst))).mul
        (((continuousOn_const.mul continuousOn_snd).rpow_const fun p hp =>
          Or.inl (by have hp2 : 0 < p.2 := hp.2; exact (by positivity : (0 : ℝ) < 4 * Real.pi * p.2).ne')).mul
          (Real.continuous_exp.comp_continuousOn
            (continuousOn_const.div (continuousOn_const.mul continuousOn_snd)
              fun p hp => (by have hp2 : 0 < p.2 := hp.2; exact (by positivity : (0 : ℝ) < 4 * p.2).ne'))))).aestronglyMeasurable
        (measurableSet_Ioi.prod measurableSet_Ioi)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ha_pos : 0 < (n : ℝ) / 2 + α * (k : ℝ) := by positivity
    have hgam := gamma_sub_gen ha_pos (A := r ^ 2 / 4) (by positivity)
    have hinner_s : ∀ s ∈ Ioi (0 : ℝ),
        IntegrableOn (fun u : ℝ => g (u, s)) (Ioi 0) ∧
        ∫ u in Ioi (0 : ℝ), g (u, s) =
          ((4 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.Gamma (1 + α * (k : ℝ))) *
            (s ^ (-((n : ℝ) / 2 + α * (k : ℝ)) - 1) * Real.exp (-(r ^ 2 / 4) / s)) := by
      intro s (hs : 0 < s)
      have hu_int : IntegrableOn (fun u : ℝ => u ^ (α * (k : ℝ)) * Real.exp (-s * u)) (Ioi 0) := by
        have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := α * (k : ℝ)) (p := 1)
          (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (by positivity)) one_pos hs
        refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
        dsimp only; rw [Real.rpow_one]
      constructor
      · dsimp only [g]; exact hu_int.mul_const _
      · dsimp only [g]
        rw [integral_mul_const, integral_rpow_mul_exp_neg_mul (by positivity) hs,
          Real.mul_rpow (by positivity) hs.le]
        have hs_pow : s ^ (-(α * (k : ℝ) + 1)) * s ^ (-((n : ℝ) / 2)) =
            s ^ (-((n : ℝ) / 2 + α * (k : ℝ)) - 1) := by
          rw [← Real.rpow_add hs]; congr 1; ring
        have hexp : -r ^ 2 / (4 * s) = -(r ^ 2 / 4) / s := by ring
        rw [add_comm (α * (k : ℝ)) 1, hexp]
        calc Real.Gamma (1 + α * (k : ℝ)) * s ^ (-(1 + α * (k : ℝ))) *
              ((4 * Real.pi) ^ (-((n : ℝ) / 2)) * s ^ (-((n : ℝ) / 2)) * Real.exp (-(r ^ 2 / 4) / s))
            = (4 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.Gamma (1 + α * (k : ℝ)) *
              ((s ^ (-(α * (k : ℝ) + 1)) * s ^ (-((n : ℝ) / 2))) * Real.exp (-(r ^ 2 / 4) / s)) := by
                rw [add_comm (1 : ℝ) (α * (k : ℝ))]; ring
          _ = _ := by rw [hs_pow]
    have hg_swap_int : Integrable (fun p : ℝ × ℝ => g (p.2, p.1)) μP := by
      have hg_swap_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => g (p.2, p.1)) μP :=
        hg_meas.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
      rw [integrable_prod_iff hg_swap_meas]
      constructor
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact (hinner_s s hs).1
      · refine IntegrableOn.congr_fun
          (hgam.1.const_mul ((4 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.Gamma (1 + α * (k : ℝ))))
          (fun s hs => ?_) measurableSet_Ioi
        have hnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g (u, s) := fun u hu => by
          dsimp [g]; have : 0 < s := hs; have : 0 < u := hu; positivity
        have hcongr : ∫ u in Ioi (0 : ℝ), ‖g (u, s)‖ = ∫ u in Ioi (0 : ℝ), g (u, s) :=
          setIntegral_congr_fun measurableSet_Ioi fun u hu => Real.norm_of_nonneg (hnn u hu)
        rw [hcongr, (hinner_s s hs).2]
    have hg_int : Integrable g μP := hg_swap_int.swap
    refine ⟨hg_int, ?_⟩
    rw [MeasureTheory.integral_prod_symm _ hg_int]
    have hcongr_s := setIntegral_congr_fun (μ := volume) measurableSet_Ioi fun s hs => (hinner_s s hs).2
    rw [hcongr_s, integral_const_mul, hgam.2]
    -- Simplify algebra to exact target
    have h4pi : (4 * Real.pi) ^ (-((n : ℝ) / 2)) * (r ^ 2 / 4) ^ (-((n : ℝ) / 2 + α * (k : ℝ))) =
        (4 : ℝ) ^ (α * (k : ℝ)) / (Real.pi ^ ((n : ℝ) / 2) * r ^ ((n : ℝ) + 2 * (α * (k : ℝ)))) := by
      rw [Real.mul_rpow (by norm_num) Real.pi_pos.le, Real.div_rpow (by positivity) (by norm_num),
        Real.rpow_neg (by norm_num), Real.rpow_neg Real.pi_pos.le,
        Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num),
        ← Real.rpow_two r, ← Real.rpow_mul hr.le,
        show (2 : ℝ) * ((n : ℝ) / 2 + α * (k : ℝ)) = (n : ℝ) + 2 * (α * (k : ℝ)) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
      have h1 : (4 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have h2 : (4 : ℝ) ^ (α * (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have h3 : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      have h4 : r ^ ((n : ℝ) + 2 * (α * (k : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      field_simp [h1, h2, h3, h4]
    calc (4 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.Gamma (1 + α * (k : ℝ)) *
          ((r ^ 2 / 4) ^ (-((n : ℝ) / 2 + α * (k : ℝ))) * Real.Gamma ((n : ℝ) / 2 + α * (k : ℝ)))
        = Real.Gamma (1 + α * (k : ℝ)) * Real.Gamma ((n : ℝ) / 2 + α * (k : ℝ)) *
          ((4 * Real.pi) ^ (-((n : ℝ) / 2)) * (r ^ 2 / 4) ^ (-((n : ℝ) / 2 + α * (k : ℝ)))) := by ring
      _ = _ := by rw [h4pi]; ring
  -- Apply MeasureTheory.integral_tsum for termR
  have hsum_int : HasSum (fun k : ℕ => ∫ p : ℝ × ℝ, termR k p ∂μP)
      (∫ p : ℝ × ℝ, K p.1 * Real.exp (-p.2 * p.1) *
        ((4 * Real.pi * p.2) ^ (-((n : ℝ) / 2)) * Real.exp (-r ^ 2 / (4 * p.2))) ∂μP) := by
    have htsum_eq : ∫ p : ℝ × ℝ, K p.1 * Real.exp (-p.2 * p.1) *
        ((4 * Real.pi * p.2) ^ (-((n : ℝ) / 2)) * Real.exp (-r ^ 2 / (4 * p.2))) ∂μP =
        ∫ p : ℝ × ℝ, (∑' k : ℕ, termR k p) ∂μP := by
      refine integral_congr_ae ?_
      have hae : ∀ᵐ p : ℝ × ℝ ∂μP, 0 < p.1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hae] with p hp
      have h1 := ((hK_sum p.1 hp).mul_right (Real.exp (-p.2 * p.1))).mul_right
        ((4 * Real.pi * p.2) ^ (-((n : ℝ) / 2)) * Real.exp (-r ^ 2 / (4 * p.2)))
      exact h1.tsum_eq.symm
    rw [htsum_eq]
    have hmeas_k (k : ℕ) : AEStronglyMeasurable (termR k) μP := by
      have h1 := ((hterm_int_abs k).1.const_mul
        (-Real.sin (Real.pi * (α * (k : ℝ))) * (-t) ^ k / (Real.pi * (k.factorial : ℝ)))).aestronglyMeasurable
      refine h1.congr (Eventually.of_forall fun p => ?_)
      dsimp [termR]; ring
    have hlint : (∑' k : ℕ, ∫⁻ p : ℝ × ℝ, ‖termR k p‖ₑ ∂μP) ≠ ⊤ := by
      have hle (k : ℕ) : ∫⁻ p : ℝ × ℝ, ‖termR k p‖ₑ ∂μP ≤ ENNReal.ofReal (belowBound n q r t k) := by
        have hint_k : Integrable (fun p : ℝ × ℝ => ‖termR k p‖) μP := by
          have h1 := (hterm_int_abs k).1.const_mul
            (-Real.sin (Real.pi * (α * (k : ℝ))) * (-t) ^ k / (Real.pi * (k.factorial : ℝ)))
          exact (h1.congr (Eventually.of_forall fun p => by dsimp [termR]; ring)).norm
        rw [← ofReal_integral_norm_eq_lintegral_enorm (by
          have h1 := (hterm_int_abs k).1.const_mul
            (-Real.sin (Real.pi * (α * (k : ℝ))) * (-t) ^ k / (Real.pi * (k.factorial : ℝ)))
          exact h1.congr (Eventually.of_forall fun p => by dsimp [termR]; ring))]
        apply ENNReal.ofReal_le_ofReal
        have hbound_k : ∫ p : ℝ × ℝ, ‖termR k p‖ ∂μP ≤
            (t ^ k / (Real.pi * (k.factorial : ℝ))) *
              ∫ p : ℝ × ℝ, p.1 ^ (α * (k : ℝ)) * Real.exp (-p.2 * p.1) *
                ((4 * Real.pi * p.2) ^ (-((n : ℝ) / 2)) * Real.exp (-r ^ 2 / (4 * p.2))) ∂μP := by
          rw [← integral_const_mul]
          refine integral_mono_ae hint_k ((hterm_int_abs k).1.const_mul _) ?_
          have hae : ∀ᵐ p : ℝ × ℝ ∂μP, 0 < p.1 ∧ 0 < p.2 :=
            (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
              (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
          filter_upwards [hae] with p hp
          dsimp [termR]
          have hpos : 0 ≤ p.1 ^ (α * (k : ℝ)) * Real.exp (-p.2 * p.1) *
              ((4 * Real.pi * p.2) ^ (-((n : ℝ) / 2)) * Real.exp (-r ^ 2 / (4 * p.2))) := by
            have := hp.1; have := hp.2; positivity
          rw [show (-Real.sin (Real.pi * (α * (k : ℝ))) * (-t) ^ k / (Real.pi * (k.factorial : ℝ)) *
              p.1 ^ (α * (k : ℝ))) * Real.exp (-p.2 * p.1) *
              ((4 * Real.pi * p.2) ^ (-((n : ℝ) / 2)) * Real.exp (-r ^ 2 / (4 * p.2))) =
              (-Real.sin (Real.pi * (α * (k : ℝ))) * (-t) ^ k / (Real.pi * (k.factorial : ℝ))) *
              (p.1 ^ (α * (k : ℝ)) * Real.exp (-p.2 * p.1) *
                ((4 * Real.pi * p.2) ^ (-((n : ℝ) / 2)) * Real.exp (-r ^ 2 / (4 * p.2)))) by ring,
            abs_mul, abs_of_nonneg hpos]
          refine mul_le_mul_of_nonneg_right ?_ hpos
          rw [abs_div, abs_mul, abs_neg, abs_pow, abs_neg, abs_of_pos ht,
            abs_of_pos (by positivity : (0 : ℝ) < Real.pi * (k.factorial : ℝ))]
          have hsin : |Real.sin (Real.pi * (α * (k : ℝ)))| ≤ 1 := Real.abs_sin_le_one _
          have hnum : |Real.sin (Real.pi * (α * (k : ℝ)))| * t ^ k ≤ t ^ k := by
            simpa using mul_le_mul_of_nonneg_right hsin (pow_nonneg ht.le k)
          exact div_le_div_of_nonneg_right hnum (by positivity)
        refine hbound_k.trans_eq ?_
        rw [(hterm_int_abs k).2]
        dsimp only [belowBound, α]
        have hpi_add : Real.pi ^ ((n : ℝ) / 2 + 1) = Real.pi ^ ((n : ℝ) / 2) * Real.pi := by
          rw [Real.rpow_add Real.pi_pos, Real.rpow_one]
        rw [hpi_add, show q * (k : ℝ) / 2 = q / 2 * (k : ℝ) by ring]
        ring
      have hsb := summable_belowBound hn hq0 hq1 hr ht.le
      refine ne_of_lt ((ENNReal.tsum_le_tsum hle).trans_lt ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => belowBound_nonneg hn hq0 hr ht.le k) hsb]
      exact ENNReal.ofReal_lt_top
    have hsw := MeasureTheory.integral_tsum hmeas_k hlint
    rw [hsw]
    have hsum_real : Summable (fun k : ℕ => ∫ p : ℝ × ℝ, termR k p ∂μP) := by
      refine Summable.of_norm_bounded (summable_belowBound hn hq0 hq1 hr ht.le) fun k => ?_
      have hterm_eq : ∫ p : ℝ × ℝ, termR k p ∂μP =
          (-Real.sin (Real.pi * (α * (k : ℝ))) * (-t) ^ k / (Real.pi * (k.factorial : ℝ))) *
            (Real.Gamma (1 + α * (k : ℝ)) * Real.Gamma ((n : ℝ) / 2 + α * (k : ℝ)) *
              (4 : ℝ) ^ (α * (k : ℝ)) / (Real.pi ^ ((n : ℝ) / 2) * r ^ ((n : ℝ) + 2 * (α * (k : ℝ))))) := by
        rw [← (hterm_int_abs k).2, ← integral_const_mul]
        congr 1; ext p; dsimp [termR]; ring
      rw [hterm_eq, Real.norm_eq_abs, abs_mul]
      have hpos : 0 ≤ Real.Gamma (1 + α * (k : ℝ)) * Real.Gamma ((n : ℝ) / 2 + α * (k : ℝ)) *
          (4 : ℝ) ^ (α * (k : ℝ)) / (Real.pi ^ ((n : ℝ) / 2) * r ^ ((n : ℝ) + 2 * (α * (k : ℝ)))) := by
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        have : 0 < Real.Gamma (1 + α * (k : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
        have : 0 < Real.Gamma ((n : ℝ) / 2 + α * (k : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
        have : 0 < (4 : ℝ) ^ (α * (k : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
        have : 0 < Real.pi ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
        have : 0 < r ^ ((n : ℝ) + 2 * (α * (k : ℝ))) := Real.rpow_pos_of_pos hr _
        positivity
      rw [abs_of_nonneg hpos, abs_div, abs_mul, abs_neg, abs_pow, abs_neg, abs_of_pos ht,
        abs_of_pos (by positivity : (0 : ℝ) < Real.pi * (k.factorial : ℝ))]
      have hle : |Real.sin (Real.pi * (α * (k : ℝ)))| * t ^ k / (Real.pi * (k.factorial : ℝ)) ≤
          t ^ k / (Real.pi * (k.factorial : ℝ)) := by
        have hnum : |Real.sin (Real.pi * (α * (k : ℝ)))| * t ^ k ≤ t ^ k := by
          simpa using mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (pow_nonneg ht.le k)
        exact div_le_div_of_nonneg_right hnum (by positivity)
      refine (mul_le_mul_of_nonneg_right hle hpos).trans_eq ?_
      dsimp only [belowBound, α]
      have hpi_add : Real.pi ^ ((n : ℝ) / 2 + 1) = Real.pi ^ ((n : ℝ) / 2) * Real.pi := by
        rw [Real.rpow_add Real.pi_pos, Real.rpow_one]
      rw [hpi_add, show q * (k : ℝ) / 2 = q / 2 * (k : ℝ) by ring]; ring
    exact hsum_real.hasSum
  -- Drop k = 0 (since sin 0 = 0) and lift to ℂ
  have hterm0 : ∫ p : ℝ × ℝ, termR 0 p ∂μP = 0 := by
    have : ∀ p, termR 0 p = 0 := fun p => by dsimp [termR]; simp
    simp [this]
  have hsum_succ : HasSum (fun k : ℕ => ∫ p : ℝ × ℝ, termR (k + 1) p ∂μP)
      (∫ p : ℝ × ℝ, K p.1 * Real.exp (-p.2 * p.1) *
        ((4 * Real.pi * p.2) ^ (-((n : ℝ) / 2)) * Real.exp (-r ^ 2 / (4 * p.2))) ∂μP) := by
    have h := (hasSum_nat_add_iff' 1).mpr hsum_int
    simpa [hterm0] using h
  have hsum_C := Complex.ofRealCLM.hasSum hsum_succ
  refine hsum_C.congr_fun fun k => ?_
  symm
  change ((∫ p : ℝ × ℝ, termR (k + 1) p ∂μP : ℝ) : ℂ) = radialTermBelow n q (t : ℂ) ‖x‖ (k + 1)
  have hterm_eq : ∫ p : ℝ × ℝ, termR (k + 1) p ∂μP =
      (-Real.sin (Real.pi * (α * ((k + 1 : ℕ) : ℝ))) * (-t) ^ (k + 1) / (Real.pi * ((k + 1).factorial : ℝ))) *
        (Real.Gamma (1 + α * ((k + 1 : ℕ) : ℝ)) * Real.Gamma ((n : ℝ) / 2 + α * ((k + 1 : ℕ) : ℝ)) *
          (4 : ℝ) ^ (α * ((k + 1 : ℕ) : ℝ)) /
          (Real.pi ^ ((n : ℝ) / 2) * r ^ ((n : ℝ) + 2 * (α * ((k + 1 : ℕ) : ℝ))))) := by
    rw [← (hterm_int_abs (k + 1)).2, ← integral_const_mul]
    congr 1; ext p; dsimp [termR]; ring
  rw [hterm_eq]
  unfold radialTermBelow
  dsimp only [α, r]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  congr 1
  have hpi_add : Real.pi ^ ((n : ℝ) / 2 + 1) = Real.pi ^ ((n : ℝ) / 2) * Real.pi := by
    rw [Real.rpow_add Real.pi_pos, Real.rpow_one]
  rw [hpi_add, show q * ((k + 1 : ℕ) : ℝ) / 2 = q / 2 * ((k + 1 : ℕ) : ℝ) by ring]
  ring


/-! ### Part 5: Polar-moment ratio, Gaussian Taylor moments, and `radialAbove_real` (`1 < q`, `t > 0`) -/

/-- Elementary uniqueness of globally convergent power series coefficients on `ℝ`. -/
lemma power_series_coeff_eq {a b : ℕ → ℂ} {f : ℝ → ℂ}
    (ha : ∀ s : ℝ, HasSum (fun m : ℕ => a m * (s : ℂ) ^ m) (f s))
    (hb : ∀ s : ℝ, HasSum (fun m : ℕ => b m * (s : ℂ) ^ m) (f s)) :
    ∀ m : ℕ, a m = b m := by
  let d : ℕ → ℂ := fun m => a m - b m
  have hd : ∀ s : ℝ, HasSum (fun m : ℕ => d m * (s : ℂ) ^ m) 0 := by
    intro s
    have hsub := (ha s).sub (hb s)
    rw [sub_self] at hsub
    exact hsub.congr_fun fun m => by dsimp [d]; ring
  have hd_norm_sum : Summable (fun m : ℕ => ‖d m‖) := by
    -- Convergence at s = 2 implies |d m| * 2^m → 0, hence |d m| ≤ C * (1/2)^m is summable
    have h2 := (hd 2).summable.tendsto_cofinite_zero
    have h2' : Tendsto (fun m : ℕ => ‖d m * ((2 : ℝ) : ℂ) ^ m‖) atTop (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero.mp (h2.comp (Nat.cofinite_eq_atTop ▸ tendsto_id)))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h2' 1 one_pos
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_right ((1 / 2 : ℝ) ^ N))
    have hk := hN (k + N) (Nat.le_add_left N k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hk
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + N) := by positivity
    have hle : ‖d (k + N)‖ ≤ (1 / 2 : ℝ) ^ (k + N) := by
      rw [one_div, inv_pow, ← one_div, le_div_iff₀ hpow]
      linarith
    exact hle.trans_eq (pow_add (1 / 2 : ℝ) k N)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    suffices h0 : d m = 0 from sub_eq_zero.mp h0
    have htail_zero : ∀ s : ℝ, s ≠ 0 →
        d m = -(s : ℂ) * ∑' k : ℕ, d (m + 1 + k) * (s : ℂ) ^ k := by
      intro s hs
      have h1 := (hasSum_nat_add_iff' m).mpr (hd s)
      have hzero_prefix : ∑ j ∈ Finset.range m, d j * (s : ℂ) ^ j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hj_eq := ih j (Finset.mem_range.mp hj)
          simp [d, hj_eq]
      rw [hzero_prefix, sub_zero] at h1
      have h2 := h1.mul_left (((s : ℂ) ^ m)⁻¹)
      rw [mul_zero] at h2
      have h3 : HasSum (fun k : ℕ => d (m + k) * (s : ℂ) ^ k) 0 := by
        refine h2.congr_fun fun k => ?_
        have hsC : (s : ℂ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast hs)
        rw [add_comm k m, pow_add]
        field_simp [hsC]
      have h4 := (hasSum_nat_add_iff' 1).mpr h3
      simp only [Finset.sum_range_one, add_zero, pow_zero, mul_one, zero_sub] at h4
      have h5 : HasSum (fun k : ℕ => (s : ℂ) * (d (m + 1 + k) * (s : ℂ) ^ k)) (-d m) := by
        refine h4.congr_fun fun k => ?_
        rw [show m + (k + 1) = m + 1 + k by omega, pow_succ]
        ring
      have hsum_k : Summable (fun k : ℕ => d (m + 1 + k) * (s : ℂ) ^ k) := by
        have h6 := h5.summable.mul_left ((s : ℂ)⁻¹)
        have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs
        exact h6.congr fun k => by field_simp [hsC]
      have heq : (s : ℂ) * ∑' k : ℕ, d (m + 1 + k) * (s : ℂ) ^ k = -d m :=
        (hsum_k.hasSum.mul_left (s : ℂ)).unique h5
      rw [← neg_neg (d m), ← heq]; ring
    let C : ℝ := ∑' k : ℕ, ‖d (m + 1 + k)‖
    have hsum_C : Summable (fun k : ℕ => ‖d (m + 1 + k)‖) := by
      have h := (summable_nat_add_iff (m + 1)).mpr hd_norm_sum
      exact h.congr fun k => by rw [add_comm]
    have hnorm_le : ∀ s : ℝ, 0 < s → s ≤ 1 → ‖d m‖ ≤ s * C := by
      intro s hs0 hs1
      rw [htail_zero s hs0.ne', norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      refine mul_le_mul_of_nonneg_left ?_ hs0.le
      have hle_k (k : ℕ) : ‖d (m + 1 + k) * (s : ℂ) ^ k‖ ≤ ‖d (m + 1 + k)‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le]
        simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hs0.le hs1) (norm_nonneg (d (m + 1 + k)))
      have hsn : Summable (fun k : ℕ => ‖d (m + 1 + k) * (s : ℂ) ^ k‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_k hsum_C
      exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle_k hsum_C)
    by_contra hne
    have hpos : 0 < ‖d m‖ := norm_pos_iff.mpr hne
    have hC_nn : 0 ≤ C := tsum_nonneg fun _ => norm_nonneg _
    let s : ℝ := min 1 (‖d m‖ / (2 * (C + 1)))
    have hs0 : 0 < s := lt_min one_pos (by positivity)
    have hs1 : s ≤ 1 := min_le_left _ _
    have hle := hnorm_le s hs0 hs1
    have hs_ub : s ≤ ‖d m‖ / (2 * (C + 1)) := min_le_right _ _
    have : s * C ≤ ‖d m‖ / 2 := by
      calc s * C ≤ (‖d m‖ / (2 * (C + 1))) * C := mul_le_mul_of_nonneg_right hs_ub hC_nn
        _ = ‖d m‖ * (C / (2 * (C + 1))) := by ring
        _ ≤ ‖d m‖ * (1 / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hpos.le
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
        _ = ‖d m‖ / 2 := by ring
    linarith

/-- Radial power-exponential integral: for `a > 0`, `q > 0`, `t > 0`,
`∫ ρ in Ioi 0, ρ^(a - 1) * exp(-t * ρ^q) = (1 / q) * Γ(a / q) * t^(-(a / q))`. -/
lemma integral_rpow_exp_neg_mul_rpow {a q t : ℝ} (ha : 0 < a) (hq : 0 < q) (ht : 0 < t) :
    ∫ ρ in Ioi (0 : ℝ), ρ ^ (a - 1) * Real.exp (-t * ρ ^ q) =
      (1 / q) * Real.Gamma (a / q) * t ^ (-(a / q)) := by
  let ψ : ℝ → ℝ := fun u => (u / t) ^ (1 / q)
  let ψ' : ℝ → ℝ := fun u => (1 / (q * t)) * (u / t) ^ (1 / q - 1)
  have hψ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' u) (Ioi 0) u := by
    intro u (hu : 0 < u)
    have h1 : HasDerivAt (fun x : ℝ => x / t) (1 / t) u := by
      simpa [one_div] using (hasDerivAt_id u).div_const t
    have h2 : HasDerivAt (fun y : ℝ => y ^ (1 / q)) ((1 / q) * (u / t) ^ (1 / q - 1)) (u / t) :=
      Real.hasDerivAt_rpow_const (p := 1 / q) (Or.inl (div_pos hu ht).ne')
    have h3 := h2.comp u h1
    have hd : (1 / q) * (u / t) ^ (1 / q - 1) * (1 / t) = ψ' u := by dsimp [ψ']; ring
    rw [hd] at h3
    exact h3.hasDerivWithinAt
  have hψ_inj : InjOn ψ (Ioi 0) := by
    intro x (hx : 0 < x) y (hy : 0 < y) hxy
    dsimp [ψ] at hxy
    have hpow := congrArg (fun z : ℝ => z ^ q) hxy
    rw [← Real.rpow_mul (div_pos hx ht).le, ← Real.rpow_mul (div_pos hy ht).le,
      one_div_mul_cancel hq.ne', Real.rpow_one, Real.rpow_one] at hpow
    field_simp [ht.ne'] at hpow
    exact hpow
  have hψ_img : ψ '' Ioi 0 = Ioi 0 := by
    ext ρ; simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; dsimp [ψ]; exact Real.rpow_pos_of_pos (div_pos hu ht) _
    · intro hρ
      refine ⟨t * ρ ^ q, mul_pos ht (Real.rpow_pos_of_pos hρ q), ?_⟩
      dsimp [ψ]
      rw [mul_div_cancel_left₀ _ ht.ne', ← Real.rpow_mul hρ.le, mul_one_div_cancel hq.ne',
        Real.rpow_one]
  have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Ioi (0 : ℝ)) (f := ψ) (f' := ψ')
    (g := fun ρ => ρ ^ (a - 1) * Real.exp (-t * ρ ^ q))
    measurableSet_Ioi hψ_deriv hψ_inj
  rw [hψ_img] at hch
  rw [hch, Real.Gamma_eq_integral (div_pos ha hq), mul_comm ((1 / q) * _) _, ← mul_assoc,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
  dsimp only [ψ, ψ']
  have hut : 0 < u / t := div_pos hu ht
  have hq_cancel : ((u / t) ^ (1 / q)) ^ q = u / t := by
    rw [← Real.rpow_mul hut.le, one_div_mul_cancel hq.ne', Real.rpow_one]
  rw [smul_eq_mul, abs_of_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hut _)),
    hq_cancel, show -t * (u / t) = -u by field_simp [ht.ne'],
    ← Real.rpow_mul hut.le]
  have hcomb : (u / t) ^ (1 / q - 1) * (u / t) ^ (1 / q * (a - 1)) = (u / t) ^ (a / q - 1) := by
    rw [← Real.rpow_add hut]; congr 1; ring
  have hsplit : (1 / (q * t)) * (u / t) ^ (a / q - 1) = (t ^ (-(a / q)) * (1 / q)) * u ^ (a / q - 1) := by
    rw [Real.div_rpow hu.le ht.le, Real.rpow_sub ht, Real.rpow_one, Real.rpow_neg ht.le]
    field_simp [hq.ne', ht.ne', (Real.rpow_pos_of_pos ht (a / q)).ne']
  calc 1 / (q * t) * (u / t) ^ (1 / q - 1) * ((u / t) ^ (1 / q * (a - 1)) * Real.exp (-u))
      = (1 / (q * t) * ((u / t) ^ (1 / q - 1) * (u / t) ^ (1 / q * (a - 1)))) * Real.exp (-u) := by ring
    _ = ((1 / (q * t)) * (u / t) ^ (a / q - 1)) * Real.exp (-u) := by rw [hcomb]
    _ = t ^ (-(a / q)) * (1 / q) * (Real.exp (-u) * u ^ (a / q - 1)) := by rw [hsplit]; ring

/-- Polar factorization of `∫ ξ, ⟪x, ξ⟫^(2k) * f ‖ξ‖` on `Space n` using `HaarToSphere`. -/
lemma integral_inner_pow_mul_radial (n : ℕ) (hn : 0 < n) (x : Space n) (k : ℕ) (f : ℝ → ℝ) :
    ∫ ξ : Space n, ⟪x, ξ⟫_ℝ ^ (2 * k) * f ‖ξ‖ =
      (∫ ω : Metric.sphere (0 : Space n) 1, ⟪x, ω.1⟫_ℝ ^ (2 * k) ∂(volume.toSphere)) *
        (∫ ρ in Ioi (0 : ℝ), ρ ^ (((n : ℝ) + 2 * (k : ℝ)) - 1) * f ρ) := by
  have : Nontrivial (Space n) := Module.nontrivial_of_finrank_pos
    (by simpa [finrank_euclideanSpace_fin] using hn : 0 < Module.finrank ℝ (Space n))
  have hdim : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  have h1 : ∫ ξ : Space n, ⟪x, ξ⟫_ℝ ^ (2 * k) * f ‖ξ‖ =
      ∫ ξ : ({(0 : Space n)}ᶜ : Set (Space n)), ⟪x, ξ.1⟫_ℝ ^ (2 * k) * f ‖ξ.1‖
        ∂((volume : Measure (Space n)).comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl fun ξ => ⟪x, ξ⟫_ℝ ^ (2 * k) * f ‖ξ‖,
      Measure.restrict_congr_set (ae_eq_univ.mpr (by simp [measure_singleton])), Measure.restrict_univ]
  rw [h1]
  have hmp := (volume : Measure (Space n)).measurePreserving_homeomorphUnitSphereProd
  have h2 := hmp.integral_comp (Homeomorph.measurableEmbedding _)
    (fun p : Metric.sphere (0 : Space n) 1 × Ioi (0 : ℝ) =>
      ⟪x, p.1.1⟫_ℝ ^ (2 * k) * (p.2.1 ^ (2 * k) * f p.2.1))
  have h2_lhs : ∫ ξ : ({(0 : Space n)}ᶜ : Set (Space n)),
      ⟪x, (homeomorphUnitSphereProd (Space n) ξ).1.1⟫_ℝ ^ (2 * k) *
        ((homeomorphUnitSphereProd (Space n) ξ).2.1 ^ (2 * k) *
          f (homeomorphUnitSphereProd (Space n) ξ).2.1)
      ∂((volume : Measure (Space n)).comap Subtype.val) =
      ∫ ξ : ({(0 : Space n)}ᶜ : Set (Space n)), ⟪x, ξ.1⟫_ℝ ^ (2 * k) * f ‖ξ.1‖
        ∂((volume : Measure (Space n)).comap Subtype.val) := by
    congr 1; ext ξ
    have hnorm : (homeomorphUnitSphereProd (Space n) ξ).2.1 = ‖ξ.1‖ :=
      homeomorphUnitSphereProd_apply_snd_coe (Space n) ξ
    have hdir : (homeomorphUnitSphereProd (Space n) ξ).1.1 = ‖ξ.1‖⁻¹ • ξ.1 :=
      homeomorphUnitSphereProd_apply_fst_coe (Space n) ξ
    have hne : ‖ξ.1‖ ≠ 0 := norm_ne_zero_iff.mpr ξ.2
    rw [hnorm, hdir, real_inner_smul_right, mul_pow, inv_pow]
    field_simp [pow_ne_zero (2 * k) hne]
  rw [← h2_lhs, h2]
  rw [MeasureTheory.integral_prod_mul (f := fun ω : Metric.sphere (0 : Space n) 1 => ⟪x, ω.1⟫_ℝ ^ (2 * k))
    (g := fun ρ : Ioi (0 : ℝ) => ρ.1 ^ (2 * k) * f ρ.1)]
  congr 1
  -- Rewrite integral over `volumeIoiPow (n - 1)` as set integral over `Ioi 0`
  rw [hdim, Measure.volumeIoiPow,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_subtype_comap measurableSet_Ioi
      (fun ρ : ℝ => (ENNReal.ofReal (ρ ^ (n - 1))).toReal • (ρ ^ (2 * k) * f ρ))]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) => ?_
  rw [ENNReal.toReal_ofReal (pow_nonneg hρ.le _), smul_eq_mul, ← mul_assoc,
    ← Real.rpow_natCast ρ (n - 1), ← Real.rpow_natCast ρ (2 * k), ← Real.rpow_add hρ]
  congr 2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.cast_sub hn]
  push_cast; ring

/-- Gaussian inner-product even moments via power-series matching of `gaussian_fourier_space`. -/
lemma gaussian_inner_moment (n : ℕ) (hn : 0 < n) (x : Space n) (k : ℕ) :
    ∫ ξ : Space n, ⟪x, ξ⟫_ℝ ^ (2 * k) * Real.exp (-‖ξ‖ ^ 2) =
      ((2 * k).factorial : ℝ) / (k.factorial : ℝ) * Real.pi ^ ((n : ℝ) / 2) * (‖x‖ ^ 2 / 4) ^ k := by
  have : Nontrivial (Space n) := Module.nontrivial_of_finrank_pos
    (by simpa [finrank_euclideanSpace_fin] using hn : 0 < Module.finrank ℝ (Space n))
  let f : ℝ → ℂ := fun s =>
    ((Real.pi ^ ((n : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-((s ^ 2 * ‖x‖ ^ 2 / 4 : ℝ) : ℂ))
  let a : ℕ → ℂ := fun m =>
    (Complex.I ^ m / (m.factorial : ℂ)) * ((∫ ξ : Space n, ⟪x, ξ⟫_ℝ ^ m * Real.exp (-‖ξ‖ ^ 2) : ℝ) : ℂ)
  let b : ℕ → ℂ := fun m =>
    if m % 2 = 0 then
      (((Real.pi ^ ((n : ℝ) / 2) * (-‖x‖ ^ 2 / 4) ^ (m / 2) / ((m / 2).factorial : ℝ)) : ℝ) : ℂ)
    else 0
  have hint_m (m : ℕ) : Integrable (fun ξ : Space n => ‖ξ‖ ^ m * Real.exp (-‖ξ‖ ^ 2)) volume := by
    refine (integrable_fun_norm_addHaar (volume : Measure (Space n))
      (f := fun y : ℝ => y ^ m * Real.exp (-y ^ 2))).mpr ?_
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := ((Module.finrank ℝ (Space n) - 1 : ℕ) : ℝ) + m) (p := 2)
      (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (by positivity))
      (by norm_num) one_pos
    refine h.congr_fun (fun y hy => ?_) measurableSet_Ioi
    dsimp only; simp only [smul_eq_mul, Real.rpow_two]
    rw [Real.rpow_add hy, Real.rpow_natCast, Real.rpow_natCast, mul_assoc, neg_mul, one_mul]
  have ha : ∀ s : ℝ, HasSum (fun m : ℕ => a m * (s : ℂ) ^ m) (f s) := by
    intro s
    have hgf := gaussian_fourier_space n one_pos (s • x)
    have hfs : f s = ∫ ξ : Space n, inversePhase (s • x) ξ * Complex.exp (-((1 : ℝ) : ℂ) * (‖ξ‖ ^ 2 : ℝ)) := by
      rw [hgf]
      dsimp [f]
      congr 2
      · simp
      · rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        congr 1; push_cast; ring
    rw [hfs]
    let term : ℕ → Space n → ℂ := fun m ξ =>
      ((Complex.I * ((s : ℂ) * (⟪x, ξ⟫_ℝ : ℂ))) ^ m / (m.factorial : ℂ)) *
        ((Real.exp (-‖ξ‖ ^ 2) : ℝ) : ℂ)
    have hpt_sum (ξ : Space n) :
        HasSum (fun m : ℕ => term m ξ)
          (inversePhase (s • x) ξ * Complex.exp (-((1 : ℝ) : ℂ) * (‖ξ‖ ^ 2 : ℝ))) := by
      have h1 := (NormedSpace.expSeries_div_hasSum_exp (Complex.I * ((s : ℂ) * (⟪x, ξ⟫_ℝ : ℂ)))).mul_right
        ((Real.exp (-‖ξ‖ ^ 2) : ℝ) : ℂ)
      rw [← Complex.exp_eq_exp_ℂ] at h1
      have htarget : Complex.exp (Complex.I * ((s : ℂ) * (⟪x, ξ⟫_ℝ : ℂ))) * ((Real.exp (-‖ξ‖ ^ 2) : ℝ) : ℂ) =
          inversePhase (s • x) ξ * Complex.exp (-((1 : ℝ) : ℂ) * (‖ξ‖ ^ 2 : ℝ)) := by
        unfold inversePhase
        rw [real_inner_smul_left, Complex.ofReal_mul, Complex.ofReal_exp]
        congr 2; push_cast; ring
      rwa [htarget] at h1
    have hmeas (m : ℕ) : AEStronglyMeasurable (term m) volume := by
      dsimp [term]
      exact ((((continuous_const.mul (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).pow m).div_const _).mul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_norm.pow 2).neg))).aestronglyMeasurable
    have hbound_int (m : ℕ) :
        ∫⁻ ξ : Space n, ‖term m ξ‖ₑ ≤
          ENNReal.ofReal ((|s| * ‖x‖) ^ m / (m.factorial : ℝ) *
            ∫ ξ : Space n, ‖ξ‖ ^ m * Real.exp (-‖ξ‖ ^ 2)) := by
      have hnorm_le (ξ : Space n) : ‖term m ξ‖ ≤ (|s| * ‖x‖) ^ m / (m.factorial : ℝ) *
          (‖ξ‖ ^ m * Real.exp (-‖ξ‖ ^ 2)) := by
        dsimp [term]
        rw [norm_mul, norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hcs : |⟪x, ξ⟫_ℝ| ≤ ‖x‖ * ‖ξ‖ := abs_real_inner_le_norm x ξ
        have hpow : (|s| * |⟪x, ξ⟫_ℝ|) ^ m ≤ (|s| * ‖x‖) ^ m * ‖ξ‖ ^ m := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg s]) m
        have hdiv := div_le_div_of_nonneg_right hpow (by positivity : (0 : ℝ) ≤ m.factorial)
        have hmul := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (-‖ξ‖ ^ 2)).le
        refine hmul.trans_eq ?_; ring
      have hint_tm : Integrable (term m) volume :=
        ((hint_m m).const_mul ((|s| * ‖x‖) ^ m / (m.factorial : ℝ))).mono' (hmeas m)
          (Eventually.of_forall hnorm_le)
      rw [← ofReal_integral_norm_eq_lintegral_enorm hint_tm]
      apply ENNReal.ofReal_le_ofReal
      rw [← integral_const_mul]
      exact integral_mono hint_tm.norm ((hint_m m).const_mul _) hnorm_le
    -- Summability of the upper bound series (uses integral_fun_norm_addHaar + Gautschi)
    have hsum_ub : Summable (fun m : ℕ => (|s| * ‖x‖) ^ m / (m.factorial : ℝ) *
        ∫ ξ : Space n, ‖ξ‖ ^ m * Real.exp (-‖ξ‖ ^ 2)) := by
      -- Evaluate ∫ ‖ξ‖^m exp(-‖ξ‖^2) via integral_fun_norm_addHaar + integral_rpow_exp_neg_mul_rpow
      let cS : ℝ := (Module.finrank ℝ (Space n) : ℝ) * (volume : Measure (Space n)).real (Metric.ball 0 1)
      have heval (m : ℕ) : ∫ ξ : Space n, ‖ξ‖ ^ m * Real.exp (-‖ξ‖ ^ 2) =
          cS * ((1 / 2 : ℝ) * Real.Gamma (((n : ℝ) + m) / 2)) := by
        have h := integral_fun_norm_addHaar (volume : Measure (Space n)) (f := fun y : ℝ => y ^ m * Real.exp (-y ^ 2))
        rw [h]
        simp only [nsmul_eq_mul, smul_eq_mul, cS]
        rw [← mul_assoc]
        congr 1
        have hr := integral_rpow_exp_neg_mul_rpow (a := (n : ℝ) + m) (q := 2) (t := 1)
          (add_pos_of_pos_of_nonneg (by exact_mod_cast hn) (Nat.cast_nonneg m)) (by norm_num) one_pos
        rw [Real.one_rpow, mul_one] at hr
        rw [← hr]
        refine setIntegral_congr_fun measurableSet_Ioi fun (y : ℝ) (hy : 0 < y) => ?_
        rw [finrank_euclideanSpace_fin, ← mul_assoc, ← Real.rpow_natCast y (n - 1),
          ← Real.rpow_natCast y m, ← Real.rpow_add hy, Real.rpow_two, neg_mul, one_mul, Nat.cast_sub hn]
        congr 2; push_cast; ring
      simp_rw [heval]
      -- Show ratio (m+1)/m → 0 since Γ((n+m+1)/2) / Γ((n+m)/2) ≤ ((n+m)/2)^(1/2) and denom has (m+1)
      let g : ℕ → ℝ := fun m => (|s| * ‖x‖) ^ m / (m.factorial : ℝ) *
        (cS * ((1 / 2 : ℝ) * Real.Gamma (((n : ℝ) + m) / 2)))
      have hcS_nn : 0 ≤ cS := by dsimp [cS]; positivity
      have hg_nn (m : ℕ) : 0 ≤ g m := by
        dsimp [g]
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        have : 0 < Real.Gamma (((n : ℝ) + m) / 2) := Real.Gamma_pos_of_pos (by positivity)
        positivity
      have hratio (m : ℕ) : g (m + 1) ≤
          ((|s| * ‖x‖) * (((n : ℝ) + m) / 2) ^ (1 / 2 : ℝ) / (m + 1 : ℝ)) * g m := by
        dsimp only [g]
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        have hG := gamma_add_le_rpow_mul_gamma (x := ((n : ℝ) + m) / 2) (δ := 1 / 2)
          (by positivity) (by norm_num) (by norm_num)
        rw [show ((n : ℝ) + m) / 2 + 1 / 2 = ((n : ℝ) + ((m + 1 : ℕ) : ℝ)) / 2 by push_cast; ring] at hG
        have hfact : ((m + 1).factorial : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [pow_succ, hfact]
        have hfac_pos : (0 : ℝ) < m.factorial := by positivity
        have hm1_pos : (0 : ℝ) < m + 1 := by positivity
        have h1 := mul_le_mul_of_nonneg_left hG (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have h1b := mul_le_mul_of_nonneg_left h1 hcS_nn
        have h2 := mul_le_mul_of_nonneg_left h1b (show 0 ≤ (|s| * ‖x‖) ^ m * (|s| * ‖x‖) / ((m + 1 : ℝ) * (m.factorial : ℝ)) by positivity)
        refine h2.trans_eq ?_
        field_simp [hfac_pos.ne', hm1_pos.ne']
      have htend : Tendsto (fun m : ℕ => (|s| * ‖x‖) * (((n : ℝ) + m) / 2) ^ (1 / 2 : ℝ) / (m + 1 : ℝ))
          atTop (𝓝 0) := by
        have hbase : Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        let K₀ : ℝ := (|s| * ‖x‖) * (((n : ℝ) + 1) / 2) ^ (1 / 2 : ℝ)
        refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hbase.const_mul K₀)
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hnn : 0 ≤ (|s| * ‖x‖) * (((n : ℝ) + m) / 2) ^ (1 / 2 : ℝ) / ((m : ℝ) + 1) := by positivity
        rw [Real.norm_of_nonneg hnn]
        have hnum : ((n : ℝ) + m) / 2 ≤ (((n : ℝ) + 1) / 2) * ((m : ℝ) + 1) := by
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith
        have hpow : (((n : ℝ) + m) / 2) ^ (1 / 2 : ℝ) ≤ (((n : ℝ) + 1) / 2) ^ (1 / 2 : ℝ) * ((m : ℝ) + 1) ^ (1 / 2 : ℝ) := by
          rw [← Real.mul_rpow (by positivity) hm1.le]
          exact Real.rpow_le_rpow (by positivity) hnum (by norm_num)
        have hsub : ((m : ℝ) + 1) ^ (1 / 2 : ℝ) / ((m : ℝ) + 1) = ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_sub_one hm1.ne']; congr 1; norm_num
        calc (|s| * ‖x‖) * (((n : ℝ) + m) / 2) ^ (1 / 2 : ℝ) / ((m : ℝ) + 1)
            ≤ (|s| * ‖x‖) * ((((n : ℝ) + 1) / 2) ^ (1 / 2 : ℝ) * ((m : ℝ) + 1) ^ (1 / 2 : ℝ)) / ((m : ℝ) + 1) := by
              gcongr
          _ = K₀ * (((m : ℝ) + 1) ^ (1 / 2 : ℝ) / ((m : ℝ) + 1)) := by dsimp [K₀]; ring
          _ = K₀ * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by rw [hsub]
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
      have hstep : ∀ j : ℕ, g (N + j) ≤ (1 / 2 : ℝ) ^ j * g N := by
        intro j; induction j with
        | zero => simp
        | succ j ih =>
          have hlt := hN (N + j) (Nat.le_add_right N j)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
          calc g (N + (j + 1)) = g ((N + j) + 1) := by rw [add_assoc]
            _ ≤ _ * g (N + j) := hratio (N + j)
            _ ≤ (1 / 2 : ℝ) * g (N + j) := mul_le_mul_of_nonneg_right hlt.le (hg_nn _)
            _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * g N) := mul_le_mul_of_nonneg_left ih (by norm_num)
            _ = (1 / 2 : ℝ) ^ (j + 1) * g N := by rw [pow_succ]; ring
      rw [← summable_nat_add_iff N]
      exact Summable.of_nonneg_of_le (fun j => hg_nn (j + N))
        (fun j => by rw [add_comm]; exact hstep j)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_right _)
    have hlint : (∑' m : ℕ, ∫⁻ ξ : Space n, ‖term m ξ‖ₑ) ≠ ⊤ := by
      refine ne_of_lt ((ENNReal.tsum_le_tsum hbound_int).trans_lt ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by
        refine mul_nonneg (by positivity) (integral_nonneg fun ξ => by positivity)) hsum_ub]
      exact ENNReal.ofReal_lt_top
    have hsw := MeasureTheory.integral_tsum hmeas hlint
    have hcongr : ∫ ξ : Space n, inversePhase (s • x) ξ * Complex.exp (-((1 : ℝ) : ℂ) * (‖ξ‖ ^ 2 : ℝ)) =
        ∫ ξ : Space n, (∑' m : ℕ, term m ξ) := by
      congr 1; ext ξ; exact (hpt_sum ξ).tsum_eq.symm
    rw [hcongr, hsw]
    have hterm_eval (m : ℕ) : ∫ ξ : Space n, term m ξ = a m * (s : ℂ) ^ m := by
      have hrew (ξ : Space n) : term m ξ =
          (Complex.I ^ m / (m.factorial : ℂ) * (s : ℂ) ^ m) *
            ((⟪x, ξ⟫_ℝ ^ m * Real.exp (-‖ξ‖ ^ 2) : ℝ) : ℂ) := by
        dsimp [term]
        rw [mul_pow, mul_pow]
        push_cast; ring
      simp_rw [hrew, integral_const_mul]
      have hofR : ∫ ξ : Space n, ((⟪x, ξ⟫_ℝ ^ m * Real.exp (-‖ξ‖ ^ 2) : ℝ) : ℂ) =
          ((∫ ξ : Space n, ⟪x, ξ⟫_ℝ ^ m * Real.exp (-‖ξ‖ ^ 2) : ℝ) : ℂ) := by
        change ∫ ξ, Complex.ofRealLI _ = Complex.ofRealLI _
        exact Complex.ofRealLI.integral_comp_comm _
      rw [hofR]; dsimp [a]; ring
    simp_rw [hterm_eval]
    have hsum_a : Summable (fun m : ℕ => a m * (s : ℂ) ^ m) := by
      refine Summable.of_norm_bounded hsum_ub fun m => ?_
      rw [← hterm_eval m]
      have h1 := norm_integral_le_integral_norm (μ := volume) (term m)
      have h2 : ∫ ξ : Space n, ‖term m ξ‖ ≤ (|s| * ‖x‖) ^ m / (m.factorial : ℝ) *
          ∫ ξ : Space n, ‖ξ‖ ^ m * Real.exp (-‖ξ‖ ^ 2) := by
        rw [← integral_const_mul]
        refine integral_mono ?_ ((hint_m m).const_mul _) fun ξ => ?_
        · exact (((hint_m m).const_mul ((|s| * ‖x‖) ^ m / (m.factorial : ℝ))).mono' (hmeas m)
            (Eventually.of_forall fun ξ => by
              dsimp [term]
              rw [norm_mul, norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul,
                Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
                Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
              have hpow : (|s| * |⟪x, ξ⟫_ℝ|) ^ m ≤ (|s| * ‖x‖) ^ m * ‖ξ‖ ^ m := by
                rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg s, abs_real_inner_le_norm x ξ]) m
              have hdiv := div_le_div_of_nonneg_right hpow (by positivity : (0 : ℝ) ≤ m.factorial)
              have hmul := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (-‖ξ‖ ^ 2)).le
              exact hmul.trans_eq (by ring))).norm
        · dsimp [term]
          rw [norm_mul, norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hpow : (|s| * |⟪x, ξ⟫_ℝ|) ^ m ≤ (|s| * ‖x‖) ^ m * ‖ξ‖ ^ m := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg s, abs_real_inner_le_norm x ξ]) m
          have hdiv := div_le_div_of_nonneg_right hpow (by positivity : (0 : ℝ) ≤ m.factorial)
          have hmul := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (-‖ξ‖ ^ 2)).le
          exact hmul.trans_eq (by ring)
      exact h1.trans h2
    exact hsum_a.hasSum
  have hb : ∀ s : ℝ, HasSum (fun m : ℕ => b m * (s : ℂ) ^ m) (f s) := by
    intro s
    have hexp := (NormedSpace.expSeries_div_hasSum_exp (-((s ^ 2 * ‖x‖ ^ 2 / 4 : ℝ) : ℂ))).mul_left
      ((Real.pi ^ ((n : ℝ) / 2) : ℝ) : ℂ)
    rw [← Complex.exp_eq_exp_ℂ] at hexp
    have heven : HasSum (fun j : ℕ => b (2 * j) * (s : ℂ) ^ (2 * j)) (f s) := by
      refine hexp.congr_fun fun j => ?_
      dsimp [b]
      simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by norm_num : 0 < 2)]
      push_cast
      rw [pow_mul, show (-((s : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2 / 4)) = (-(‖x‖ : ℂ) ^ 2 / 4) * (s : ℂ) ^ 2 by ring,
        mul_pow]
      ring
    -- Lift from even indices `2 * j` to all `m : ℕ` (odd terms are 0)
    have hcomp : HasSum (fun m : ℕ => b m * (s : ℂ) ^ m) (f s) := by
      have hinj : Function.Injective (fun j : ℕ => 2 * j) := fun j1 j2 h => by dsimp at h; omega
      refine (Function.Injective.hasSum_iff hinj ?_).mp heven
      intro m hm
      have hodd : m % 2 ≠ 0 := by
        intro h0; exact hm ⟨m / 2, by dsimp; omega⟩
      simp [b, hodd]
    exact hcomp
  have hcoeff := power_series_coeff_eq ha hb (2 * k)
  dsimp only [a, b] at hcoeff
  simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by norm_num : 0 < 2)] at hcoeff
  have hI2k : Complex.I ^ (2 * k) = ((-1 : ℝ) ^ k : ℝ) := by
    rw [pow_mul, Complex.I_sq]; push_cast; rfl
  rw [hI2k, ← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_mul] at hcoeff
  have hreal : (-1 : ℝ) ^ k / ((2 * k).factorial : ℝ) *
      (∫ ξ : Space n, ⟪x, ξ⟫_ℝ ^ (2 * k) * Real.exp (-‖ξ‖ ^ 2)) =
      Real.pi ^ ((n : ℝ) / 2) * (-‖x‖ ^ 2 / 4) ^ k / (k.factorial : ℝ) :=
    Complex.ofReal_injective hcoeff
  have hsign : (-‖x‖ ^ 2 / 4) ^ k = (-1 : ℝ) ^ k * (‖x‖ ^ 2 / 4) ^ k := by
    rw [show -‖x‖ ^ 2 / 4 = (-1 : ℝ) * (‖x‖ ^ 2 / 4) by ring, mul_pow]
  rw [hsign] at hreal
  have h1ne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have h2k_ne : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  have hk_ne : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp [h1ne, h2k_ne, hk_ne] at hreal ⊢
  linarith

/-- Real positive case `z = (t : ℂ)` (`t > 0`) of Part B (`1 < q`, any `x : Space n`). -/
lemma radialAbove_real (n : ℕ) (hn : 0 < n) {q t : ℝ} (hq : 1 < q) (ht : 0 < t) (x : Space n) :
    HasSum (fun k : ℕ => radialTermAbove n q (t : ℂ) ‖x‖ k)
      ((1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q (t : ℂ) ξ) := by
  have hq0 : 0 < q := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : Nontrivial (Space n) := Module.nontrivial_of_finrank_pos
    (by simpa [finrank_euclideanSpace_fin] using hn : 0 < Module.finrank ℝ (Space n))
  let term : ℕ → Space n → ℂ := fun m ξ =>
    ((Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) ^ m / (m.factorial : ℂ)) * ((Real.exp (-t * ‖ξ‖ ^ q) : ℝ) : ℂ)
  have hpt_sum (ξ : Space n) :
      HasSum (fun m : ℕ => term m ξ) (inversePhase x ξ * dampedMultiplier q (t : ℂ) ξ) := by
    have h1 := (NormedSpace.expSeries_div_hasSum_exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))).mul_right
      ((Real.exp (-t * ‖ξ‖ ^ q) : ℝ) : ℂ)
    rw [← Complex.exp_eq_exp_ℂ] at h1
    have htarget : Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * ((Real.exp (-t * ‖ξ‖ ^ q) : ℝ) : ℂ) =
        inversePhase x ξ * dampedMultiplier q (t : ℂ) ξ := by
      unfold inversePhase dampedMultiplier
      rw [Complex.ofReal_exp]
      congr 2; push_cast; ring
    rwa [htarget] at h1
  have hmeas (m : ℕ) : AEStronglyMeasurable (term m) volume := by
    dsimp [term]
    exact ((((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id))).pow m).div_const _).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr hq0.le))))).aestronglyMeasurable
  have hint_m (m : ℕ) : Integrable (fun ξ : Space n => ‖ξ‖ ^ m * Real.exp (-t * ‖ξ‖ ^ q)) volume := by
    refine (integrable_fun_norm_addHaar (volume : Measure (Space n))
      (f := fun y : ℝ => y ^ m * Real.exp (-t * y ^ q))).mpr ?_
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := ((Module.finrank ℝ (Space n) - 1 : ℕ) : ℝ) + m) (p := q)
      (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (by positivity)) hq0 ht
    refine h.congr_fun (fun y hy => ?_) measurableSet_Ioi
    dsimp only; simp only [smul_eq_mul]
    rw [Real.rpow_add hy, Real.rpow_natCast, Real.rpow_natCast, mul_assoc]
  -- Summability of upper bound ∫ ‖term m ξ‖ ≤ (‖x‖^m / m!) * ∫ ‖ξ‖^m exp(-t ‖ξ‖^q)
  let cS : ℝ := (Module.finrank ℝ (Space n) : ℝ) * (volume : Measure (Space n)).real (Metric.ball 0 1)
  have heval_norm (m : ℕ) : ∫ ξ : Space n, ‖ξ‖ ^ m * Real.exp (-t * ‖ξ‖ ^ q) =
      cS * ((1 / q) * Real.Gamma (((n : ℝ) + m) / q) * t ^ (-(((n : ℝ) + m) / q))) := by
    have h := integral_fun_norm_addHaar (volume : Measure (Space n))
      (f := fun y : ℝ => y ^ m * Real.exp (-t * y ^ q))
    rw [h]
    simp only [nsmul_eq_mul, smul_eq_mul, cS]
    rw [← mul_assoc]
    congr 1
    have hr := integral_rpow_exp_neg_mul_rpow (a := (n : ℝ) + m) (q := q) (t := t)
      (by positivity) hq0 ht
    rw [← hr]
    refine setIntegral_congr_fun measurableSet_Ioi fun (y : ℝ) (hy : 0 < y) => ?_
    rw [finrank_euclideanSpace_fin, ← mul_assoc, ← Real.rpow_natCast y (n - 1),
      ← Real.rpow_natCast y m, ← Real.rpow_add hy, Nat.cast_sub hn]
    congr 2; push_cast; ring
  have hsum_ub : Summable (fun m : ℕ => ‖x‖ ^ m / (m.factorial : ℝ) *
      ∫ ξ : Space n, ‖ξ‖ ^ m * Real.exp (-t * ‖ξ‖ ^ q)) := by
    simp_rw [heval_norm]
    let g : ℕ → ℝ := fun m => ‖x‖ ^ m / (m.factorial : ℝ) *
      (cS * ((1 / q) * Real.Gamma (((n : ℝ) + m) / q) * t ^ (-(((n : ℝ) + m) / q))))
    have hcS_nn : 0 ≤ cS := by dsimp [cS]; positivity
    have hg_nn (m : ℕ) : 0 ≤ g m := by
      dsimp [g]
      have : 0 < Real.Gamma (((n : ℝ) + m) / q) := Real.Gamma_pos_of_pos (by positivity)
      have : 0 < t ^ (-(((n : ℝ) + m) / q)) := Real.rpow_pos_of_pos ht _
      positivity
    let M : ℝ := ‖x‖ * t ^ (-(1 / q))
    have hM : 0 ≤ M := by
      have : 0 < t ^ (-(1 / q)) := Real.rpow_pos_of_pos ht _
      dsimp [M]; positivity
    have hratio (m : ℕ) : g (m + 1) ≤
        (M * (((n : ℝ) + m) / q) ^ (1 / q) / (m + 1 : ℝ)) * g m := by
      dsimp only [g]
      have h1q0 : 0 ≤ 1 / q := by positivity
      have h1q1 : 1 / q ≤ 1 := by rw [div_le_one hq0]; exact hq.le
      have hG := gamma_add_le_rpow_mul_gamma (x := ((n : ℝ) + m) / q) (δ := 1 / q)
        (by positivity) h1q0 h1q1
      rw [show ((n : ℝ) + m) / q + 1 / q = ((n : ℝ) + ((m + 1 : ℕ) : ℝ)) / q by push_cast; ring] at hG
      have hfact : ((m + 1).factorial : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have htpow : t ^ (-(((n : ℝ) + ((m + 1 : ℕ) : ℝ)) / q)) =
          t ^ (-(1 / q)) * t ^ (-(((n : ℝ) + m) / q)) := by
        rw [show -(((n : ℝ) + ((m + 1 : ℕ) : ℝ)) / q) = -(1 / q) + -(((n : ℝ) + m) / q) by push_cast; ring,
          Real.rpow_add ht]
      rw [pow_succ, hfact, htpow]
      have hfac_pos : (0 : ℝ) < m.factorial := by positivity
      have hm1_pos : (0 : ℝ) < m + 1 := by positivity
      have ht1 : 0 < t ^ (-(1 / q)) := Real.rpow_pos_of_pos ht _
      have ht2 : 0 < t ^ (-(((n : ℝ) + m) / q)) := Real.rpow_pos_of_pos ht _
      have h1 := mul_le_mul_of_nonneg_left hG (by positivity : (0 : ℝ) ≤ 1 / q)
      have h1b := mul_le_mul_of_nonneg_right h1 (mul_pos ht1 ht2).le
      have h2 := mul_le_mul_of_nonneg_left h1b hcS_nn
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ ‖x‖ ^ m * ‖x‖ / ((m + 1 : ℝ) * (m.factorial : ℝ)) by positivity)
      refine h3.trans_eq ?_
      dsimp [M]; field_simp [hfac_pos.ne', hm1_pos.ne']
    have htend : Tendsto (fun m : ℕ => M * (((n : ℝ) + m) / q) ^ (1 / q) / (m + 1 : ℝ)) atTop (𝓝 0) := by
      let α : ℝ := 1 - 1 / q
      have hα : 0 < α := by
        dsimp [α]
        have h1 : 1 / q < 1 := (div_lt_one hq0).mpr hq
        linarith
      have hbase : Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ (-α)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hα).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      let K₀ : ℝ := M * (((n : ℝ) + 1) / q) ^ (1 / q)
      refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hbase.const_mul K₀)
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [Real.norm_of_nonneg (by positivity)]
      have hnum : ((n : ℝ) + m) / q ≤ (((n : ℝ) + 1) / q) * ((m : ℝ) + 1) := by
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hqinv : 0 < 1 / q := one_div_pos.mpr hq0
        have hnm : (n : ℝ) + m ≤ ((n : ℝ) + 1) * ((m : ℝ) + 1) := by nlinarith
        have heq1 : ((n : ℝ) + m) / q = ((n : ℝ) + m) * (1 / q) := by ring
        have heq2 : (((n : ℝ) + 1) / q) * ((m : ℝ) + 1) = (((n : ℝ) + 1) * ((m : ℝ) + 1)) * (1 / q) := by ring
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_right hnm hqinv.le
      have hpow : (((n : ℝ) + m) / q) ^ (1 / q) ≤ (((n : ℝ) + 1) / q) ^ (1 / q) * ((m : ℝ) + 1) ^ (1 / q) := by
        rw [← Real.mul_rpow (by positivity) hm1.le]
        exact Real.rpow_le_rpow (by positivity) hnum (by positivity)
      have hsub : ((m : ℝ) + 1) ^ (1 / q) / ((m : ℝ) + 1) = ((m : ℝ) + 1) ^ (-α) := by
        rw [← Real.rpow_sub_one hm1.ne']; congr 1; dsimp [α]; ring
      calc M * (((n : ℝ) + m) / q) ^ (1 / q) / ((m : ℝ) + 1)
          ≤ M * ((((n : ℝ) + 1) / q) ^ (1 / q) * ((m : ℝ) + 1) ^ (1 / q)) / ((m : ℝ) + 1) := by gcongr
        _ = K₀ * (((m : ℝ) + 1) ^ (1 / q) / ((m : ℝ) + 1)) := by dsimp [K₀]; ring
        _ = K₀ * ((m : ℝ) + 1) ^ (-α) := by rw [hsub]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
    have hstep : ∀ j : ℕ, g (N + j) ≤ (1 / 2 : ℝ) ^ j * g N := by
      intro j; induction j with
      | zero => simp
      | succ j ih =>
        have hlt := hN (N + j) (Nat.le_add_right N j)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
        calc g (N + (j + 1)) = g ((N + j) + 1) := by rw [add_assoc]
          _ ≤ _ * g (N + j) := hratio (N + j)
          _ ≤ (1 / 2 : ℝ) * g (N + j) := mul_le_mul_of_nonneg_right hlt.le (hg_nn _)
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * g N) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2 : ℝ) ^ (j + 1) * g N := by rw [pow_succ]; ring
    rw [← summable_nat_add_iff N]
    exact Summable.of_nonneg_of_le (fun j => hg_nn (j + N))
      (fun j => by rw [add_comm]; exact hstep j)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_right _)
  have hnorm_term (m : ℕ) (ξ : Space n) :
      ‖term m ξ‖ ≤ ‖x‖ ^ m / (m.factorial : ℝ) * (‖ξ‖ ^ m * Real.exp (-t * ‖ξ‖ ^ q)) := by
    dsimp [term]
    rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hpow := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x ξ) m
    rw [mul_pow] at hpow
    have hdiv := div_le_div_of_nonneg_right hpow (by positivity : (0 : ℝ) ≤ m.factorial)
    have hmul := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (-t * ‖ξ‖ ^ q)).le
    exact hmul.trans_eq (by ring)
  have hlint : (∑' m : ℕ, ∫⁻ ξ : Space n, ‖term m ξ‖ₑ) ≠ ⊤ := by
    have hle (m : ℕ) : ∫⁻ ξ : Space n, ‖term m ξ‖ₑ ≤
        ENNReal.ofReal (‖x‖ ^ m / (m.factorial : ℝ) * ∫ ξ : Space n, ‖ξ‖ ^ m * Real.exp (-t * ‖ξ‖ ^ q)) := by
      have hint_tm : Integrable (term m) volume :=
        ((hint_m m).const_mul (‖x‖ ^ m / (m.factorial : ℝ))).mono' (hmeas m)
          (Eventually.of_forall (hnorm_term m))
      rw [← ofReal_integral_norm_eq_lintegral_enorm hint_tm]
      apply ENNReal.ofReal_le_ofReal
      rw [← integral_const_mul]
      exact integral_mono hint_tm.norm ((hint_m m).const_mul _) (hnorm_term m)
    refine ne_of_lt ((ENNReal.tsum_le_tsum hle).trans_lt ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)) hsum_ub]
    exact ENNReal.ofReal_lt_top
  -- Swap integral and sum
  have hswap : ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
      ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q (t : ℂ) ξ =
      ∑' m : ℕ, ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) * ∫ ξ : Space n, term m ξ := by
    have hcongr : ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q (t : ℂ) ξ =
        ∫ ξ : Space n, (∑' m : ℕ, term m ξ) := by
      congr 1; ext ξ; exact (hpt_sum ξ).tsum_eq.symm
    rw [hcongr, MeasureTheory.integral_tsum hmeas hlint, tsum_mul_left]
  -- Evaluate each term m: odd terms vanish, even terms equal radialTermAbove n q t ‖x‖ k
  have hodd_zero (k : ℕ) : ∫ ξ : Space n, term (2 * k + 1) ξ = 0 := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure (Space n)))
    have hneg : ∫ ξ : Space n, term (2 * k + 1) (-ξ) = ∫ ξ : Space n, term (2 * k + 1) ξ :=
      hmp.integral_comp (MeasurableEquiv.neg (Space n)).measurableEmbedding (fun ξ => term (2 * k + 1) ξ)
    have hpt_neg (ξ : Space n) : term (2 * k + 1) (-ξ) = -term (2 * k + 1) ξ := by
      dsimp [term]
      rw [inner_neg_right, norm_neg, Complex.ofReal_neg, mul_neg, Odd.neg_pow ⟨k, rfl⟩, neg_div, neg_mul]
    simp_rw [hpt_neg, integral_neg] at hneg
    -- -I = I implies I = 0
    have h2 : (2 : ℂ) * ∫ ξ : Space n, term (2 * k + 1) ξ = 0 := by linear_combination -hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have heven_eq (k : ℕ) :
      ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) * ∫ ξ : Space n, term (2 * k) ξ =
        radialTermAbove n q (t : ℂ) ‖x‖ k := by
    have hrew (ξ : Space n) : term (2 * k) ξ =
        (((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ) : ℝ) : ℂ) *
          ((⟪x, ξ⟫_ℝ ^ (2 * k) * Real.exp (-t * ‖ξ‖ ^ q) : ℝ) : ℂ) := by
      dsimp [term]
      rw [mul_pow, pow_mul, Complex.I_sq, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      push_cast; ring
    simp_rw [hrew, integral_const_mul]
    have hofR : ∫ ξ : Space n, ((⟪x, ξ⟫_ℝ ^ (2 * k) * Real.exp (-t * ‖ξ‖ ^ q) : ℝ) : ℂ) =
        ((∫ ξ : Space n, ⟪x, ξ⟫_ℝ ^ (2 * k) * Real.exp (-t * ‖ξ‖ ^ q) : ℝ) : ℂ) := by
      change ∫ ξ, Complex.ofRealLI _ = Complex.ofRealLI _
      exact Complex.ofRealLI.integral_comp_comm _
    rw [hofR]
    -- Compute ∫ ⟪x, ξ⟫^(2k) exp(-t ‖ξ‖^q) using polar_inner_moment_ratio + gaussian_inner_moment
    have hpol_q := integral_inner_pow_mul_radial n hn x k (fun ρ => Real.exp (-t * ρ ^ q))
    have hpol_g := integral_inner_pow_mul_radial n hn x k (fun ρ => Real.exp (-ρ ^ 2))
    have hr_q := integral_rpow_exp_neg_mul_rpow (a := (n : ℝ) + 2 * (k : ℝ)) (q := q) (t := t)
      (by positivity) hq0 ht
    have hr_g := integral_rpow_exp_neg_mul_rpow (a := (n : ℝ) + 2 * (k : ℝ)) (q := 2) (t := 1)
      (by positivity) (by norm_num) one_pos
    rw [Real.one_rpow, mul_one] at hr_g
    have hr_g' : ∫ ρ in Ioi (0 : ℝ), ρ ^ (((n : ℝ) + 2 * (k : ℝ)) - 1) * Real.exp (-ρ ^ 2) =
        (1 / 2 : ℝ) * Real.Gamma ((n : ℝ) / 2 + k) := by
      have hcongr : ∫ ρ in Ioi (0 : ℝ), ρ ^ (((n : ℝ) + 2 * (k : ℝ)) - 1) * Real.exp (-ρ ^ 2) =
          ∫ ρ in Ioi (0 : ℝ), ρ ^ (((n : ℝ) + 2 * (k : ℝ)) - 1) * Real.exp (-1 * ρ ^ (2 : ℝ)) :=
        setIntegral_congr_fun measurableSet_Ioi fun ρ _ => by rw [Real.rpow_two]; ring_nf
      rw [hcongr, hr_g, show ((n : ℝ) + 2 * (k : ℝ)) / 2 = (n : ℝ) / 2 + k by ring]
    rw [hr_q] at hpol_q
    rw [hr_g', gaussian_inner_moment n hn x k] at hpol_g
    have hG2_ne : (1 / 2 : ℝ) * Real.Gamma ((n : ℝ) / 2 + k) ≠ 0 :=
      mul_ne_zero (by norm_num) (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hsphere : ∫ ω : Metric.sphere (0 : Space n) 1, ⟪x, ω.1⟫_ℝ ^ (2 * k) ∂volume.toSphere =
        (((2 * k).factorial : ℝ) / (k.factorial : ℝ) * Real.pi ^ ((n : ℝ) / 2) * (‖x‖ ^ 2 / 4) ^ k) /
          ((1 / 2 : ℝ) * Real.Gamma ((n : ℝ) / 2 + k)) :=
      (eq_div_iff hG2_ne).mpr hpol_g.symm
    rw [hsphere] at hpol_q
    rw [hpol_q]
    unfold radialTermAbove
    dsimp only
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hpi_n : (2 * Real.pi) ^ n = (2 : ℝ) ^ n * Real.pi ^ ((n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2) := by
      rw [mul_pow, ← Real.rpow_natCast Real.pi n, mul_assoc, ← Real.rpow_add Real.pi_pos]
      have : (n : ℝ) / 2 + (n : ℝ) / 2 = (n : ℝ) := by ring
      rw [this]
    have hsign : (-‖x‖ ^ 2 / 4) ^ k = (-1 : ℝ) ^ k * (‖x‖ ^ 2 / 4) ^ k := by
      rw [show -‖x‖ ^ 2 / 4 = (-1 : ℝ) * (‖x‖ ^ 2 / 4) by ring, mul_pow]
    rw [hpi_n, hsign]
    have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hpi_ne : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have h2k_ne : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    have hk_ne : (k.factorial : ℝ) ≠ 0 := by positivity
    have hG_ne : Real.Gamma ((n : ℝ) / 2 + k) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp [h2n_ne, hpi_ne, h2k_ne, hk_ne, hG_ne, hq0.ne']
  -- Conclude HasSum
  have hsum_above : Summable (fun k : ℕ => radialTermAbove n q (t : ℂ) ‖x‖ k) :=
    Summable.of_norm_bounded (summable_aboveBound hn hq ht (R := ‖x‖)) fun k =>
      norm_radialTermAbove_le hn hq0 ht (norm_nonneg x) le_rfl (by simp [abs_of_pos ht]) k
  have hcomp : HasSum (fun m : ℕ => ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) * ∫ ξ : Space n, term m ξ)
      (∑' k : ℕ, radialTermAbove n q (t : ℂ) ‖x‖ k) := by
    have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp at h; omega
    refine (Function.Injective.hasSum_iff hinj ?_).mp ?_
    · intro m hm
      have hodd : ∃ k : ℕ, m = 2 * k + 1 := ⟨m / 2, by
        by_contra h
        exact hm ⟨m / 2, by dsimp; omega⟩⟩
      obtain ⟨k, rfl⟩ := hodd
      rw [hodd_zero k, mul_zero]
    · exact hsum_above.hasSum.congr_fun fun k => heven_eq k
  rw [hswap, hcomp.tsum_eq]
  exact hsum_above.hasSum

end

end MO109443H4

theorem OMA.solution : OMA.R_mo_109443_R1.H4 := by
  intro n hn q hq hq1 hq2
  refine ⟨?_, ?_, ?_⟩
  · -- Part A: 0 < q < 1, 0 < z.re, x ≠ 0
    intro z hz x hlt1 hx
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hsum_z : Summable (fun k : ℕ => OMA.S_mo_109443.radialTermBelow n q z ‖x‖ (k + 1)) :=
      Summable.of_norm_bounded
        ((MO109443H4.summable_belowBound hn hq hlt1 hr (norm_nonneg z)).comp_injective Nat.succ_injective)
        fun k => MO109443H4.norm_radialTermBelow_le hn hq hr le_rfl le_rfl (k + 1)
    have heq : (∑' k : ℕ, OMA.S_mo_109443.radialTermBelow n q z ‖x‖ (k + 1)) =
        (1 / (2 * Real.pi) ^ n : ℝ) *
          ∫ ξ : OMA.S_mo_109443.Space n,
            OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier q z ξ :=
      MO109443H4.analytic_continuation_rightHalfPlane
        (MO109443H4.differentiableOn_tsum_radialBelow n hn hq hlt1 hr)
        (MO109443H4.differentiableOn_fourierIntegral n hn hq x)
        (fun t ht => (MO109443H4.radialBelow_real n hn hq hlt1 ht hx).tsum_eq)
        hz
    rw [← heq]
    exact hsum_z.hasSum
  · -- Part B: 1 < q, 0 < z.re, x : Space n
    intro z hz x hgt1
    have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr (by intro h; rw [h] at hz; simp at hz)
    have hsum_z : Summable (fun k : ℕ => OMA.S_mo_109443.radialTermAbove n q z ‖x‖ k) :=
      Summable.of_norm_bounded
        (MO109443H4.summable_aboveBound hn hgt1 hznorm (R := ‖x‖))
        fun k => MO109443H4.norm_radialTermAbove_le hn hq hznorm (norm_nonneg x) le_rfl le_rfl k
    have heq : (∑' k : ℕ, OMA.S_mo_109443.radialTermAbove n q z ‖x‖ k) =
        (1 / (2 * Real.pi) ^ n : ℝ) *
          ∫ ξ : OMA.S_mo_109443.Space n,
            OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier q z ξ :=
      MO109443H4.analytic_continuation_rightHalfPlane
        (MO109443H4.differentiableOn_tsum_radialAbove n hn hgt1 ‖x‖ (norm_nonneg x))
        (MO109443H4.differentiableOn_fourierIntegral n hn hq x)
        (fun t ht => (MO109443H4.radialAbove_real n hn hgt1 ht x).tsum_eq)
        hz
    rw [← heq]
    exact hsum_z.hasSum
  · -- Part C: Local Abel limit
    intro t ht φ hφ h0
    exact MO109443H4.abel_limit_nonclassical n hn q hq hq1 t ht φ hφ h0
