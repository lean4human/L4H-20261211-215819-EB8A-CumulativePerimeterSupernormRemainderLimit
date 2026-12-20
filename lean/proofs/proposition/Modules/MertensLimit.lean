import Mathlib
import D5.S3.Weil.Mertens.Third
import D5.S3.Weil.Mertens.WeightedPrimeLimit

open Filter Topology Real MeasureTheory Set Finset
namespace LagariasCumulative
noncomputable section

lemma E2p_scaled :
    Tendsto (fun x : ℝ => log x * Mertens.E₂p x) atTop (𝓝 0) := by
  obtain ⟨ell,hell⟩ := D5.S3.Weil.Mertens.WeightedPrimeLimit.exists_E1p_limit
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hell (ε/3) (by positivity)
  refine ⟨max N 2,?_⟩
  intro x hx
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hxN : N ≤ x := le_trans (le_max_left _ _) hx
  have hl : 0 < log x := log_pos (by linarith)
  have hpoint := hN x hxN
  rw [Real.dist_eq,abs_lt] at hpoint
  have hi := Mertens.integrable_E₁p_div_mul_log_sq hx2
  have hlow : (ell-ε/3)/log x ≤ ∫ t in Ioi x, Mertens.E₁p t/(t*log t^2) := by
    rw [← Mertens.integ_div_mul_log_sq (ell-ε/3) hx2]
    apply setIntegral_mono_on (Mertens.integrable_const_div_mul_log_sq _ hx2) hi measurableSet_Ioi
    intro y hy
    have hyN : N ≤ y := hxN.trans hy.le
    have hs := hN y hyN
    rw [Real.dist_eq,abs_lt] at hs
    apply div_le_div_of_nonneg_right (by linarith) (by
      have : 0 < y := by linarith [show x < y from hy]
      positivity)
  have hhigh : (∫ t in Ioi x, Mertens.E₁p t/(t*log t^2)) ≤ (ell+ε/3)/log x := by
    rw [← Mertens.integ_div_mul_log_sq (ell+ε/3) hx2]
    apply setIntegral_mono_on hi (Mertens.integrable_const_div_mul_log_sq _ hx2) measurableSet_Ioi
    intro y hy
    have hyN : N ≤ y := hxN.trans hy.le
    have hs := hN y hyN
    rw [Real.dist_eq,abs_lt] at hs
    apply div_le_div_of_nonneg_right (by linarith) (by
      have : 0 < y := by linarith [show x < y from hy]
      positivity)
  rw [Mertens.E₂p.eq hx2,Real.dist_eq,sub_zero,abs_lt,mul_sub]
  rw [mul_div_cancel₀ _ hl.ne']
  have hlo := (div_le_iff₀ hl).mp hlow
  have hhi := (le_div_iff₀ hl).mp hhigh
  constructor <;> nlinarith [hpoint.1,hpoint.2]

end
end LagariasCumulative

namespace LagariasCumulative
noncomputable section

lemma E3_decomp (x : ℝ) : Mertens.E₃ x =
    (∑ n ∈ Ioc 0 ⌊x⌋₊, Mertens.M_eq_summand n - (Mertens.M - Mertens.γ)) - Mertens.E₂p x := by
  unfold Mertens.E₃ Mertens.E₂p
  have h (n : ℕ) : Mertens.M_eq_summand n =
      (if n.Prime then log (1-1/n) else 0) + (if n.Prime then (1:ℝ)/n else 0) := by
    unfold Mertens.M_eq_summand
    split_ifs <;> ring
  simp_rw [h]
  rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_add_distrib,Mertens.γ.eq_eulerMascheroni]
  ring

lemma E3_scaled : Tendsto (fun x : ℝ => log x * Mertens.E₃ x) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun x : ℝ => log x *
      (∑ n ∈ Ioc 0 ⌊x⌋₊, Mertens.M_eq_summand n - (Mertens.M - Mertens.γ))) atTop (𝓝 0) := by
    have hu : Tendsto (fun x : ℝ => 4 * (log x / x)) atTop (𝓝 0) := by
      simpa using (isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 4)
    have hlu : Tendsto (fun x : ℝ => -(4*(log x/x))) atTop (𝓝 0) := by simpa using hu.neg
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlu hu
    · filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
      have hl : 0 ≤ log x := log_nonneg (by linarith)
      have hb := (abs_le.mp (Mertens.sum_M_eq_summand_le' hx)).1
      have h := mul_le_mul_of_nonneg_left hb hl
      convert h using 1; ring
    · filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
      have hl : 0 ≤ log x := log_nonneg (by linarith)
      have hb := (abs_le.mp (Mertens.sum_M_eq_summand_le' hx)).2
      have h := mul_le_mul_of_nonneg_left hb hl
      convert h using 1; ring
  have ht := hsmall.sub E2p_scaled
  simp only [sub_zero] at ht
  apply ht.congr
  intro x
  rw [E3_decomp]
  ring

def primeProduct (x : ℝ) : ℝ :=
    (∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1-(1:ℝ)/p))⁻¹

lemma refined_mertens :
    Tendsto (fun x : ℝ => primeProduct x - exp eulerMascheroniConstant * log x) atTop (𝓝 0) := by
  have hE : Tendsto Mertens.E₃ atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₃.bound'
  have he : Tendsto (fun y : ℝ => if y=0 then -1 else (exp (-y)-1)/y) (𝓝 0) (𝓝 (-1)) := by
    have hd : HasDerivAt (fun y : ℝ => exp (-y)) (-1) 0 := by
      convert (Real.hasDerivAt_exp (-(0:ℝ))).comp 0 ((hasDerivAt_id (0:ℝ)).neg) using 1
      · rfl
      · simp
    rw [hasDerivAt_iff_tendsto_slope] at hd
    have hc := continuousAt_update_same.mpr hd
    convert hc.tendsto using 1
    · ext y
      by_cases h : y = 0
      · simp [h]
      · simp [h,slope_def_field]
    · simp
  have hh := (E3_scaled.mul (he.comp hE)).const_mul (exp eulerMascheroniConstant)
  simp at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hl := (log_pos hx).ne'
  rw [primeProduct,Mertens.prod_one_minus_div_prime_eq hx]
  rw [exp_neg]
  by_cases h : Mertens.E₃ x=0
  · simp [h,exp_neg,div_inv_eq_mul,mul_comm]
  · simp [h]
    rw [exp_neg]
    field_simp [h,hl,exp_ne_zero]

end
end LagariasCumulative
