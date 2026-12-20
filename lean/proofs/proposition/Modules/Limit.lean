import PrimeAsymptotic
open Filter Topology Real
namespace LagariasCumulative
noncomputable section

def cut (n : ℕ) : ℕ := n-Nat.sqrt n

lemma sqrt_top : Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro k
  exact ⟨k^2,fun n hn => Nat.le_sqrt'.mpr hn⟩

lemma cut_top : Tendsto cut atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro k
  refine ⟨(k+2)^2,?_⟩
  intro n hn
  have hs := Nat.le_sqrt'.mpr hn
  have h := Nat.sqrt_le' n
  dsimp [cut]
  have hsq : Nat.sqrt n + k ≤ Nat.sqrt n ^ 2 := by
    have hmul := Nat.mul_le_mul_left (Nat.sqrt n) (show 2 ≤ Nat.sqrt n by omega)
    rw [pow_two]
    omega
  omega

lemma sqrt_ratio : Tendsto (fun n : ℕ => (Nat.sqrt n:ℝ)/n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1/(Nat.sqrt n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat.comp sqrt_top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Filter.Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hx : 0 < (Nat.sqrt n:ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    apply (div_le_div_iff₀ hn' hx).mpr
    exact_mod_cast (by simpa [pow_two] using Nat.sqrt_le' n)

lemma cut_ratio : Tendsto (fun n : ℕ => (cut n:ℝ)/n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop)).sub sqrt_ratio
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hz : (n:ℝ) ≠ 0 := by positivity
  rw [cut,Nat.cast_sub (Nat.sqrt_le_self n),sub_div,div_self hz]

lemma cut_log : Tendsto (fun n : ℕ => log (cut n:ℝ)-log (n:ℝ)) atTop (𝓝 0) := by
  have h := cut_ratio.log one_ne_zero
  simp only [log_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hc : (cut n:ℝ) ≠ 0 := by
    have : 0 < cut n := Nat.sub_pos_of_lt (Nat.sqrt_lt_self hn)
    positivity
  have hz : (n:ℝ) ≠ 0 := by positivity
  rw [log_div hc hz]

lemma cut_loglog : Tendsto (fun n : ℕ => log (log (cut n:ℝ))-log (log (n:ℝ))) atTop (𝓝 0) := by
  have hn := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := cut_log.div_atTop hn
  have hh := h.const_add 1
  simp only [add_zero] at hh
  have hr : Tendsto (fun n : ℕ => log (cut n:ℝ)/log (n:ℝ)) atTop (𝓝 1) := by
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have hlog := (log_pos (by exact_mod_cast hn : (1:ℝ)<n)).ne'
    change 1 + (log (cut n:ℝ)-log (n:ℝ))/log (n:ℝ) = _
    field_simp [hlog]
    ring
  have ht := hr.log one_ne_zero
  simp only [log_one] at ht
  apply ht.congr'
  filter_upwards [cut_top.eventually_ge_atTop 2,eventually_gt_atTop (1:ℕ)] with n hc hn
  have hl := (log_pos (by exact_mod_cast (by omega : 1 < cut n) : (1:ℝ)<cut n)).ne'
  have hlog := (log_pos (by exact_mod_cast hn : (1:ℝ)<n)).ne'
  rw [log_div hl hlog]

lemma tail_zero :
    Tendsto (fun n : ℕ => 2*((n:ℝ)+1)^2*(2/3)^(Nat.sqrt n+1)) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => 2*((m:ℝ)+1)^4*(2/3)^(m+1)) atTop (𝓝 0) := by
    have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 4 (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).comp
      ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id)
    convert ht.const_mul 2 using 1
    · ext m
      simp
      ring
    · ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.comp sqrt_top)
  · intro n
    positivity
  · intro n
    have hn : (n:ℝ)+1 ≤ ((Nat.sqrt n:ℝ)+1)^2 := by exact_mod_cast Nat.succ_le_succ_sqrt' n
    dsimp
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1) hn 2
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ (2/3:ℝ)^(Nat.sqrt n+1))
    convert hh using 1
    ring

lemma result : Tendsto (fun n : ℕ => W n-mainTerm n) atTop (𝓝 0) := by
  have hc : Tendsto (fun n => mainTerm (cut n)-mainTerm n) atTop (𝓝 0) := by
    have h := (cut_log.add cut_loglog).const_mul (exp eulerMascheroniConstant)
    simp only [add_zero,mul_zero] at h
    apply h.congr
    intro n
    unfold mainTerm
    ring
  have hl := ((E_limit.comp cut_top).add hc).sub tail_zero
  simp only [add_zero,sub_zero] at hl
  have hlow : Tendsto (fun n : ℕ => E (cut n)-2*((n:ℝ)+1)^2*(2/3)^(Nat.sqrt n+1)-mainTerm n) atTop (𝓝 0) := by
    apply hl.congr
    intro n
    dsimp
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow E_limit
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact sub_le_sub_right (W_approx hn (Nat.sqrt_le_self n)).1 _
  · exact Filter.Eventually.of_forall fun n => sub_le_sub_right (W_upper n) _

end
end LagariasCumulative
