import Tail
open scoped BigOperators
namespace LagariasCumulative
noncomputable section

lemma normalized_times_E {m r : ℕ} (a : Fin m → Fin (r+1)) :
    E m * normalized a = ∏ i : Fin m, primeQ i.val ^ (a i).val := by
  unfold E normalized factor
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have h : 1-primeQ i.val ≠ 0 := by linarith [q_lt_one i.val]
  rw [← mul_assoc,inv_mul_cancel₀ h,one_mul]

lemma lower_bound {m b n : ℕ} (hn : 1 ≤ n) (hm : m+b ≤ n) :
    E m*(1-(m:ℝ)*(1/2)^(b+1)-(m+1:ℝ)*(2/3)^(b+1)) ≤ W n := by
  apply le_trans (mul_le_mul_of_nonneg_left (mass_bounds m b).2 (E_nonneg m))
  unfold mass
  rw [Finset.mul_sum]
  simp_rw [mul_ite,mul_zero,normalized_times_E, ← Finset.sum_filter]
  exact W_lower hn hm

lemma E_le (m : ℕ) : E m ≤ m+1 := by
  unfold E
  rw [← telescoping_prod m]
  apply Finset.prod_le_prod₀
  · intro i hi
    exact inv_nonneg.mpr (sub_nonneg.mpr (q_lt_one i.val).le)
  · intro i hi
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ (by linarith [q_lt_one i.val]) (by positivity : 0 < (i.val:ℝ)+1)).mpr
    have hq := (le_div_iff₀ (by positivity : 0 < (i.val:ℝ)+2)).mp (q_le_bound i.val)
    nlinarith

lemma W_approx {n b : ℕ} (hn : 1 ≤ n) (hb : b ≤ n) :
    E (n-b) - 2*((n:ℝ)+1)^2*(2/3)^(b+1) ≤ W n ∧ W n ≤ E n := by
  refine ⟨?_, W_upper n⟩
  have hl := lower_bound (m := n-b) (b := b) hn (by omega)
  have hE := E_le (n-b)
  have hnle : ((n-b:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n b
  have hpow : (1/2:ℝ)^(b+1) ≤ (2/3:ℝ)^(b+1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h1 := mul_le_mul (show ((n-b:ℕ):ℝ) ≤ (n:ℝ)+1 by linarith) hpow (by positivity) (by positivity : 0 ≤ (n:ℝ)+1)
  have h2 := mul_le_mul_of_nonneg_right (show ((n-b:ℕ):ℝ)+1 ≤ (n:ℝ)+1 by linarith) (by positivity : 0 ≤ (2/3:ℝ)^(b+1))
  have he' : E (n-b) ≤ (n:ℝ)+1 := by linarith
  have hprod := mul_le_mul he' (add_le_add h1 h2)
    (by positivity : 0 ≤ ((n-b:ℕ):ℝ)*(1/2)^(b+1)+(((n-b:ℕ):ℝ)+1)*(2/3)^(b+1))
    (by positivity : 0 ≤ (n:ℝ)+1)
  nlinarith

end
end LagariasCumulative
