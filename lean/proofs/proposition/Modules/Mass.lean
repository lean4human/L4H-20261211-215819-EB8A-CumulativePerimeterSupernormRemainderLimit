import Bounds
open scoped BigOperators
namespace LagariasCumulative
noncomputable section

lemma q_le_bound (i : ℕ) : primeQ i ≤ 1/(i+2 : ℝ) := by
  unfold primeQ
  rw [one_div]
  apply inv_anti₀ (by positivity)
  exact_mod_cast Nat.add_two_le_nth_prime i

lemma q_le_half (i : ℕ) : primeQ i ≤ 1/2 := by
  apply (q_le_bound i).trans
  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
  linarith [(Nat.cast_nonneg i : 0 ≤ (i:ℝ))]
def factor (i k : ℕ) : ℝ := (1-primeQ i)*(primeQ i)^k

lemma factor_nonneg (i k : ℕ) : 0 ≤ factor i k := by
  unfold factor
  exact mul_nonneg (by linarith [q_le_half i]) (pow_nonneg (q_nonneg i) _)

lemma factor_sum (i r : ℕ) :
    ∑ k : Fin (r+1), factor i k.val = 1-(primeQ i)^(r+1) := by
  unfold factor
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range, mul_comm, geom_sum_mul_neg]

lemma factor_sum_nonneg (i r : ℕ) :
    0 ≤ ∑ k : Fin (r+1), factor i k.val :=
  Finset.sum_nonneg fun k _ => factor_nonneg i k.val

lemma factor_sum_le_one (i r : ℕ) :
    ∑ k : Fin (r+1), factor i k.val ≤ 1 := by
  rw [factor_sum]
  linarith [pow_nonneg (q_nonneg i) (r+1)]

lemma all_mass {m r : ℕ} :
    ∑ a : Fin m → Fin (r+1), ∏ i : Fin m, factor i.val (a i).val = ∏ i : Fin m, (1-(primeQ i.val)^(r+1)) := by
  simp_rw [← factor_sum]
  exact (Fintype.prod_sum (fun (i : Fin m) (k : Fin (r+1)) => factor i.val k.val)).symm

lemma all_mass_le_one (m r : ℕ) :
    ∑ a : Fin m → Fin (r+1), ∏ i : Fin m, factor i.val (a i).val ≤ 1 := by
  rw [all_mass]
  apply Finset.prod_le_one₀
  · intro i hi
    rw [← factor_sum]
    exact factor_sum_nonneg _ _
  · intro i hi
    rw [← factor_sum]
    exact factor_sum_le_one _ _

lemma all_mass_lower (m r : ℕ) :
    1-(m:ℝ)*(1/2)^(r+1) ≤ ∑ a : Fin m → Fin (r+1), ∏ i : Fin m, factor i.val (a i).val := by
  rw [all_mass]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    have hprimeQ : primeQ m ^ (r+1) ≤ (1/2:ℝ)^(r+1) :=
      pow_le_pow_left₀ (q_nonneg _) (q_le_half _) _
    have h1 : 0 ≤ 1-primeQ m^(r+1) := by rw [← factor_sum]; exact factor_sum_nonneg _ _
    have h2 := mul_le_mul_of_nonneg_right ih h1
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg m : 0 ≤ (m:ℝ)) (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (r+1))) (pow_nonneg (q_nonneg m) (r+1))]


end
end LagariasCumulative
