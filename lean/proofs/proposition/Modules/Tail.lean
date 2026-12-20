import Mass

open scoped BigOperators
namespace LagariasCumulative
noncomputable section

def tilt (i k : ℕ) : ℝ := (1-primeQ i)*((3/2)*primeQ i)^k

lemma tilt_nonneg (i k : ℕ) : 0 ≤ tilt i k := by
  unfold tilt
  exact mul_nonneg (by linarith [q_le_half i]) (pow_nonneg (by positivity [q_nonneg i]) _)

lemma tilt_sum_le (i r : ℕ) :
    ∑ k : Fin (r+1), tilt i k.val ≤ (i+2 : ℝ)/(i+1) := by
  let t : ℝ := (3/2)*primeQ i
  have ht : 0 ≤ t := by dsimp [t]; positivity [q_nonneg i]
  have ht1 : 0 < 1-t := by dsimp [t]; linarith [q_le_half i]
  have hg : (∑ k : Fin (r+1), t^k.val)*(1-t) = 1-t^(r+1) := by
    rw [Fin.sum_univ_eq_sum_range,geom_sum_mul_neg]
  have hsum : (∑ k : Fin (r+1), t^k.val) ≤ 1/(1-t) := by
    apply (le_div_iff₀ ht1).mpr
    rw [hg]
    linarith [pow_nonneg ht (r+1)]
  unfold tilt
  rw [← Finset.mul_sum]
  change (1-primeQ i)*(∑ k : Fin (r+1), t^k.val) ≤ _
  calc
    _ ≤ (1-primeQ i)*(1/(1-t)) := mul_le_mul_of_nonneg_left hsum (by linarith [q_le_half i])
    _ ≤ _ := by
      rw [mul_one_div]
      apply (div_le_div_iff₀ ht1 (by positivity : 0 < (i:ℝ)+1)).mpr
      dsimp [t]
      have hq := (le_div_iff₀ (by positivity : 0 < (i:ℝ)+2)).mp (q_le_bound i)
      have hi : 0 ≤ (i:ℝ) := Nat.cast_nonneg i
      nlinarith

lemma telescoping_prod (m : ℕ) : ∏ i : Fin m, ((i.val+2 : ℝ)/(i.val+1)) = m+1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    rw [ih]
    field_simp
    ring

lemma tilt_all_le (m r : ℕ) :
    ∑ a : Fin m → Fin (r+1), ∏ i : Fin m, tilt i.val (a i).val ≤ m+1 := by
  rw [← Fintype.prod_sum (fun (i : Fin m) (k : Fin (r+1)) => tilt i.val k.val)]
  rw [← telescoping_prod m]
  apply Finset.prod_le_prod₀
  · intro i hi
    exact Finset.sum_nonneg fun k _ => tilt_nonneg _ _
  · intro i hi
    exact tilt_sum_le _ _

lemma tilt_eq {m r : ℕ} (a : Fin m → Fin (r+1)) :
    (∏ i : Fin m, tilt i.val (a i).val) =
      (3/2:ℝ)^(∑ i, (a i).val) * (∏ i : Fin m, factor i.val (a i).val) := by
  rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  unfold tilt factor
  rw [mul_pow]
  ring

def normalized {m r : ℕ} (a : Fin m → Fin (r+1)) : ℝ := ∏ i : Fin m, factor i.val (a i).val

def mass (m r : ℕ) : ℝ := ∑ a : Fin m → Fin (r+1), if (∑ i, (a i).val) ≤ r then normalized a else 0

lemma mass_bounds (m r : ℕ) :
    mass m r ≤ 1 ∧ 1-(m:ℝ)*(1/2)^(r+1)-(m+1:ℝ)*(2/3)^(r+1) ≤ mass m r := by
  have hwn : ∀ a : Fin m → Fin (r+1), 0 ≤ normalized a := by
    intro a
    unfold normalized
    exact Finset.prod_nonneg fun i _ => factor_nonneg _ _
  constructor
  · apply le_trans _ (all_mass_le_one m r)
    unfold mass
    apply Finset.sum_le_sum
    intro a ha
    split_ifs
    · rfl
    · exact hwn a
  · let bad : ℝ := ∑ a : Fin m → Fin (r+1), if r < (∑ i, (a i).val) then normalized a else 0
    have hadd : mass m r + bad = ∑ a : Fin m → Fin (r+1), normalized a := by
      unfold mass bad
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      by_cases h : (∑ i, (a i).val) ≤ r
      · simp [h,not_lt_of_ge h]
      · simp [h,lt_of_not_ge h]
    have hbad : bad ≤ (m+1:ℝ)*(2/3)^(r+1) := by
      calc
        bad ≤ ∑ a : Fin m → Fin (r+1), (2/3:ℝ)^(r+1) * ∏ i : Fin m, tilt i.val (a i).val := by
          unfold bad
          apply Finset.sum_le_sum
          intro a ha
          by_cases h : r < (∑ i, (a i).val)
          · rw [ite_eq_left h,tilt_eq,← mul_assoc]
            change normalized a ≤ _
            have hh : (3/2:ℝ)^(r+1) ≤ (3/2:ℝ)^(∑ i, (a i).val) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have hh' := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2/3:ℝ)^(r+1))
            rw [← mul_pow] at hh'
            norm_num at hh'
            calc
              _ = 1*normalized a := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right hh' (hwn a)
          · rw [ite_eq_right h]
            exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => tilt_nonneg _ _)
        _ ≤ _ := by
          rw [← Finset.mul_sum,mul_comm (m+1:ℝ)]
          exact mul_le_mul_of_nonneg_left (tilt_all_le m r) (by positivity)
    unfold normalized at hadd
    linarith [all_mass_lower m r]

end
end LagariasCumulative
