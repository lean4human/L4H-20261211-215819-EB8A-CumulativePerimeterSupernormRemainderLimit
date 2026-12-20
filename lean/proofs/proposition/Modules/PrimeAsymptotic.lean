import Comparison
import MertensLimit
import D5.S3.Arith.Robin.PriceRecord.PrimeBoundarySecondOrder
open scoped BigOperators
open Filter Topology Real
open D5.S3.Arith.Robin.PriceRecord
namespace LagariasCumulative
noncomputable section
lemma product_eq (n : ℕ) :
    E (n+1) = primeProduct (Nat.nth Nat.Prime n) := by
  classical
  unfold primeProduct E
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_bij (fun i _ => Nat.nth Nat.Prime i.val) ?_ ?_ ?_ ?_
  · intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr ⟨(Nat.prime_nth_prime _).pos,?_⟩,Nat.prime_nth_prime _⟩
    rw [Nat.floor_natCast]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  · intro i hi j hj he
    exact Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective he)
  · intro p hp
    obtain ⟨hp,hprime⟩ := Finset.mem_filter.mp hp
    have hle := (Finset.mem_Ioc.mp hp).2
    rw [Nat.floor_natCast] at hle
    have he : Nat.nth Nat.Prime (Nat.primeCounting' p) = p := Nat.nth_count hprime
    have hi : Nat.primeCounting' p ≤ n := by
      apply (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp
      rw [he]
      exact hle
    exact ⟨⟨Nat.primeCounting' p,by omega⟩,Finset.mem_univ _,he⟩
  · intro i hi
    simp [primeQ,one_div]

lemma nth_top : Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop


def primeAt (n : ℕ) : ℝ := Nat.nth Nat.Prime (n-1)

lemma prime_top : Tendsto primeAt atTop atTop := nth_top.comp (tendsto_sub_atTop_nat 1)

lemma prime_normalized :
    Tendsto (fun n : ℕ => (n:ℝ)*log (primeAt n)/primeAt n) atTop (𝓝 1) := by
  have h := PrimeBoundarySecondOrder.pi_normalized.comp prime_top
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hc : Nat.primeCounting (Nat.nth Nat.Prime (n-1)) = n := by
    change Nat.count Nat.Prime (Nat.nth Nat.Prime (n-1)+1)=n
    rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime,Nat.sub_add_cancel (by omega : 1 ≤ n)]
  change log (primeAt n) * QuantitativePrimeAbel.primeCount (primeAt n) / primeAt n = _
  simp only [QuantitativePrimeAbel.primeCount,primeAt,Nat.floor_natCast,hc]
  ring

lemma prime_log_ratio :
    Tendsto (fun n : ℕ => log (n:ℝ)/log (primeAt n)) atTop (𝓝 1) := by
  have hL := tendsto_log_atTop.comp prime_top
  have hs : Tendsto (fun n : ℕ => log (log (primeAt n))/log (primeAt n)) atTop (𝓝 0) :=
    (isLittleO_log_id_atTop.comp_tendsto hL).tendsto_div_nhds_zero
  have he : Tendsto (fun n : ℕ => log ((n:ℝ)*log (primeAt n)/primeAt n)/log (primeAt n)) atTop (𝓝 0) :=
    (prime_normalized.log one_ne_zero).div_atTop hL
  have h := ((tendsto_const_nhds (x := (1:ℝ)) (f := atTop)).sub hs).add he
  norm_num only [sub_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hn0 : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hp1 : (1:ℝ)<primeAt n := by unfold primeAt; exact_mod_cast (Nat.prime_nth_prime (n-1)).one_lt
  have hp0 := lt_trans zero_lt_one hp1
  have hLp := log_pos hp1
  rw [log_div (mul_ne_zero hn0.ne' hLp.ne') hp0.ne',log_mul hn0.ne' hLp.ne']
  field_simp [hLp.ne']; ring

lemma prime_log_difference :
    Tendsto (fun n : ℕ => log (primeAt n) - (log (n:ℝ)+log (log (n:ℝ)))) atTop (𝓝 0) := by
  have h := (prime_log_ratio.log one_ne_zero).neg.sub (prime_normalized.log one_ne_zero)
  simp only [log_one,neg_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hn0 : (1:ℝ)<n := by exact_mod_cast (by omega : 1<n)
  have hp1 : (1:ℝ)<primeAt n := by unfold primeAt; exact_mod_cast (Nat.prime_nth_prime (n-1)).one_lt
  have hnL := log_pos hn0
  have hpL := log_pos hp1
  rw [log_div hnL.ne' hpL.ne',log_div (mul_ne_zero (lt_trans zero_lt_one hn0).ne' hpL.ne') (lt_trans zero_lt_one hp1).ne',log_mul (lt_trans zero_lt_one hn0).ne' hpL.ne']
  ring

def mainTerm (n : ℕ) : ℝ := exp eulerMascheroniConstant * (log (n:ℝ)+log (log (n:ℝ)))

lemma E_limit : Tendsto (fun n : ℕ => E n-mainTerm n) atTop (𝓝 0) := by
  have h := (refined_mertens.comp prime_top).add (prime_log_difference.const_mul (exp eulerMascheroniConstant))
  simp only [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have he : E n = primeProduct (primeAt n) := by
    have he := product_eq (n-1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at he
  change primeProduct (primeAt n)-exp eulerMascheroniConstant*log (primeAt n)+
    exp eulerMascheroniConstant*(log (primeAt n)-(log (n:ℝ)+log (log (n:ℝ)))) = _
  rw [he,mainTerm]
  ring

end
end LagariasCumulative
