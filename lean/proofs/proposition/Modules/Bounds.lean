import Parts
open scoped BigOperators
namespace LagariasCumulative
noncomputable section

def E (m : ℕ) : ℝ := ∏ i : Fin m, (1-primeQ i.val)⁻¹

lemma E_nonneg (m : ℕ) : 0 ≤ E m :=
  Finset.prod_nonneg fun i _ => inv_nonneg.mpr (sub_nonneg.mpr (q_lt_one i.val).le)

lemma value_nonneg (p : Σ sz : ℕ, Nat.Partition sz) : 0 ≤ value p := by
  unfold value
  positivity

lemma W_upper (n : ℕ) : W n ≤ E n := by
  classical
  let choices : (Σ sz : ℕ, Nat.Partition sz) → Fin n → ℕ :=
    fun p i => p.2.parts.count (i.val+1)
  have hrec : ∀ p ∈ validPartitions n, encode (choices p) = p := by
    intro p hp
    obtain ⟨a,ha⟩ := reconstruct_partition p hp
    have hh : choices p = a := by
      funext i
      rw [← ha]
      exact parts_count a i
    rw [hh,ha]
  rw [W_eq]
  calc
    _ = ∑ a ∈ (validPartitions n).image choices, ∏ i : Fin n, primeQ i.val ^ a i := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro p hp
        rw [← encode_value,hrec p hp]
      · intro p hp q hq h
        rw [← hrec p hp,← hrec q hq,h]
    _ ≤ E n := (vector_hasSum n).summable.sum_le_tsum _ (fun a _ => Finset.prod_nonneg fun i _ => pow_nonneg (q_nonneg _) _) |>.trans_eq (vector_hasSum n).tsum_eq

def box (m b : ℕ) : Finset (Fin m → Fin (b+1)) :=
  Finset.univ.filter fun a => ∑ i, (a i).val ≤ b

lemma W_lower {m b n : ℕ} (hn : 1 ≤ n) (hm : m+b ≤ n) :
    ∑ a ∈ box m b, ∏ i : Fin m, primeQ i.val ^ (a i).val ≤ W n := by
  classical
  let f (a : Fin m → Fin (b+1)) := encode (fun i => (a i).val)
  have hinj : Function.Injective f := by
    intro a d h
    have he := encode_inj h
    funext i
    exact Fin.ext (congrFun he i)
  rw [W_eq]
  calc
    _ = ∑ p ∈ (box m b).image f, value p := by
      rw [Finset.sum_image hinj.injOn]
      apply Finset.sum_congr rfl
      intro a ha
      exact (encode_value (fun i => (a i).val)).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
        apply vector_mem _ (by omega) hn
        rw [parts_card]
        have hb := (Finset.mem_filter.mp ha).2
        omega
      · intro p _ _
        exact value_nonneg p

end
end LagariasCumulative
