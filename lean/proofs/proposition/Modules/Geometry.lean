import Mathlib

open scoped BigOperators
open Filter Topology
namespace LagariasCumulative
noncomputable section

def primeQ (j : ℕ) : ℝ := (Nat.nth Nat.Prime j : ℝ)⁻¹

lemma q_nonneg (j : ℕ) : 0 ≤ primeQ j := by unfold primeQ; positivity
lemma q_lt_one (j : ℕ) : primeQ j < 1 := by
  unfold primeQ
  apply inv_lt_one_of_one_lt₀
  exact_mod_cast (Nat.prime_nth_prime j).one_lt

lemma vector_hasSum (n : ℕ) :
    HasSum (fun a : Fin n → ℕ => ∏ i : Fin n, primeQ i.val ^ a i)
      (∏ i : Fin n, (1-primeQ i.val)⁻¹) := by
  induction n with
  | zero =>
    have : Unique (Fin 0 → ℕ) := ⟨⟨fun i => i.elim0⟩,fun a => funext fun i => i.elim0⟩
    simp
  | succ n ih =>
    let e := Fin.snocEquiv (fun _ : Fin (n+1) => ℕ)
    have hlast := hasSum_geometric_of_lt_one (q_nonneg n) (q_lt_one n)
    have hs : Summable (fun a : ℕ × (Fin n → ℕ) => primeQ n ^ a.1 * ∏ i : Fin n, primeQ i.val ^ a.2 i) :=
      Summable.mul_of_nonneg (f := fun k : ℕ => primeQ n ^ k)
        (g := fun a : Fin n → ℕ => ∏ i : Fin n, primeQ i.val ^ a i) hlast.summable ih.summable
        (fun k => pow_nonneg (q_nonneg n) k)
        (fun a => Finset.prod_nonneg fun i _ => pow_nonneg (q_nonneg _) _)
    have hprod := hlast.mul ih hs
    rw [← e.hasSum_iff]
    convert hprod using 1
    · ext a
      change (∏ i : Fin (n+1), primeQ i.val ^ (e a) i) = _
      rw [Fin.prod_univ_castSucc]
      simp [e,Fin.snocEquiv,mul_comm]
    · rw [Fin.prod_univ_castSucc]
      simp [mul_comm]

end
end LagariasCumulative
