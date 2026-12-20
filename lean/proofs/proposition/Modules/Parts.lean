import Target
import Geometry
open scoped BigOperators
namespace LagariasCumulative
noncomputable section

def parts {m : ℕ} (a : Fin m → ℕ) : Multiset ℕ :=
  ∑ i : Fin m, Multiset.replicate (a i) (i.val+1)
def perimeter (s : Multiset ℕ) : ℕ :=
  if s.card = 0 then 1 else s.toFinset.sup id+s.card-1
def W (n : ℕ) : ℝ :=
  ∑ size ∈ Finset.range (n*n+1), ∑ p : Nat.Partition size,
    if perimeter p.parts ≤ n then 1 / ((p.parts.map fun x => Nat.nth Nat.Prime (x-1)).prod:ℝ) else 0

lemma parts_card {m : ℕ} (a : Fin m → ℕ) :
    (parts a).card = ∑ i, a i := by simp [parts,Multiset.card_sum]

lemma parts_count {m : ℕ} (a : Fin m → ℕ) (i : Fin m) :
    (parts a).count (i.val+1) = a i := by
  classical
  rw [parts]
  have he : ∀ S : Finset (Fin m), (∑ j ∈ S, Multiset.replicate (a j) (j.val+1)).count (i.val+1) = ∑ j ∈ S, (Multiset.replicate (a j) (j.val+1)).count (i.val+1) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih => simp [Finset.sum_insert hj,Multiset.count_add,ih]
  rw [he,Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Multiset.count_replicate]
    have hn : j.val ≠ i.val := fun h => hji (Fin.ext h)
    simp [hn]
  · simp

lemma parts_mem {m : ℕ} (a : Fin m → ℕ) {x : ℕ}
    (hx : x ∈ parts a) : 0 < x ∧ x ≤ m := by
  rw [parts,Multiset.mem_sum] at hx
  obtain ⟨i,hi,hx⟩ := hx
  have h := Multiset.eq_of_mem_replicate hx
  omega

lemma parts_reconstruct (m : ℕ) (s : Multiset ℕ)
    (hpos : ∀ x ∈ s, 0 < x) (hmax : ∀ x ∈ s, x ≤ m) :
    parts (fun i : Fin m => s.count (i.val+1)) = s := by
  classical
  apply Multiset.ext.mpr
  intro x
  by_cases hx : 0 < x ∧ x ≤ m
  · let i : Fin m := ⟨x-1,by omega⟩
    have hi : i.val+1=x := by dsimp [i]; omega
    rw [← hi,parts_count]
  · have hz : x ∉ parts (fun i : Fin m => s.count (i.val+1)) := fun hh => hx (parts_mem _ hh)
    have hn : x ∉ s := fun hh => hx ⟨hpos x hh,hmax x hh⟩
    rw [Multiset.count_eq_zero_of_notMem hz,Multiset.count_eq_zero_of_notMem hn]

def encode {m : ℕ} (a : Fin m → ℕ) : Σ sz : ℕ, Nat.Partition sz :=
  ⟨(parts a).sum, ⟨parts a,fun h => (parts_mem a h).1,rfl⟩⟩

lemma sigma_parts_ext (a b : Σ sz : ℕ, Nat.Partition sz)
    (h : a.2.parts=b.2.parts) : a=b := by
  obtain ⟨i,p⟩ := a
  obtain ⟨j,q⟩ := b
  have hij : i=j := by rw [← p.parts_sum,← q.parts_sum,h]
  subst j
  exact congrArg (Sigma.mk i) (Nat.Partition.ext h)

def validPartitions (n : ℕ) : Finset (Σ sz : ℕ, Nat.Partition sz) :=
  (Finset.range (n*n+1)).sigma fun sz =>
    Finset.univ.filter (fun p : Nat.Partition sz => perimeter p.parts ≤ n)

def value (p : Σ sz : ℕ, Nat.Partition sz) : ℝ :=
  1 / ((p.2.parts.map fun x => Nat.nth Nat.Prime (x-1)).prod : ℝ)

lemma W_eq (n : ℕ) : W n = ∑ p ∈ validPartitions n, value p := by
  unfold W validPartitions value
  simp only [← Finset.sum_filter]
  rw [Finset.sum_sigma']

lemma encode_inj {m : ℕ} : Function.Injective (@encode m) := by
  intro a b h
  have hh := congrArg (fun p : Σ sz : ℕ, Nat.Partition sz => p.2.parts) h
  funext i
  have he := congrArg (Multiset.count (i.val+1)) hh
  simpa [encode,parts_count] using he

lemma encode_value {m : ℕ} (a : Fin m → ℕ) :
    value (encode a) = ∏ i : Fin m, primeQ i.val ^ a i := by
  unfold value encode parts
  have hmap : ∀ S : Finset (Fin m), (∑ i ∈ S, Multiset.replicate (a i) (i.val+1)).map (fun x => Nat.nth Nat.Prime (x-1)) = ∑ i ∈ S, Multiset.replicate (a i) (Nat.nth Nat.Prime i.val) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih => simp [Finset.sum_insert hj,ih]
  rw [hmap]
  simp only [Multiset.prod_sum,Multiset.prod_replicate,
    Nat.cast_prod,Nat.cast_pow,one_div,← Finset.prod_inv_distrib,← inv_pow,primeQ]

lemma vector_mem {m n : ℕ} (a : Fin m → ℕ) (hm : m ≤ n) (hn : 1 ≤ n)
    (hl : (parts a).card ≤ n-m) : encode a ∈ validPartitions n := by
  have hmax : (parts a).toFinset.sup id ≤ m := by
    apply Finset.sup_le
    intro x hx
    exact (parts_mem a (Multiset.mem_toFinset.mp hx)).2
  have hs := Multiset.sum_le_card_nsmul (parts a) m (fun x hx => (parts_mem a hx).2)
  have hs' : (parts a).sum ≤ n*n := hs.trans (Nat.mul_le_mul (by omega) hm)
  simp [validPartitions,encode,perimeter]
  refine ⟨by omega,?_⟩
  split_ifs <;> omega

lemma reconstruct_partition {n : ℕ} (p : _) (hp : p ∈ validPartitions n) :
    ∃ a : Fin n → ℕ, encode a = p := by
  obtain ⟨sz,p⟩ := p
  simp [validPartitions] at hp
  have hmax : ∀ x ∈ p.parts, x ≤ n := by
    intro x hx
    have hcard : 0 < p.parts.card := by
      apply Multiset.card_pos.mpr
      intro he
      simp [he] at hx
    have hc : p.parts ≠ 0 := by intro he; simp [he] at hcard
    have hh := hp.2
    simp [perimeter,hc] at hh
    have hle : x ≤ p.parts.toFinset.sup id := Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hx)
    omega
  refine ⟨fun i => p.parts.count (i.val+1),?_⟩
  apply sigma_parts_ext
  exact parts_reconstruct n p.parts (fun x hx => p.parts_pos hx) hmax

end
end LagariasCumulative
