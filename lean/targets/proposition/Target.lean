import Mathlib

def wishpool_target_prop : Prop :=
  let supernorm := fun {size : ℕ} (partition : Nat.Partition size) =>
    (partition.parts.map (fun part => Nat.nth Nat.Prime (part - 1))).prod
  let perimeter := fun {size : ℕ} (partition : Nat.Partition size) =>
    if partition.parts.card = 0 then 1
    else partition.parts.toFinset.sup (fun part => part) + partition.parts.card - 1
  let cumulative := fun n : ℕ =>
    Finset.sum (Finset.range (n * n + 1)) (fun size =>
      Finset.sum Finset.univ (fun partition : Nat.Partition size =>
        if perimeter partition ≤ n then 1 / (supernorm partition : ℝ) else 0))
  Filter.Tendsto
    (fun n : ℕ =>
      cumulative n -
        Real.exp Real.eulerMascheroniConstant *
          (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ))))
    Filter.atTop (nhds (0 : ℝ))
