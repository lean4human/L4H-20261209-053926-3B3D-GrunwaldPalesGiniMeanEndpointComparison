-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.ArithSums.GiniMeanEndpointComparison

open scoped BigOperators
open D5.S3.ArithSums.GiniMeanEndpointComparison (giniMean lowTuple highTuple)

private theorem distinct_mean {n : ℕ} {r s : ℝ} (hrs : r ≠ s) (x : Fin n → ℝ) :
    boundedGiniMean r s x = giniMean r s x := by
  simp [boundedGiniMean, hrs, giniMean]

private theorem giniMean_continuousAt_pos {n : ℕ} [Nonempty (Fin n)] (r s : ℝ)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) : ContinuousAt (giniMean r s) x := by
  have sum_continuous (t : ℝ) :
      ContinuousAt (fun y : Fin n → ℝ => ∑ i, y i ^ t) x := by
    exact tendsto_finsetSum Finset.univ fun i _ =>
      ((continuousAt_apply i x).rpow_const (Or.inl (hx i).ne')).tendsto
  have sum_pos (t : ℝ) : 0 < ∑ i, x i ^ t :=
    Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hx i) t) Finset.univ_nonempty
  unfold giniMean
  exact ((sum_continuous r).div (sum_continuous s) (sum_pos s).ne').rpow_const
    (Or.inl (div_pos (sum_pos r) (sum_pos s)).ne')

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro proposed
  apply D5.S3.ArithSums.GiniMeanEndpointComparison.result
  intro n hn a b ha hab r s p q hrs hpq hsum hlo hhi x hx
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have upper_test :
      boundedGiniMean r s (boundedGiniOneUpper n a b) ≤
        boundedGiniMean p q (boundedGiniOneUpper n a b) := by
    rw [distinct_mean hrs, distinct_mean hpq]
    exact hlo
  have lower_test :
      boundedGiniMean r s (boundedGiniOneLower n a b) ≤
        boundedGiniMean p q (boundedGiniOneLower n a b) := by
    rw [distinct_mean hrs, distinct_mean hpq]
    exact hhi
  have open_comparison := (proposed n hn a b ha hab r s p q).mpr
    ⟨hsum, upper_test, lower_test⟩
  have hx_closure : x ∈ closure (Set.pi Set.univ (fun _ : Fin n => Set.Ioo a b)) := by
    rw [closure_pi_set]
    intro i _
    simpa only [closure_Ioo hab.ne] using hx i
  have hx_pos (i : Fin n) : 0 < x i := ha.trans_le (hx i).1
  refine ContinuousWithinAt.closure_le hx_closure
    (giniMean_continuousAt_pos r s hx_pos).continuousWithinAt
    (giniMean_continuousAt_pos p q hx_pos).continuousWithinAt ?_
  intro y hy
  simpa only [distinct_mean hrs, distinct_mean hpq]
    using open_comparison y (fun i => hy i (Set.mem_univ i))
