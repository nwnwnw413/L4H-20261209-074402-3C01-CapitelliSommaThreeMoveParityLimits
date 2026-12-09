-- trureturing-ref: dd8e12193bc8a89a26ed7afc7c7b418391651b17
import Target
import D5.S3.Combinatorics.Games.CapitelliSommaParityLimits

open Filter Topology
open scoped BigOperators
open D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence (winProb)
open D5.S3.Combinatorics.Games.CapitelliSommaParityLimits
  (parityLimits_and_rational_prefix signedPrefixMean)

private theorem winProb_bridge (S : Finset ℕ) (n : ℕ) :
    CapitelliSommaExactParity.winProb S n = winProb S n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [CapitelliSommaExactParity.winProb, winProb]
    simp only [CapitelliSommaExactParity.legalMoves,
      D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence.legalMoves]
    split_ifs with h
    · have hsum :
          (∑ s ∈ (S.filter fun s => 0 < s ∧ s ≤ n).attach,
            CapitelliSommaExactParity.winProb S (n - s.1)) =
          (∑ s ∈ (S.filter fun s => 0 < s ∧ s ≤ n).attach,
            winProb S (n - s.1)) := by
        apply Finset.sum_congr rfl
        intro s _
        apply ih
        have hs := (Finset.mem_filter.mp s.property).2
        omega
      rw [hsum]
    · rfl

private theorem signedPrefixMean_bridge (S : Finset ℕ) :
    CapitelliSommaExactParity.signedPrefixMean S = signedPrefixMean S := by
  unfold CapitelliSommaExactParity.signedPrefixMean signedPrefixMean
  simp only [D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence.b,
    winProb_bridge]

theorem wishpool_solution : wishpool_target_prop := by
  intro S _ hOdd hgcd
  simpa only [← winProb_bridge, ← signedPrefixMean_bridge] using
    (parityLimits_and_rational_prefix hOdd hgcd).1
