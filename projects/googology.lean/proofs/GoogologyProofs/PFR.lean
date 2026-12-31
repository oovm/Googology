module
public import GoogologyProofs.PFR.SecondPathOrders
public import GoogologyProofs.PFR.PathPacking
public import GoogologyProofs.PFR.ForkPacking
public import GoogologyProofs.PFR.ForestWeight
public import GoogologyProofs.PFR.HeavySpine
public import GoogologyProofs.PFR.TernaryBlocks
public import GoogologyProofs.PFR.PeakDistances
public import GoogologyProofs.PFR.SevenShift
public import GoogologyProofs.PFR.RankedHits
public import GoogologyProofs.PFR.SharedFrontier
public import GoogologyProofs.PFR.RootSpacing

/-!
# Prime-Factor Feedback Rewriting

The box process, feedback bounds and the strict hyperoperation gap.
`Googology.PFR.finalWide` separates the two possible outcomes.
`Googology.PFR.roundCut` permits ordered low tails to be omitted for comparison.
`Googology.PFR.secondCut` bounds the actual second round at its last nonlinear action.
`Googology.PFR.firstTrigger` sharpens the crossing height to the full target.
`Googology.PFR.secondCriterion` reduces the middle branch to height seven.
`Googology.PFR.reducedFinal` gives an equivalent prefix test for the last round.
`Googology.PFR.secondRecords` forces a distinct prime of exponent one at every crossed height.
`Googology.PFR.secondIntervals` tests the middle branch in the original order.
`Googology.PFR.restPair` certifies the first feedback residues at 257 and 65537.
`Googology.PFR.secondChain` bounds each pair of consecutive crossed heights.
`Googology.PFR.actualSecondCut` recovers the linear tail length modulo 32 from its prefix.
`Googology.PFR.prefixBound` bounds the cofactor after removing any linear divisor.
`Googology.PFR.feedbackPrecision` determines the exact number of stable bits.
`Googology.PFR.sharpReadout` detects deleted factors congruent to one up to the optimal precision.
`Googology.PFR.actualNonlinearMass` weighs all factors without reordering the rewrite.
`Googology.PFR.terminalExists` locates a long linear block inside the second round.
`Googology.PFR.oddCriterion` characterizes odd outputs for arbitrary positive inputs.
`Googology.PFR.thirdNotPow` rules out every power of two as the third output.
`Googology.PFR.binaryFeedback` classifies all feedback inputs producing a power of two.
`Googology.PFR.returnTop` restricts the largest prime two rounds before a power of two.
`Googology.PFR.fourthBinaryIff` characterizes a binary fourth output from the second.
`Googology.PFR.binaryEarlyLoss` shows that a binary output certifies a prior strict loss.
`Googology.PFR.slopeCap` bounds the index of slopes supported on primes up to 257.
`Googology.PFR.returnFilter` gives five terminal congruences for the second output.
`Googology.PFR.supportLoss` proves a strict loss under the same support bound.
`Googology.PFR.fourthRefinedIff` splits the prefix of 257 by the origin of its last fives.
`Googology.PFR.fifthOffsets` restricts the next output modulo eighteen in the 257 case.
`Googology.PFR.pairedModels` constructs two inputs with the same exact terminal length and return.
`Googology.PFR.actualParent` ties the last linear block to the counter at its parent.
`Googology.PFR.fourthOriginIff` adds the four top-five rows and the first parent restriction.
`Googology.PFR.fourthThreeRowsIff` removes the first row under the explicit three-log estimate.
`Googology.PFR.actualWindow` reduces smoothness to a nonzero relative error at the last nonlinear hit.
`Googology.PFR.generatedLargePrime` applies the separation estimate to arbitrary generated inputs.
`Googology.PFR.secondLargePrime` gives a prime above 257 under the explicit smooth separation estimate.
`Googology.PFR.fourthNotBinary` excludes both fourth-round alternatives under the same estimate.
`Googology.PFR.supportTransfer` pulls a prime support bound back by six exponentials under VariableSeparation.
`Googology.PFR.orbitPrime` relates the prime threshold to the remaining height at the last eleven.
`Googology.PFR.allRoundsPrime` gives a prime above the first Graham term in each of the 64 outputs under the same estimate.
`Googology.PFR.initialWideEdge` forces a large predecessor edge or many distinct large factors under SparseSeparation.
`Googology.PFR.linearLink` characterizes the exceptional maximum using a pair of Fermat primes under VariableSeparation.
`Googology.PFR.roundsAlternatives` gives the three alternatives in all 64 rounds under both estimates.
`Googology.PFR.hitsIndependent` identifies the same predecessor closure for every initial counter.
`Googology.PFR.secondWinOrFork` yields a second-round win or a large fork under ClosureSeparation.
`Googology.PFR.orbitComposite` proves compositeness of the 64 outputs under VariableSeparation.
`Googology.PFR.orbitBranching` constrains sparse closures along the actual orbit under both estimates.
`Googology.PFR.deletionAlternative` bounds short graphs by the distinct valuations in each layer.
`Googology.PFR.splitOrSmall` forces a split with private targets for an oversized set of hits.
`Googology.PFR.secondRejoining` links both bounds to the second round under ClosureSeparation.
`Googology.PFR.firstDifference` computes the valuation of the difference of two subproducts.
`Googology.PFR.conePair` recovers a target order from two adjacent cuts.
`Googology.PFR.rootDistance` computes the exact difference order at the input.
`Googology.PFR.secondTransport` applies this construction to the second round under ClosureSeparation.
`Googology.PFR.translatedCenter` computes all translated orders from a maximizing subset.
`Googology.PFR.secondTernary` preserves every nonlargest ternary cut after translation by six.
`Googology.PFR.allSlotOrders` bounds the ternary order of every path loss.
`Googology.PFR.fullTernary` removes the exception at the largest ternary cut.
`Googology.PFR.secondPathOrders` collects the unconditional path bounds at the seed.
`Googology.PFR.consecutiveBudget` bounds adjacent weights by disjoint integer columns.
`Googology.PFR.squareMarginColumns` sharpens the quadratic margin by trimming prefixes.
`Googology.PFR.columnLength` converts a normalized weight excess to a length bound.
`Googology.PFR.privateForkChain` excludes two active rows after a split.
`Googology.PFR.privateForkBudget` bounds all eligible rows without a common denominator.
`Googology.PFR.forestFloorBounds` relates leaf weights to the number of distinct hits.
`Googology.PFR.forestRestSpine` transfers the leaf lower bound to one predecessor path.
`Googology.PFR.forestRestFringe` bounds the contribution of the final level.
`Googology.PFR.heavyShare` bounds the side forest along a specified prefix.
`Googology.PFR.heavyComplete` appends a real continuation to the prefix.
`Googology.PFR.heavyFringeBarrier` limits the remaining levels after the prefix.
`Googology.PFR.spanReduced` separates ternary blocks by a common divisor.
`Googology.PFR.spanTwoPeaks` counts high endpoints at distance two.
`Googology.PFR.spanNoExcess` reduces the count under local denominator bounds.
`Googology.PFR.peakCross` separates intervals even with empty interiors.
`Googology.PFR.peakWindow` turns ranked interval bounds into a quadratic length test.
`Googology.PFR.peakRoot` bounds the first prime for a successful window.
`Googology.PFR.sevenSeedBand` bounds the interval containing many actual hits.
`Googology.PFR.sevenSeedRich` controls the odd coefficient via its seven shift.
`Googology.PFR.cutCarry` preserves the reduced cuts along the selected chain.
`Googology.PFR.rankedSeed` bounds successive distinct hits given integer separation.
`Googology.PFR.rankedPrefix` localizes hits in a specified predecessor branch.
`Googology.PFR.rankSparseRoot` bounds the cofactor outside a sparse root closure.
`Googology.PFR.frontExponentPack` packs the private powers of all groups on one cut.
`Googology.PFR.frontTailBound` bounds the radical of an exponent remainder.
`Googology.PFR.frontSeedBand` localizes actual hits arising from that remainder.
`Googology.PFR.spacingList` bounds the distinct roots meeting a list of short relations.
`Googology.PFR.spacingOutside` excludes all descendants of roots from the earlier block.
`Googology.PFR.spacingTraceEscape` finds hits outside all specified predecessor layers.
`Googology.PFR.Question` states the open comparison with Graham's number.
-/
