import PairLab

-- The uniform order, its lower obstruction and the worst case.
#check PairLab.OrderInterval.bounds
#check PairLab.One.least
#check PairLab.One.universal_iff
#check PairLab.OrderInterval.obstruction
#check PairLab.OrderInterval.worst_case

-- The full upper bound using only Lean and Mathlib objects in the proposition.
#check PairLab.Direct.single_phase_105
#check PairLab.UpperBound.single_phase_105

-- Confirm the logical dependencies of the main results.
#print axioms PairLab.OrderInterval.bounds
#print axioms PairLab.One.least
#print axioms PairLab.OrderInterval.obstruction
#print axioms PairLab.Direct.single_phase_105
#print axioms PairLab.OrderInterval.worst_case
#print axioms PairLab.Fractions.embedding
