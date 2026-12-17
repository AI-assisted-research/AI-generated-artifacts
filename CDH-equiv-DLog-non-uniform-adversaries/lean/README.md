# CDH and discrete logarithms

This folder contains the Lean proof for *Discrete logarithms from Diffie–Hellman with four field elements of advice* (14 December 2026). Compare the [statement of Theorem 1](Papers/CDHDLog/Oracle.lean#L128) with [its proof](Local/FourConclusion.lean#L51) and the [numbered results in the PDF](#paper-to-lean).

**The forward reduction assumes the Riemann hypothesis (RH).** Given an exact computational Diffie–Hellman (CDH) oracle, one deterministic program recovers discrete logarithms in polynomial time with at most four field elements of advice and a quartic query bound. The unconditional reverse reduction uses exactly one discrete logarithm query and no advice. The paper lists RH among its proof inputs on p. 2. This build takes Mathlib's `RiemannHypothesis` as a premise and supplies no proof of RH.

## Reproduce the checks

Install [elan](https://lean-lang.org/install/) and [Git](https://git-scm.com/downloads). Open a terminal in the folder containing [lakefile.toml](lakefile.toml). The first run needs network access. [lean-toolchain](lean-toolchain) selects Lean 4.35.0 with Lake. [lake-manifest.json](lake-manifest.json) pins Mathlib and its dependencies.

```sh
lean --version
lake exe cache get
lake build
```

The cache command downloads precompiled dependencies to save time. The default target `MainResult` checks [FourConclusion.lean](Local/FourConclusion.lean) and its imports, **430 project modules** in total. Look for `Build completed successfully` or `All targets up-to-date`. Repeat `lake build` after edits. To check a fresh build, start with a copy of this folder without the generated `.lake/` directory and run the same commands. You need no PDF or custom script for the build.

### Check the statement and axioms

The Lean statement is `(RiemannHypothesis → Forward) ∧ Reverse`. The capital **T** in `CDHDLog.Theorem1` identifies the proposition. The lowercase **t** in `CDHDLog.theorem1` identifies its proof.

After a successful build, run

```sh
lake env lean Local/FourConclusion.lean
```

The file ends with [axiom reports](Local/FourConclusion.lean#L86). For `CDHDLog.theorem1` and `CDHDLog.nonuniform`, expect `[propext, Classical.choice, Quot.sound]`. A report containing `sorryAx` would indicate reliance on a placeholder. **Read the statement as well as the axiom report.** RH is an explicit hypothesis inside the proposition, so it does not appear in the axiom list.

To inspect the propositions behind the names after the build, run this in a POSIX shell from the same directory.

```sh
lake env lean --stdin <<'LEAN'
import FourConclusion
#print CDHDLog.Theorem1
#print CDHDLog.Forward
#print CDHDLog.Reverse
#print CDHDLog.FourElements
#check CDHDLog.four_on_cyclic
#check CDHDLog.nonuniform
#print CDHDLog.Circuits.Theorem10
#print axioms CDHDLog.theorem1
#print axioms CDHDLog.nonuniform
LEAN
```

Lean checks the formal statements. To assess their correspondence with the paper, compare the quantifiers, assumptions and cost measures below. The proof awaits independent review.

## Paper to Lean

Page numbers refer to the [identified manuscript](#source-hashes). Names in the table are relative to `CDHDLog`. A `def` returning `Prop` states a claim. The proof column links to a theorem or explains the limit of the formalization.

| PDF result | Lean statement | Proof and scope |
| --- | --- | --- |
| Theorem 1, p. 2, proof pp. 7–8 | [`Theorem1`](Papers/CDHDLog/Oracle.lean#L128) | [`theorem1`](Local/FourConclusion.lean#L51) combines [`forward`](Local/FourConclusion.lean#L48) under RH with unconditional [`Machine.reverse`](Papers/CDHDLog/Reverse.lean#L144). |
| Proposition 2, pp. 2–5 | [`Proposition2`](Papers/CDHDLog/Analytics.lean#L28) | [`proposition2`](Papers/CDHDLog/Abundance.lean#L90) proves the lower bound for distinct eligible squarefree integers under RH. |
| Lemma 3, pp. 2–3 | [`Lemma3`](Papers/CDHDLog/Analytics.lean#L54) | **Statement only.** The proof of Proposition 2 uses [`Strip.fixed_strip`](Papers/CDHDLog/Abundance.lean#L65) and [`proposition2_of_strip`](Papers/CDHDLog/SinglePrime.lean#L127). The full uniform estimate remains open here. |
| Corollary 4, p. 5 | [`Corollary4`](Papers/CDHDLog/Curves.lean#L92) | [`corollary4`](Local/FourConclusion.lean#L11) obtains a suitable quintic from the abundance premise using [`Spectrum.sparse`](Local/ThetaSpectrum.lean#L38). |
| Lemma 5, pp. 5–6 | [`Lemma5`](Papers/CDHDLog/Curves.lean#L97) | [`lemma5`](Papers/CDHDLog/Cover.lean#L86) bounds the exceptional points that fail to generate the group. |
| Lemma 6, p. 6 | [`ratio_bound`](Papers/CDHDLog/Ratio.lean#L13) | The statement and proof occur together. The bound counts ratios that support a progression in a given set. |
| Proposition 7, pp. 6–7 | [`Proposition7`](Papers/CDHDLog/Curves.lean#L103) | [`proposition7`](Local/FourConclusion.lean#L14) gives the [three coordinate conditions](Papers/CDHDLog/Curves.lean#L82) from abundance. |
| Corollary 8, p. 9 | [`Circuits.Corollary8`](Papers/CDHDLog/Circuits.lean#L109) | [`Circuits.corollary8`](Papers/CDHDLog/WireFamily.lean#L68) derives both exact oracle circuit reductions from `Forward` for efficient families. |
| Lemma 9, pp. 9–10 | [`Online.Lemma9`](Papers/CDHDLog/Amplification.lean#L76) | [`Online.lemma9`](Papers/CDHDLog/Budget.lean#L80) proves accuracy and a [polynomial operation count](Papers/CDHDLog/Amplification.lean#L61). **Partial cost coverage.** The count covers calls, sampled bits, comparisons and small-order enumeration. It leaves out a full running-time proof including validation and group arithmetic. |
| Theorem 10, p. 10 | [`Circuits.Theorem10`](Papers/CDHDLog/Circuits.lean#L157) | [`Circuits.theorem10`](Papers/CDHDLog/Consequences.lean#L14) derives the average-case equivalence and fixed-group result from `Forward` for canonical families. |

## How to check Theorem 1

1. **Quantifiers and advice (§§2, 5, 7).** In [`Forward`](Papers/CDHDLog/Oracle.lean#L116), the program, polynomial and query constant precede the prime p. The advice follows p and precedes every group, generator and challenge. [`four_on_cyclic`](Local/FourConclusion.lean#L36) makes this explicit for finite cyclic groups via [`Presentation.ofCyclic`](Papers/CDHDLog/PresentationAudit.lean#L34). Here [ℓ](Papers/CDHDLog/Curves.lean#L12) is ⌈log₂ p⌉. [`FourElements`](Local/FourElements.lean#L14) supplies exactly 4ℓ bits in [four little-endian words](Papers/CDHDLog/Advice.lean#L42), ordered a₃, a₂, a₁, a₀. Where the PDF permits an empty string for small primes, [`advised_all_primes`](Local/FourConclusion.lean#L23) uses four zero words and a fixed enumeration branch.
2. **Existence of advice (§§3–4).** [`Advised.available`](Local/FourElements.lean#L93) applies Proposition 2 to RH. The resulting [abundance bound](Papers/CDHDLog/Analytics.lean#L23) supplies the premise in Corollary 4 and Proposition 7. Check [`proposition7_of_inputs`](Papers/CDHDLog/Recovery.lean#L100), [`character_estimates`](Local/Elementary.lean#L172) and [`scale_transport`](Papers/CDHDLog/Scaling.lean#L35). The group law and multiplier list are mathematical witnesses. The machine receives only the four coefficients as advice.
3. **Online execution (§5).** Compare [the step function](Papers/CDHDLog/Oracle.lean#L55) with [the two success conditions](Papers/CDHDLog/Oracle.lean#L103). [`runAll_ok`](Papers/CDHDLog/RunAll.lean#L49) bounds the compiled algorithm by a polynomial clock and [`queryFactor × ℓ⁴`](Papers/CDHDLog/RunPublic.lean#L31). [`Advised.all_orders`](Local/FourElements.lean#L73) handles all primes with the same code. The reverse program [uses exactly one query](Papers/CDHDLog/Reverse.lean#L119).
4. **Offline selection (§7).** [`Selected`](Local/FourSearch.lean#L75) is equivalent to `FourElements`. Its finite search ranges over [p⁴ tuples](Local/FourSearch.lean#L14), which can take exponential time in ℓ. [`synthesis`](Local/FourConclusion.lean#L70) proves eventual success under RH. [`uniform_of_producer`](Local/FourConclusion.lean#L77) requires an additional efficient producer. This build supplies no such producer.
5. **Circuit consequences (§6).** [`nonuniform`](Local/FourConclusion.lean#L57) applies the two circuit implications using `forward rh`. Check [`Efficient`](Papers/CDHDLog/Circuits.lean#L82) for polynomially many distinct prime orders per parameter, [`Canonical`](Papers/CDHDLog/Circuits.lean#L112) for unique encodings and validation, and [`often`, `breaks` and `fixedGroup`](Papers/CDHDLog/Circuits.lean#L140) for the success quantifiers.

## Where the proof differs from the paper

The paper invokes Lenstra, Pila and Pomerance [6, Theorem 1.1] on p. 5. The main Lean proof only needs an upper bound on **missing eligible orders**. [`Spectrum.Sparse`](Local/QuinticExceptions.lean#L12) states this bound. [`corollary4_of_sparse`](Local/QuinticExceptions.lean#L42) compares it with the lower bound from Proposition 2 at X = p². More eligible integers exist than can be missing, so one gives the required order.

Follow [`odd_orders`](Papers/LenstraPilaPomerance/WeilExceptions.lean#L57), [`Normalized.realize`](Local/ThetaRealize.lean#L46) and [`Spectrum.sparse`](Local/ThetaSpectrum.lean#L38) to see how the proof constructs a squarefree quintic and counts its reduced pairs. The [Cantor group law](Papers/Cantor/QuinticLaw.lean#L62) is proved on these pairs. The stronger distribution statement in [Realization.lean](Papers/LenstraPilaPomerance/Realization.lean) remains a premise of the alternative [`theorem1_of_lpp`](Papers/CDHDLog/MachineProof.lean#L25). Neither that premise nor [`GeometricRealization`](Local/GeometricTransfer.lean#L15) occurs in the main theorem.

Other changes include the weaker analytic estimate for Proposition 2, an [elementary character bound](Local/Stepanov.lean#L106) in place of the cited Weil bound in §4.2, and [a larger public list of trial multipliers](Papers/CDHDLog/Candidates.lean#L16) in §5.2. The details below explain how the query count survives the larger list.

## Analytic and geometric inputs

[Abundance.lean](Papers/CDHDLog/Abundance.lean) proves `CDHDLog.proposition2 : Proposition2` as stated in [Analytics.lean](Papers/CDHDLog/Analytics.lean). The proof works under Mathlib’s RH assumption, using a fixed contour at Re s = 33/64, a positive Fourier weight and a shorter moment estimate. The stronger uniform estimate of Lemma 3 remains open here.

[Curves.lean](Papers/CDHDLog/Curves.lean) uses actual polynomial pairs (U,V) with the reduced-divisor conditions. `Cantor` specifies composition using a monic Bézout gcd and recursive reduction. `Jacobian f` requires a finite abelian group on those pairs whose addition agrees with this relation. [QuinticLaw.lean](Papers/Cantor/QuinticLaw.lean) proves `Divisor.jacobian` for every squarefree quintic over an odd prime field. No geometric Jacobian or law witness is assumed in this construction.

[CantorTotal.lean](Papers/Cantor/CantorTotal.lean) proves totality and finiteness. [QuinticRing.lean](Papers/Cantor/QuinticRing.lean) uses the coordinate ring y² = f(x). [PairIdeal.lean](Papers/Cantor/PairIdeal.lean) and [IdealNorm.lean](Papers/Cantor/IdealNorm.lean) represent a pair by the ideal generated by U and y−V and prove its product with its conjugate is generated by U. [IdealClass.lean](Papers/Cantor/IdealClass.lean), [IdealBar.lean](Papers/Cantor/IdealBar.lean), [PairReduction.lean](Papers/Cantor/PairReduction.lean), [Composition.lean](Papers/Cantor/Composition.lean), [IdealUnique.lean](Papers/Cantor/IdealUnique.lean) and [IdealComposition.lean](Papers/Cantor/IdealComposition.lean) prove that composition and reduction compute the unique reduced representative of the product. A nonzero y term forces norm degree at least five, exceeding the bound four for two reduced inputs. The group axioms then follow from ideal multiplication. The coordinating Codex agent suggested this argument. lean_formalizer implemented the law and ideal proof, with composition containment by lean_coder.

[ClassCoordinates.lean](Papers/Cantor/ClassCoordinates.lean) and [ClassOrders.lean](Local/ClassOrders.lean) by lean_coder identify this group with the ideal class group and prove `lpp_iff_classes`. The stronger distribution statement can thus be expressed using ordinary class numbers. It remains open in this development.

[Realization.lean](Papers/LenstraPilaPomerance/Realization.lean) proves Corollary 4 given realization and normalization. It proves the count exceeds p, derives cyclicity from squarefreeness, and rules out a root by doubling the class (X−x,0). [Geometry.lean](Papers/CDHDLog/Geometry.lean), [Generators.lean](Papers/CDHDLog/Generators.lean) and [Cover.lean](Papers/CDHDLog/Cover.lean) prove `lemma5` from the stated reduced-coordinate hypotheses. [Ratio.lean](Papers/CDHDLog/Ratio.lean) proves Lemma 6. [Selection.lean](Papers/CDHDLog/Selection.lean) and [Recovery.lean](Papers/CDHDLog/Recovery.lean) remove bad point classes, bound progressions and deduce Proposition 7 under the remaining inputs.

[AffineBase.lean](Papers/CDHDLog/AffineBase.lean), [AffineLaw.lean](Papers/CDHDLog/AffineLaw.lean) and [Substitution.lean](Papers/CDHDLog/Substitution.lean) transport the reduced-pair law under substitution. [Normalization.lean](Papers/CDHDLog/Normalization.lean) and [Scaling.lean](Papers/CDHDLog/Scaling.lean) prove `normalize_quintic` and `scale_transport`, including the group-law transport required by (7).

[Character.lean](Papers/LidlNiederreiter/Character.lean), [Greedy.lean](Papers/CDHDLog/Greedy.lean), [Quadratic.lean](Papers/CDHDLog/Quadratic.lean) and [Estimates.lean](Local/Estimates.lean) prove the character estimates conditional on the cited Weil bound. [Sparse.lean](Local/Sparse.lean), [Derivatives.lean](Local/Derivatives.lean), [Auxiliary.lean](Local/Auxiliary.lean) and [Stepanov.lean](Local/Stepanov.lean) give an independent elementary proof of a weaker character bound sufficient here. For a nonconstant squarefree polynomial of degree d, with 4d ≤ ⌊√p⌋ and ⌊√p⌋ ≥ 8, `Stepanov.bound` gives (2d + 6)√p. The proof constructs a nonzero auxiliary polynomial by linear dependence and counts root multiplicities. [Elementary.lean](Local/Elementary.lean) uses ⌈ℓ/2⌉ tests in the sieve and proves `character_estimates` unconditionally with the required 3ℓ√p bound. This argument differs from pp. 6–7.

## Algorithm and costs

[Advice.lean](Papers/CDHDLog/Advice.lean) encodes the four coefficients in exactly 4ℓ bits, with ℓ = ⌈log₂ p⌉. [Projection.lean](Papers/PohligHellman/Projection.lean) proves order discovery, projection, residue scanning, Chinese remainder reconstruction and recovery of the original exponent. [Implicit.lean](Papers/CDHDLog/Implicit.lean) proves the label arithmetic and a 2ℓ query bound for inversion. [Roots.lean](Papers/CDHDLog/Roots.lean) proves Euler testing, the public nonsquare search and a square-root computation using at most ℓ² + 10ℓ CDH calls on a square. Its binary correction maintains a residual and candidate root. It implements the digit test on p. 7 by multiplying by the positive correcting power instead of explicitly accumulating the discrete logarithm of the residual. Inverse labeling in `Implicit.root` expresses the mathematical meaning of the output wire.

[Oracle.lean](Papers/CDHDLog/Oracle.lean) specifies a single finite program and polynomial chosen before p, followed by advice chosen before the representation, generator and challenge. A presentation identifies a group with powers of its generator. The instructions can compare, copy, multiply and invert labels and make the designated oracle query. The machine has four bit stacks and two opaque group stacks. Each instruction costs one unit, including a reverse query that returns the binary exponent. [Reverse.lean](Papers/CDHDLog/Reverse.lean) proves `Machine.reverse` with exactly one query and at most 9ℓ + 8 transitions.

[PresentationAudit.lean](Papers/CDHDLog/PresentationAudit.lean) checks that the quantification over presentations covers every finite cyclic group and public generator of the stated order. `Forward.on_cyclic` first chooses the code, polynomial and query constant. For each prime it chooses one advice string, shared by every group, generator and exponent. The output is the canonical binary representative of the exponent, with zero represented by the empty list. The four bit stacks and two opaque group stacks implement a restricted deterministic machine. No instruction reads an exponent from a forward label.

The earlier [`recovery` theorem](Papers/CDHDLog/Recovery.lean#L132) assumes six inputs, including RH and `LPP`. Under those assumptions a positive constant b exists. For every sufficiently large prime p, the theorem supplies existence of a bit string σ, a group-law witness J for the polynomial parsed from σ, and a unique greedy list c. It proves that `recover` with these data returns x for every presentation and x. The full program tests for zero, then [handles nonzero inputs](Papers/CDHDLog/RunNonzero.lean#L22) by selecting a multiplier, forming a reduced pair, reconstructing the class and extracting its first polynomial’s constant term. Some steps use ordinary field values to express the meaning of hidden wires. The theorem does not give the running program access to those values.

Theorem 1 permits arbitrary offline advice selection. [MachineCode.lean](Papers/CDHDLog/MachineCode.lean), [Exhaustion.lean](Papers/CDHDLog/Exhaustion.lean) and [Eventual.lean](Papers/CDHDLog/Eventual.lean) extend an eventual program to all primes by enumeration. [Candidates.lean](Papers/CDHDLog/Candidates.lean) avoids computing the greedy list online by testing all 25ℓ outer candidates. The trial blocks alone use at most 175000ℓ⁴ queries under this variant.

### Public register computations

The routines below are explicit fragments on the machine’s four bit stacks. Their `BitEffect` statements preserve both group stacks and spend zero CDH calls.

* [Subtraction.lean](Papers/CDHDLog/Subtraction.lean), [ModStep.lean](Papers/CDHDLog/ModStep.lean), [Modulo.lean](Papers/CDHDLog/Modulo.lean) and [Decisions.lean](Papers/CDHDLog/Decisions.lean) implement subtraction with comparison, modular reduction, equality branching, modular negation and preparation of p−2. [DivStep.lean](Papers/CDHDLog/DivStep.lean) and [Quotient.lean](Papers/CDHDLog/Quotient.lean) add binary long division. `divide_ok` gives both remainder and quotient and `quotient_ok` drops the remainder.
* [ReadAdvice.lean](Papers/CDHDLog/ReadAdvice.lean), [ParseFields.lean](Papers/CDHDLog/ParseFields.lean) and [Prepare.lean](Papers/CDHDLog/Prepare.lean) prove `prepare_ok`. Starting with the order and the actual advice string, parsing takes at most 7400(ℓ+1)² transitions. This includes reduction of noncanonical fields modulo p.
* [Countdown.lean](Papers/CDHDLog/Countdown.lean), [TrialDivision.lean](Papers/CDHDLog/TrialDivision.lean) and [Primorial.lean](Papers/CDHDLog/Primorial.lean) prove a counter loop, a trial division test and the product of all primes through n. For n = ℓ⁴ the result is M. `primeInputs_ok` includes the cutoff computation and takes at most 40000(ℓ+1)² + 9300(ℓ⁴+1)⁵ transitions. [OrderMachine.lean](Papers/CDHDLog/OrderMachine.lean) computes the exact order N from M, the cutoff and a prepared generator frame by testing (M/q)·B.
* [OddWord.lean](Papers/CDHDLog/OddWord.lean) and [RootBits.lean](Papers/CDHDLog/RootBits.lean) generate the root instruction stream from p. [SquareFlag.lean](Papers/CDHDLog/SquareFlag.lean), [Nonsquare.lean](Papers/CDHDLog/Nonsquare.lean) and [RootParams.lean](Papers/CDHDLog/RootParams.lean) compute the first acceptable offset and its odd-part power. [PublicRoot.lean](Papers/CDHDLog/PublicRoot.lean), [RootBank.lean](Papers/CDHDLog/RootBank.lean), [RootPoint.lean](Papers/CDHDLog/RootPoint.lean), [GeneratorFrame.lean](Papers/CDHDLog/GeneratorFrame.lean) and [GeneratorInputs.lean](Papers/CDHDLog/GeneratorInputs.lean) compute the full public generator B, zero accumulator, prime cutoff and retained parameters. `prepareGenerator_ok` starts with M and the six parsed registers.
* [CRTValue.lean](Papers/CDHDLog/CRTValue.lean), [CRTSteps.lean](Papers/CDHDLog/CRTSteps.lean) and [CRT.lean](Papers/CDHDLog/CRT.lean) give a mixed-radix version of Chinese remainder reconstruction. For a new prime q coprime to the running product L, `crt_update` takes residues of d modulo q and L and returns the canonical residue modulo qL. It computes the inverse of L using Fermat’s theorem and accounts for every stack operation.

* [RawOutput.lean](Papers/CDHDLog/RawOutput.lean), [FinalValue.lean](Papers/CDHDLog/FinalValue.lean) and [Decode.lean](Papers/CDHDLog/Decode.lean) prove `decode_ok`. From the CRT result d, the order N, B, r and the public parameters, the program computes d·B, extracts U(0) and returns −U(0)/r as raw bits on stack 3.

### Loops with hidden inputs

[Framed.lean](Papers/CDHDLog/Framed.lean) allows unused older labels to remain below a specified visible stack. [FramedCountdown.lean](Papers/CDHDLog/FramedCountdown.lean) sums the exact per-iteration query budgets. The counters and all public arithmetic still use finite machine instructions.

* [TrialStream.lean](Papers/CDHDLog/TrialStream.lean), [TrialMultiplier.lean](Papers/CDHDLog/TrialMultiplier.lean), [TrialPass.lean](Papers/CDHDLog/TrialPass.lean), [TrialCounts.lean](Papers/CDHDLog/TrialCounts.lean) and [TrialSearch.lean](Papers/CDHDLog/TrialSearch.lean) implement both multiplier counters. The search generates the candidate list in reverse and overwrites the retained multiplier on every success. This gives exactly the first ascending match. `trialSearch_success` assumes the checked interface for one hidden trial, valid advice, a nonzero input and 25ℓ < p.
* [FactorFlag.lean](Papers/CDHDLog/FactorFlag.lean), [CRTKeep.lean](Papers/CDHDLog/CRTKeep.lean), [CRTBody.lean](Papers/CDHDLog/CRTBody.lean) and [CRTLoop.lean](Papers/CDHDLog/CRTLoop.lean) implement the prime-divisor loop. For a scan costing Q, the total is at most (2ℓ+1)Q since only prime divisors trigger a scan. [ResidueMachine.lean](Papers/CDHDLog/ResidueMachine.lean) supplies the scan and proves `crt_recovery`, with d < N and d·B equal to the hidden class.

[Clock.lean](Papers/CDHDLog/Clock.lean) supplies explicit polynomial clocks. [RunAll.lean](Papers/CDHDLog/RunAll.lean) and [MachineProof.lean](Papers/CDHDLog/MachineProof.lean) assemble the register operations, hidden arithmetic and control into the bounded program. The witnesses J and c certify the advice. Neither is passed to the machine.

## Circuit reductions in Section 6

[Circuits.lean](Papers/CDHDLog/Circuits.lean) describes Boolean circuits with NAND and oracle gates reading prior wires. The size charges gates, input and output arities, and output wiring. The public input is the concatenation of the order, generator and tag, each padded to a common width. It identifies the description uniquely. Group encodings and little-endian challenge residues use the same width. `Efficient` bounds this width and the number of distinct orders polynomially, and requires polynomial-size ordinary circuits for multiplication, inversion and equality. At each parameter the reduction circuit is fixed before sampling the description or challenge.

The two results have the following types in namespace `CDHDLog.Circuits`.

```lean
def Corollary8 : Prop :=
  Forward → ∀ F, Efficient F → LogFromCDH F ∧ CDHFromLog F

def Theorem10 : Prop :=
  Forward → ∀ F, Canonical F →
    (∀ μ : ∀ n, Law (F n), breaks F μ cdhSuccess ↔ breaks F μ logSuccess) ∧ fixedGroup F
```

### Exact oracles

[WireFamily.lean](Papers/CDHDLog/WireFamily.lean) proves `Compiler.compiles` for every efficient family and `corollary8 : Corollary8` via [Bridge.lean](Papers/CDHDLog/Bridge.lean). This includes both directions on every valid encoding. Several encodings may represent the same group element. The forward compiler takes a program and clock, uses one advice word per order, and works for any exact CDH oracle on represented inputs. The reverse compiler takes any exact DLog oracle.

* [WireBank.lean](Papers/CDHDLog/WireBank.lean), [WireBits.lean](Papers/CDHDLog/WireBits.lean), [WireCalls.lean](Papers/CDHDLog/WireCalls.lean) and [WireWords.lean](Papers/CDHDLog/WireWords.lean) prove gate composition, subnetwork insertion and word operations. [WireCells.lean](Papers/CDHDLog/WireCells.lean) stores presence and value separately, so a zero bit can be distinguished from an empty stack even when the oracle returns a padded binary word.
* [WireFrame.lean](Papers/CDHDLog/WireFrame.lean), [WireStep.lean](Papers/CDHDLog/WireStep.lean), [WirePorts.lean](Papers/CDHDLog/WirePorts.lean), [WireControl.lean](Papers/CDHDLog/WireControl.lean) and [WireOperands.lean](Papers/CDHDLog/WireOperands.lean) prove transition simulation and cost. [WireLoop.lean](Papers/CDHDLog/WireLoop.lean) materializes two extra stack slots per simulated transition and accounts for every instruction branch. [WireInput.lean](Papers/CDHDLog/WireInput.lean) selects bits by the public order. Only a bounded prefix of any advice word is readable. [WireStart.lean](Papers/CDHDLog/WireStart.lean) and [WireCompile.lean](Papers/CDHDLog/WireCompile.lean) connect the simulation to the input and output layouts and every in-budget halting run. The total size is polynomial. The generic circuit can include gates from inactive branches, so its physical oracle-gate count can exceed the query count along a machine execution.
* [WireScalar.lean](Papers/CDHDLog/WireScalar.lean) and [WireSingle.lean](Papers/CDHDLog/WireSingle.lean) additionally prove `Compiler.Power.one_query` for the reverse direction, matching the single DLog gate in the proof on p. 9. The rest of the circuit is ordinary exponentiation. These compiler modules are by lean_formalizer, using lean_coder’s ordinary-net and block-selection proofs.

### Online amplification and average-case circuits

[Amplification.lean](Papers/CDHDLog/Amplification.lean), [Concentration.lean](Papers/CDHDLog/Concentration.lean), [Sampling.lean](Papers/CDHDLog/Sampling.lean), [FiniteTrials.lean](Papers/CDHDLog/FiniteTrials.lean) and [Budget.lean](Papers/CDHDLog/Budget.lean) prove `Online.lemma9`. This includes the stated trial count, fresh independent solver coins from a finite uniform space, bounded binary rejection, and error at most η for every prescribed pair. The concentration proof uses weights 3/4 and 4/3 and splits at δ = 2/3. Solvers passed to the online amplifier have already normalized failures to the identity. The polynomial bound counts solver calls, sampled bits and comparisons, or enumerated elements in the small-order branch.

`Canonical` adds unique encodings and efficient validation. A malformed answer fails the corresponding challenge test. The success probabilities average over independent uniform residues conditional on each description. `breaks` requires one ordinary polynomial-size family whose average success under the specified description law is at least the reciprocal of a positive polynomial at infinitely many parameters. `fixedGroup` fixes a description at every parameter, a solver family and a positive polynomially bounded denominator k. It asks for one ordinary polynomial-size family correct for **every** logarithm challenge at every parameter where the given solver’s CDH success is at least 1/k.

[Consequences.lean](Papers/CDHDLog/Consequences.lean) proves `theorem10 : Theorem10`. [Instantiate.lean](Papers/Nonuniform/Instantiate.lean) groups descriptions by prime order. [Transfer.lean](Papers/Nonuniform/Transfer.lean) retains the earlier conditional proof `theorem10_of_realizable` through the entire abstract `Nonuniform.CircuitModel`. The direct circuit proof bypasses that auxiliary premise. It uses [`Nonuniform.common_tape`](Papers/Nonuniform/Nonuniform.lean#L434) in each order bucket and lean_coder’s verified ordinary circuit constructions in [GroupFamily.lean](Papers/CDHDLog/GroupFamily.lean). [WireAverage.lean](Papers/CDHDLog/WireAverage.lean) by lean_formalizer proves that an all-input solver on every qualifying description suffices for arbitrary laws and for the fixed-group conclusion. At a parameter with CDH average at least 1/P it sets the qualifying threshold to 1/(2P). Pointwise, CDH success is at most this threshold plus the resulting DLog success. Averaging gives DLog success at least 1/(2P). The converse uses pointwise domination.

## Check the proof files

For a byte-for-byte comparison with this version, run the optional Python 3 check below from the project root. It covers the 430 Lean files and three build inputs. The README and generated files are excluded. Changing line endings changes the digest. A matching digest identifies the files, while the Lean build checks their proofs.

```sh
python3 - <<'PYTHON'
from hashlib import sha256
from pathlib import Path

sources = [p for d in ("Local", "Papers") for p in Path(d).rglob("*.lean")]
inputs = [Path(name) for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")]
digest = sha256()
for path in sorted(sources + inputs, key=lambda p: p.as_posix()):
    digest.update(path.as_posix().encode() + b"\0" + sha256(path.read_bytes()).digest())
print(len(sources), "Lean modules")
print(digest.hexdigest())
PYTHON
```

The output should match these two lines.

```text
430 Lean modules
5da822322fb57331fa5e927f470151bee5b6a49a7d618b2499ebb781202b63cf
```

## Source hashes

The manuscript is *Discrete logarithms from Diffie–Hellman with four field elements of advice* (14 December 2026). Compare the first hash with the output of `sha256sum cdh-dlog.pdf` on Linux or `shasum -a 256 cdh-dlog.pdf` on macOS. Run the command in the directory containing your copy of the PDF.

The table identifies the original inputs. The build uses the included copy of
[`Nonuniform.lean`](Papers/Nonuniform/Nonuniform.lean). The PDFs are references only.

| File | SHA-256 |
| --- | --- |
| `cdh-dlog.pdf` | `0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d` |
| `Nonuniform-Lean/Nonuniform.lean` | `4ac5ce4aa37620a632cdca3693b4be1e1276d7e1630f50d52d637747da37401a` |
| `HyperII.pdf` | `7b3c324be30901f6aea32087c9a8a842d175bba3fbce4c5926a5f7f71875fdd0` |
| `Number6.pdf` (Pierre Deligne, 1969) | `b96581ff47f1455f2bf6e98e302c37d20c0d17a1c210b0a5a0fc3e8ee472fef5` |
| `Howe-PrincipallyPolarizedOrdinary-1995.pdf` (Everett W. Howe, 1995) | `b367526968d96f42d7b7c79d342f92fc21aca6dd53e312e322b29070a1f8acfa` |
| `978-3-540-76878-4.pdf` (Henning Stichtenoth, 2009) | `fb8a41f7d9bff781de4a1408453711c54ddf71ceaee3bb95c985f6630defb548` |
| `BFb0058301.pdf` (William Messing) | `ecd73efeee73c3708c442f4b7095c66aed06601416c797da471dd19c45f7586a` |
| `BFb0090642.pdf` (*Surfaces algébriques*, LNM 868, including the contribution by Nicholas M. Katz) | `b81039badcca7e013fb27b22cf02dc219b4f72676d25b11fe52ff3d57571ca73` |

## Contributions

The original `Nonuniform` module supplies the voting and abstract nonuniform equivalence results. The new models, analytic and curve statements, Corollary 4 reduction, subgroup cover, implicit arithmetic, online amplification, combined recovery theorem, proof of Proposition 2, character estimates, public subtraction, modular reduction, advice parsing, prime enumeration, binary quotient, CRT loop, public generator preparation, trial counters and final decoding are by lean_formalizer. The coordinating Codex agent suggested the elementary alternative to the Weil estimate, the fixed-strip argument and the expanded candidate list. The new ratio, selection, generator-counting, reduced-pair uniqueness, reverse program, projection, advice, circuit-transfer, change-of-coordinates, machine implementation and integration proofs are by lean_coder. Both contributed to the offline checks.
