import PLBook.Disclosure
import PLBook.IMP.Paths

open Verso.Genre Manual

#doc (Manual) "Transitions and Infinite Paths" =>
%%%
tag := "ch05"
file := "chapter-05"
%%%

[Session 2, §2.4](chapter-02/index.html#ch02-s4) showed that $`\Omega`, the loop `while true do skip`, has no big-step execution tree. What would we see if we followed it one instruction at a time? The first guard test leaves the state alone and puts `skip` in front of the loop. Discard that `skip` and we are back where we started. Could a run from the same starting point also finish? [Session 3](chapter-03/index.html#ch03-s3) left that question open: its determinacy theorem compares two runs that finish.

In a *small-step operational semantics*, each rule describes one step that a command can take in a given state. In this session we derive a single step from the rules, join steps into a path, and recognize termination by the command at its endpoint. We then prove that every unfinished IMP command has exactly one next step. Finally we describe the entire run of $`\Omega` by giving its configuration at every natural-number index.

# The step relation
%%%
tag := "ch05-s1"
%%%

*Definition 5.1 (The step relation).* A *configuration* $`\langle c,\sigma\rangle` consists of a residual command $`c` (the work still to do) and the current state $`\sigma`. Write $`p\to q` for one *step* (or transition) from configuration $`p` to configuration $`q`. We call $`q` a *successor* of $`p`. Assignment evaluates its right-hand side in the current state and steps to skip with the updated state.

$$`\frac{}{\langle x:=e,\sigma\rangle\to\langle\mathsf{skip},\sigma[x\mapsto\mathrm{eval}(e,\sigma)]\rangle}`

A sequence with skip on the left steps to its right command. A step of its left command lifts through the sequence, carrying the resulting state with it.

$$`\frac{}{\langle \mathsf{skip};d,\sigma\rangle\to\langle d,\sigma\rangle}
\qquad\frac{\langle c,\sigma\rangle\to\langle c',\sigma'\rangle}{\langle c;d,\sigma\rangle\to\langle c';d,\sigma'\rangle}`

For $`I=\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d`, let $`k` be the branch selected by $`B(b,\sigma)` as in Session 2, Definition 2.1. For $`W=\mathsf{while}\ b\ \mathsf{do}\ c`, a false guard exits and a true guard exposes the body.

$$`\frac{}{\langle I,\sigma\rangle\to\langle k,\sigma\rangle}\qquad
\frac{B(b,\sigma)=\mathsf{false}}{\langle W,\sigma\rangle\to\langle\mathsf{skip},\sigma\rangle}\qquad
\frac{B(b,\sigma)=\mathsf{true}}{\langle W,\sigma\rangle\to\langle c;W,\sigma\rangle}`

Skip itself has no outgoing step. We refer to the six rules as the small-step assignment rule, the skip-discarding rule, the lifting rule, and the small-step conditional, loop exit and loop iteration rules.

Read the lifting rule from the premise above the line to the conclusion below it. Suppose $`a` is `x := 1`, $`c` is `y := x`, and $`d` is `z := 0`. Write $`\tau=\sigma[x\mapsto1]`. To find the first step of $`(a;c);d`, follow its left children down to $`a`. Now read the tree from the assignment axiom down to the whole command:

$$`\frac{\frac{\frac{}{\langle a,\sigma\rangle\to\langle\mathsf{skip},\tau\rangle}}{\langle a;c,\sigma\rangle\to\langle\mathsf{skip};c,\tau\rangle}}{\langle(a;c);d,\sigma\rangle\to\langle(\mathsf{skip};c);d,\tau\rangle}`

The assignment and two applications of lifting justify one step of the whole command. The next step must discard the inner skip and lift that step through the outer sequence: skip cannot step, so lifting inside `skip; c` is impossible. Neither derivation inspects $`d`.

# Finite paths and termination
%%%
tag := "ch05-s2"
%%%

*Example 5.2.* Let $`a` abbreviate `x := 2`, $`d` abbreviate `y := x`, with $`x \neq y`, and put $`\sigma_1 = \sigma\left\lbrack {x\mapsto 2} \right\rbrack`, $`\sigma' = \sigma_1\left\lbrack {y\mapsto 2} \right\rbrack`. The complete path is

$$`\left\langle {a\ \text{;}\ d,\sigma} \right\rangle\rightarrow\left\langle {\mathsf{skip}\text{;}\ d,\sigma_1} \right\rangle\rightarrow\left\langle {d,\sigma_1} \right\rangle\rightarrow\left\langle {\mathsf{skip},\sigma'} \right\rangle.`

The first edge lifts the assignment step of $`a`. The second discards skip without changing the state. The third executes $`d`, which reads 2 from $`x`. The big-step tree for the same command has two assignment leaves and one sequence root.

Each arrow in the example is an *edge* of the path. We can describe a finite path either by its construction or by counting its edges. The following rules define $`p\to^*q`: stay at $`p`, or take a first step and follow a finite path from its successor.

$$`\frac{}{p\to^*p}\qquad\frac{p\to r\quad r\to^*q}{p\to^*q}`

Write $`p\to^n q` when there are configurations $`p_0,\ldots,p_n` with $`p_0=p`, $`p_n=q` and $`p_i\to p_{i+1}` for every $`0\le i<n`. Thus $`n` counts edges and the list contains $`n+1` configurations.

*Lemma 5.3 (Length of a finite path).* For all configurations $`p,q`, $`p\to^*q\iff\exists n\in\mathbb N,\ p\to^n q`.

*Proof.* The two directions use different induction hypotheses.

1. Given a derivation $`D:p\to^*q`, prove $`\exists n,\ p\to^n q` by induction on $`D`. The zero-step rule gives the one-entry list $`p` of length zero in edges. For the other rule the tail hypothesis supplies a list from $`r` to $`q` with $`j` edges. Prepending $`p\to r` gives $`j+1` edges.
2. Given a length, induct on $`n` with property $`\forall p,q,\ p\to^n q\Rightarrow p\to^*q`. At zero the endpoints agree, so use the zero-step rule. At $`j+1` remove $`p\to r`. The hypothesis quantifies over the starting point precisely so that we can apply it at $`r`. It gives $`r\to^*q` from the remaining $`j` edges. Reattach the first step with the second rule. $`\square`

*Definition 5.4 (Termination).* Command $`c` terminates from $`\sigma` with result $`\sigma'` when $`\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`. Example 5.2 reaches skip after three steps. Stopping after two would give a finite path, but its residual command $`d` still has work to do.

The zero-step rule makes $`\to^*` reflexive. Joining paths at a common configuration makes it transitive and adds their lengths. For example, `if true then (x := 2; y := x) else skip` selects its then branch in one step. At that point both the command and the state match the start of Example 5.2. Joining the paths gives four edges and five configurations. Cutting after the second edge instead leaves $`\langle\mathsf{skip};d,\sigma_1\rangle` at the cut.

# Progress and determinacy of a step
%%%
tag := "ch05-progress"
%%%

A configuration is *irreducible* if it has no successor. It is *stuck* if it is irreducible and its command is not skip. Can an unfinished IMP command get stuck?

*Lemma 5.5 (Progress of commands).* For every command and state, either the command is skip or the configuration can step. In particular, a non-skip command always has a successor.

*Proof.* Only lifting requires a premise about a step, and that premise concerns the left child. Use structural induction on the command with the property

$$`P(c)\coloneqq\forall \sigma,\quad c=\mathsf{skip}\ \lor\ \exists d,\sigma',\ \langle c,\sigma\rangle\to\langle d,\sigma'\rangle.`

1. Suppose $`c=c_1;c_2` and fix $`\sigma`. Since $`c_1;c_2\neq\mathsf{skip}`, we must show the second alternative: $`\exists d,\sigma',\ \langle c_1;c_2,\sigma\rangle\to\langle d,\sigma'\rangle`. The two child hypotheses are $`P(c_1)` and $`P(c_2)`. Use $`P(c_1)` at $`\sigma`.
2. If $`c_1=\mathsf{skip}`, the skip-discarding rule gives $`\langle\mathsf{skip};c_2,\sigma\rangle\to\langle c_2,\sigma\rangle`. Take $`c_2,\sigma` as the witnesses.
3. Otherwise $`P(c_1)` at $`\sigma` supplies $`c_1',\sigma'` with $`\langle c_1,\sigma\rangle\to\langle c_1',\sigma'\rangle`. The lifting rule gives $`\langle c_1;c_2,\sigma\rangle\to\langle c_1';c_2,\sigma'\rangle`. Take $`c_1';c_2,\sigma'` as the witnesses. Neither case requires a step of $`c_2`.

For skip the equality in the first alternative holds. An assignment can step by the first rule. For a conditional, the single rule steps to the selected branch. For a loop, evaluation of the guard gives either the exit step or the step exposing the body. This completes the cases. $`\square`

*Lemma 5.6 (Determinacy of a step).* If $`p\to q` and $`p\to r`, then $`q=r`.

*Proof.* Induct on the command in $`p`, allowing any starting state and any two successors. Skip has no step to compare. For an assignment both steps use the same update. For a conditional the guard selects the same branch, and for a loop the same Boolean value forces either exit or iteration. In a sequence with left operand skip, there is no left step to lift, so both steps discard skip and reach the right operand in the original state. If the left operand is any other command, the discard rule does not apply, so both steps must lift. Apply the induction hypothesis to their premises: the two steps of the left operand give the same residual command and state. Appending the unchanged right operand gives equal successors of the sequence. $`\square`

Progress supplies a successor for every non-skip command. Lemma 5.6 makes that successor unique. [Theorem 3.2](chapter-03/index.html#ch03-s2) instead compares final states: it applies only when we have two completed executions.

# Infinite paths
%%%
tag := "ch05-s3"
%%%

An *infinite path* from $`p` is witnessed by a function $`f` from natural numbers to configurations with $`f(0)=p` and $`f(i)\to f(i+1)` for every $`i`. A configuration *diverges* when an infinite path starts there.

*Example 5.7 (An infinite path indexed by the natural numbers).* Fix any state $`\sigma` and let $`\Omega` be `while true do skip`. Session 2 proved that this loop has no big-step tree. We can now follow its run. Put $`p=\langle \Omega,\sigma\rangle` and $`p'=\langle\mathsf{skip};\Omega,\sigma\rangle`. The small-step loop iteration rule gives $`p\to p'`. The skip-discarding rule gives $`p'\to p`. Set $`f(2i)=p` and $`f(2i+1)=p'`. At an even index the required edge is $`p\to p'`; at an odd index the next index is $`2(i+1)`, giving $`p'\to p`. Thus the function supplies every required edge, starting at $`p`. By Lemma 5.6 each step from $`p` or $`p'` is forced, so every run from $`p` stays within this pair. Neither residual command is skip, so no run from $`p` terminates.

Look at the set $`\{p,p'\}` of configurations visited by this function. Each member can step to a member of the set. The same holds for the range of any infinite path $`f`: at $`f(i)` take the step to $`f(i+1)`. The successor may even be the same configuration.

This observation gives a proof method called *coinduction*. To show that a configuration belongs to the greatest predicate $`X` under inclusion satisfying $`X(r)\iff\exists q,\ r\to q\land X(q)`, exhibit a set containing it in which each member has a successor in the set. To see why this works, take the union $`U` of all such sets. Each member of $`U` belongs to one of the sets and therefore has a successor in $`U`. Conversely, if $`r` has a successor in $`U`, adjoining $`r` preserves the property, so $`r` already belongs to $`U`. This proves the equation for $`U`. Every solution is one of the sets in the union, so $`U` is greatest.

A run can also be infinite without repeating a configuration. In `while true do x := x + 1`, start with $`\sigma(x)=0`. Each return to the loop has a larger value of $`x`.

# Exercises
%%%
tag := "ch05-s4"
number := false
%%%

*5.1.* How many steps does `if true then skip else x := 1` take to terminate? Compare with skip using our definition of termination.

*5.2.* Show that a positive-length path starting at $`\left\langle {\mathsf{skip},\sigma} \right\rangle` is impossible. Decide whether the finite-path relation $`\to^*` nevertheless relates that configuration to itself.

*5.3.* For the always-incrementing loop starting at $`\sigma(x)=0`, write its configuration at times $`3i`, $`3i + 1`, and $`3i + 2` to construct an infinite path.

*5.4.* Derive the second step of $`(a;c);d` from §5.1. Give the premise and conclusion of lifting. How many times do you apply a rule in this derivation, and how many steps of the whole command does it justify?

*5.5.* Call the four configurations in Example 5.2 $`p_0,p_1,p_2,p_3`. Construct a derivation of $`p_0\to^*p_3` from the three edges. Follow the forward proof of Lemma 5.3 back up from its zero-step case. Which lengths does it produce?

*5.6.* Suppose two steps start at $`\langle c;d,\sigma\rangle`. Can one discard skip while the other lifts? Use your answer and determinacy for $`c` to prove that both successors agree.

*Further problem.* Extend the command syntax with `abort`, a command with no outgoing step, keeping skip as the sole successful result. Starting from `(x := 1); abort`, exhibit a maximal finite path. Which lemma in this chapter fails? Can one conclude that an execution is infinite merely because it cannot reach skip?

::::proofExercise
Prove progress for $`c_1;c_2`. What successor can you exhibit if $`c_1` is skip? What if $`c_1` can take a step?

:::disclosure
Hint

Apply the progress hypothesis to the left operand at the given state.
:::

:::disclosure
Premises

Either $`c_1=\mathsf{skip}`, or $`\langle c_1,\sigma\rangle\to\langle d,\tau\rangle` for some $`d,\tau`.
:::

:::disclosure
Conclusion

In the first case discard skip to reach $`\langle c_2,\sigma\rangle`. In the second lift the premise to reach $`\langle d;c_2,\tau\rangle`. Each case gives a successor of the whole sequence.
:::

:::disclosure
Proof outline

Use structural induction on the command with the property $`P(c)` from Lemma 5.5. Fix the input state $`\sigma` for the sequence. Applying $`P(c_1)` at $`\sigma` gives exactly the two cases above. In each case the rule already supplies a successor, so the proof needs only the left induction hypothesis.
:::
::::

# Reading for the Seminar
%%%
tag := "ch05-s5"
number := false
%%%

*Definitions · 10 minutes.* Mark the command, state, and one-step arrow on the three-step sequence in §5.2.

*Joint proof · 30 minutes.* Prove the sequence case of progress, then construct the infinite path in §5.4. Have participants state the domain of the witness function and justify every even and odd edge.

*Proof review · 20 minutes.* Try the construction on the incrementing loop. Use progress to explain why a stuck configuration and an infinite path would represent distinct phenomena in an extended language.

*Facilitator’s hint.* After one true loop step the residual command is a sequence. Consult the leftmost command before choosing the next rule.

# Solutions and Further Reading
%%%
tag := "ch05-s6"
number := false
%%%

*5.1.* The conditional takes one step to $`\left\langle {\mathsf{skip},\sigma} \right\rangle`, while skip already terminates by a zero-length path. Both have final state $`\sigma`.

*5.2.* A positive-length path has a first edge. No conclusion of Definition 5.1 starts with skip. The zero-edge path still proves reflexivity.

*5.3.* Define $`\sigma_i` by $`\sigma_i(x) = i` and let it agree with the initial state elsewhere. With body $`a` and loop $`W`, the three configurations are $`\left\langle {W,\sigma_i} \right\rangle`, $`\left\langle {a\ \text{;}\ W,\sigma_i} \right\rangle`, and $`\left\langle {\mathsf{skip}\text{;}\ W,\sigma_{i + 1}} \right\rangle`. Discarding skip returns to $`\left\langle {W,\sigma_{i + 1}} \right\rangle`. These edges justify the witness at every index.

*5.4.* The skip-discarding axiom gives $`\langle\mathsf{skip};c,\tau\rangle\to\langle c,\tau\rangle`. Put this above the lifting line. Below it write $`\langle(\mathsf{skip};c);d,\tau\rangle\to\langle c;d,\tau\rangle`. These two rule applications justify one step of the whole command. The state stays $`\tau`.

*5.5.* Start with $`p_3\to^*p_3` by the zero-step rule. Prepend the edges starting at $`p_2`, $`p_1` and $`p_0` in that order. Lemma 5.3 starts with length zero for the tail at $`p_3` and adds one at each application of the step rule, yielding lengths 1, 2 and finally 3.

*5.6.* Discarding requires $`c=\mathsf{skip}`, while lifting requires a step of $`c`. No step starts at skip, so the two rules cannot compete. If both discard, each reaches $`\langle d,\sigma\rangle`. If both lift, the hypothesis identifies the two left residuals and their states. Both conclusions attach the same suffix $`d`, so the whole configurations agree.

*Further problem.* At an arbitrary initial state `σ`, the first edge lifts the assignment step and reaches `⟨skip; abort, σ[x ↦ 1]⟩`. The next edge discards the leading skip, reaching `⟨abort, σ[x ↦ 1]⟩`. This path is maximal, meaning that no further edge can extend it. In particular its last state is well defined, but the residual command is different from the designated successful final command. Recording only the last state of any maximal finite path would mistake this outcome for successful return.

The progress lemma fails already at `⟨abort,σ⟩`, which is neither at skip nor able to step. There is no infinite path from the displayed starting configuration: the first two edges are forced and a third is impossible. Thus failure to reach skip is compatible with a finite stuck execution in the extended transition system. One alternative design makes abort a designated exceptional outcome. That design would require separate definitions of successful and exceptional termination and a corresponding reformulation of progress.


*Further reading · Termination and divergence.* By [Lemma 5.6](chapter-05/index.html#ch05-progress), each IMP configuration has at most one successor.

For deterministic IMP we can strengthen the connection between the two observations. Suppose there is no finite path from a given configuration to skip. Its command cannot be skip, since a path of length zero would suffice. Progress supplies its next configuration. A finite path to skip from the successor would extend backwards across the chosen edge to give one from the initial configuration. Hence the same absence property holds at the successor. Iterating this argument defines the configuration at each natural index. Uniqueness of the successor makes the resulting infinite sequence independent of any selection among alternatives.

In the other direction assume an infinite sequence and a finite path to skip start at the same configuration. An induction on the finite length shows that both executions agree at every position up to its endpoint: the starts agree, and determinacy identifies their next configurations. The infinite sequence would consequently have to take a step from skip at the next index, contrary to the rules. This particular exclusion uses determinacy. In a nondeterministic language, the existence of an infinite path can coexist with a different, terminating execution from the same input.

The two-step cycle of Example 5.7 also shows why equal endpoints do not tell us the length of a path. Both the zero-step path and a path with two edges go from $`p` to $`p`. To require a nonempty path, ask for a first edge. Some semantics unfold a loop to a conditional before testing its guard. That convention changes the edge count; the calculations here use Definition 5.1.

See Reynolds, §6.2, for a comparison of transition rules. [Reynolds, chapter 6](https://www.cs.cmu.edu/~jcr/tpl-toc.html)

# Sources and Formalization
%%%
tag := "ch05-notes"
number := false
%%%

The six transition rules and progress statement are from Leroy’s IMP. In _Concrete Semantics_ a configuration has no successor exactly when its command is skip. [Source and proof references](imp-card/index.html#imp-sources) · [Concrete Semantics, §7.3](https://concrete-semantics.org/concrete-semantics.pdf)

* *Lemma 5.3.* Formulated in this book. Checked in Lean ([`finiteIffLength`](lean/Paths.html#finiteIffLength) · [IMP card references](imp-card/index.html#imp-sources)).
* *Lemma 5.5.* Source: Leroy’s IMP, progress for commands. Corresponds to CS Lemma 7.17. Checked in Lean ([`progress`](lean/Paths.html#progress) · [IMP card references](imp-card/index.html#imp-sources)).
* *Lemma 5.6.* Formulated in this book. Paper proof only ([§5.3](chapter-05/index.html#ch05-progress)).
* *Example 5.7.* Formulated in this book. Checked in Lean ([`skipLoopInfinite`](lean/Paths.html#skipLoopInfinite) · [IMP card references](imp-card/index.html#imp-sources)).
