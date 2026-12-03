import PLBook.Disclosure
import PLBook.IMP.Fold

open Verso.Genre Manual

#doc (Manual) "Expression Folds and Their Uniqueness" =>
%%%
tag := "ch04"
file := "chapter-04"
%%%

In a state with $`\sigma(x)=3`, the expression $`x+4` evaluates to seven. Its tree has three nodes: a variable, a literal and an addition. Both calculations work from the leaves up, with different operations at the same nodes.

We return from commands to the expression evaluator of [Session 1, §1.2](chapter-01/index.html#ch01-s2). Session 1 said that its four equations determine a unique function and left the general argument for this session. If we choose four different operations, how can we rule out a second function satisfying the same equations?

In this session we choose operations for each constructor and prove that they determine exactly one function on expression trees. We then use this result to describe evaluation as a fold and ask how folds with different result sets are related. Session 14 uses uniqueness to prove the expression compiler correct.

# Four operations on a set
%%%
tag := "ch04-s1"
%%%

Fix a state $`\sigma` with $`\sigma(x)=3`. To evaluate $`x+4`, interpret the variable by lookup, the literal by its integer, and the root by integer addition. The result is seven. At the root of $`x-4` use subtraction instead, giving minus one. This interpretation takes values in $`\mathbb Z`.

To count all nodes, including the binary nodes, give each leaf a node count of one and combine child counts $`i,j` by $`1+i+j` at either binary node. The same two trees now both have node count three. Here the result set is the natural numbers.

Write $`E` for the expressions of Session 1, Definition 1.1, and $`V` for the set of variable names (strings). Choose a set $`A` and four operations

$$`L:\mathbb Z\to A,\qquad V_A:V\to A,\qquad P,M:A\times A\to A.`

For evaluation at the fixed state, take $`A=\mathbb Z`. The literal operation is $`L(n)=n` and the variable operation is $`V_A(x)=\sigma(x)`. The binary operations are $`P(a,b)=a+b` and $`M(a,b)=a-b`. For node counting, take $`A=\mathbb N`, choose $`L(n)=V_A(x)=1` and set $`P(i,j)=M(i,j)=1+i+j`.

A *constructor equation* specifies the result of a function on trees whose root is one particular constructor. For $`h:E\to A` the four equations are

$$`\begin{aligned}
h(n)&=L(n) & h(x)&=V_A(x)\\
h(e_1+e_2)&=P(h(e_1),h(e_2)) & h(e_1-e_2)&=M(h(e_1),h(e_2)).
\end{aligned}`

The equations hold for every integer $`n`, name $`x` and pair of expressions $`e_1,e_2`. As in Definition 1.3, $`n` and $`x` on the left stand for the trees $`\operatorname{lit}(n)` and $`\operatorname{var}(x)`. On the right, $`L` takes the integer and $`V_A` takes the name. At a binary node, the chosen operation takes the results on the left and right children in that order. A function satisfying all four equations is called a *fold* for those operations.

The trees $`\operatorname{add}(\operatorname{lit}(1),\operatorname{lit}(2))` and $`\operatorname{lit}(3)` evaluate to three in every state, but their node counts are three and one. If we identified the two trees, node counting would have to give them the same result. We keep the syntax trees distinct and allow the four operations to have their own laws. For example, the fold equations hold for integer subtraction even though subtraction is neither associative nor commutative.

A fold can distinguish trees that evaluation gives the same value. Take the results to be finite words over the two letters `N` and `X`. Send every literal to the one-letter word `N`, every variable to `X`, and either binary node to the concatenation of its two child words in their given order. The trees $`\operatorname{add}(\operatorname{var}(x),\operatorname{lit}(7))` and $`\operatorname{add}(\operatorname{lit}(7),\operatorname{var}(x))` then give `XN` and `NX`, respectively. Integer addition gives the same value for both trees in every state.

Taking the length of a tree’s word counts its leaves. Each leaf contributes one letter, and concatenation adds the two lengths at a binary node. For example, the word `XN` has length two, while its tree has three nodes. The leaf-counting equations therefore use ordinary addition at both binary nodes. The extra one in the node-counting operations accounts for the binary node itself.

# Existence and uniqueness
%%%
tag := "ch04-s2"
%%%

*Theorem 4.1 (Existence and uniqueness of a fold).* For every set $`A` and choice of $`L,V_A,P,M` as in §4.1 there is exactly one function $`h:E\to A` satisfying all four constructor equations.

*Existence.* Define $`h` by structural recursion as in Session 1, §1.2. At a literal return $`L(n)`, at a variable return $`V_A(x)`, at an addition apply $`P` to the two child results, and at a subtraction apply $`M` to them. In both binary cases, the left child’s result is the first argument and the right child’s result is the second. Each recursive call has smaller tree height, so a result is defined for every finite tree. The four defining clauses give precisely the four equations.

For uniqueness, consider the tree for $`(x+1)+2`. The addition equation at its root uses the results at $`x+1` and $`2`. To compare the results of two functions at the root, compare them at these two immediate children. At the inner addition the same step uses agreement at $`x` and $`1`, which the leaf equations give directly. Structural induction supplies the two child equalities at every binary node.

*Uniqueness.* Fix another function $`g:E\to A` satisfying the equations. Use structural induction (Session 1, §1.1) with property $`Q(e)\coloneqq g(e)=h(e)`. At a literal both sides equal $`L(n)`. At a variable both equal $`V_A(x)`.

1. At $`e=e_1+e_2`, the induction hypotheses are $`Q(e_1):g(e_1)=h(e_1)` and $`Q(e_2):g(e_2)=h(e_2)`.
2. The constructor equation for $`g` gives $`g(e_1+e_2)=P(g(e_1),g(e_2))`.
3. Substitute the first hypothesis in the left argument of $`P` and the second in its right argument. The result is $`P(h(e_1),h(e_2))`.
4. The defining equation for $`h` identifies that result with $`h(e_1+e_2)`. This proves $`Q(e_1+e_2)`.

At $`e=e_1-e_2`, the same child hypotheses give $`g(e_1-e_2)=M(g(e_1),g(e_2))=M(h(e_1),h(e_2))=h(e_1-e_2)`. Equality at every input gives equality of functions. $`\square`

# Evaluation as a fold
%%%
tag := "ch04-s3"
%%%

Now allow the state to vary. Choose $`A=\Sigma\to\mathbb Z`, where $`\Sigma` is the set of states of Session 1, Definition 1.2. A literal produces the constant function at its integer. A variable produces the function taking $`\sigma` to $`\sigma(x)`. For two functions $`q,r`, their sum takes $`\sigma` to $`q(\sigma)+r(\sigma)` and their difference takes $`\sigma` to $`q(\sigma)-r(\sigma)`. The fold now takes a tree to a function. Applying the fold of `add(var(x),lit(4))` to a state with $`\sigma(x)=3` gives $`3+4=7`. By Definition 1.3, the function sending $`e` to $`(\sigma\mapsto\mathrm{eval}(e,\sigma))` satisfies all four equations. Theorem 4.1 identifies it with this fold on every tree.

This is compositionality for the expression language. Once we know the two functions denoted by the children of an addition node, their pointwise sum determines the meaning of the parent.

Equip a set $`A` with the four operations of §4.1. Integers and names give elements of $`A`; each binary operation combines two elements of $`A` into one. This is an *algebra* for the expression language. The trees themselves form an algebra when we use their constructors as operations. A map from the trees to $`A` is a *homomorphism* if it respects those operations: it maps each leaf to its specified element and each binary node to the result of combining the images of its children. These are exactly the four equations of §4.1. Theorem 4.1 says there is a unique such map to each algebra. This property makes the expression trees an *initial algebra*. The unique map is the fold, also called a catamorphism. The [S1 lecture](static/slides/s1/index.html#/15) gives the general statement.

Return to the fixed state of §4.1. There are now two routes from an expression to an integer. One can interpret the whole tree as a function and apply the resulting function to $`\sigma`. Alternatively, one can fold directly into the integers using lookup in $`\sigma`. To compare them, consider the map sending any function $`q` to $`q(\sigma)`. It preserves literal and variable interpretations by evaluation. Evaluating a pointwise sum at $`\sigma` gives $`q(\sigma)+r(\sigma)`, and evaluating a pointwise difference gives $`q(\sigma)-r(\sigma)`. Thus the first route satisfies the four equations for the second. Uniqueness identifies the two routes.

This argument also explains when a variable can be interpreted by a fixed integer. Such a choice is legitimate if the interpretation is meant for one specified state. Suppose instead that the required result is the meaning of the variable at every state. Two states assigning respectively two and five to the same name demand distinct results. A single integer cannot answer both queries. A function can retain this dependence while still letting addition operate on the meanings of immediate subexpressions.

Consider the tree for $`x+4` in a state with $`\sigma(x)=3`. With integers as results, the variable leaf gives $`3`, the literal leaf gives $`4`, and the root gives $`7`. Now take lists of stack instructions as results. The same leaves give $`[\mathsf{load}(x)]` and $`[\mathsf{push}(4)]`. At the root, concatenate the lists in order and append $`\mathsf{plus}`. The resulting code first copies $`3` from the state, pushes $`4`, then replaces the top two integers by their sum. The two folds have different result types. To compare them, [Session 14](chapter-14/index.html#ch14-s1) interprets the code as an operation on a stack and proves that it pushes the value of the expression onto any initial stack.

# Exercises
%%%
tag := "ch04-s4"
number := false
%%%

*4.1.* Give the operations for a fold that returns the set of variable names occurring in a tree.

*4.2.* Suppose $`A,B` each have four operations as in §4.1, and $`\varphi:A\to B` commutes with them. For instance, $`\varphi(P_A(a,b))=P_B(\varphi(a),\varphi(b))`, and similarly for the other three operations. Prove that composing the fold into $`A` with $`\varphi` gives the fold into $`B`.

*4.3.* If the expression set were enlarged by a cyclic object $`q=\operatorname{add}(q,q)`, show that the node-counting equations could have no solution on that enlarged set.

*Further problem.* Simultaneous folds. Let $`A` and $`B` be any two sets with four operations as in §4.1. Give operations on $`A\times B` so that folding once produces, at each tree, both of the original folds. Prove the result by uniqueness. Why does the same argument fail if the product's addition swaps its left and right children in its second coordinate?

::::proofExercise
At an addition node, use the two induction hypotheses to compare the results of two functions satisfying the same equations.

:::disclosure
Proof outline

Define one function by recursion on finite trees. For every competing function, prove pointwise equality by structural induction.
:::
::::

# Reading for the Seminar
%%%
tag := "ch04-s5"
number := false
%%%

*Definitions · 10 minutes.* Begin with the expression tree for x + 4 in Session 1. Assign each leaf its value in a fixed state, then assign each leaf size one. Evaluate the same tree in the two interpretations. Write the types of the four operations in each.

*Joint proof · 30 minutes.* Prove existence by constructing a fold into an arbitrary set with four operations. Write the same four equations for a second function. Use them to prove that the two functions agree on every tree.

*Proof review · 20 minutes.* At the addition node compare any competing function with the fold. Use the two child equalities to justify the root equality. Exercise 4.2 extends this calculation.

*Facilitator’s hint.* For uniqueness, leave the set of results arbitrary. Fix a competing function and apply its own constructor equation before invoking a child induction hypothesis.

# Solutions and Further Reading
%%%
tag := "ch04-s6"
number := false
%%%

*4.1.* Use subsets of $`V` as results. A literal gives the empty set, a variable its singleton, and both binary operations take the union of the two child sets.

*4.2.* Write $`h` for the fold into $`A`. At an addition, $`\varphi(h(e_1+e_2))=\varphi(P_A(h(e_1),h(e_2)))=P_B(\varphi(h(e_1)),\varphi(h(e_2)))`. The other three equations for the composite follow by applying the corresponding hypothesis on $`\varphi`. Uniqueness identifies the composite with the fold into $`B`.

*4.3.* Its image $`k` would be a natural number satisfying $`k = 1 + 2k`, impossible since the right side is larger. The theorem used the strictly smaller heights of children of finite trees.

*Further problem.* Write $`L_A,V_A,P_A,M_A` and $`L_B,V_B,P_B,M_B` for the operations of $`A` and $`B`. Interpret a literal as $`(L_A(n),L_B(n))` and a variable as $`(V_A(x),V_B(x))`. On two pairs $`(a,b)` and $`(a',b')` define addition to give $`(P_A(a,a'),P_B(b,b'))`. Define subtraction componentwise in the same order with $`M_A` and $`M_B`. Projection onto either coordinate now preserves all four operations: the projection of a literal or variable is its interpretation in that component, and projection of a combined pair gives the combination of the projections in the same order. Compose each projection with the fold into the product. Each composite satisfies the four equations for its component, so by uniqueness it is the corresponding component fold. Equality in a Cartesian product is componentwise, proving the claimed result for every expression.

Swapping the two arguments only in the second coordinate would ask the second projection to preserve addition by the equation $`P_B(b',b)=P_B(b,b')`. The constructor equations impose no such law. Choose $`B` to be strings, interpret a literal by its decimal representation, and use concatenation for both binary operations; variables may give the empty word. At the sum of literals one and two the usual fold returns `"12"`, whereas the swapped component returns `"21"`.

*Further reading.* The organizer’s special lecture [S1 (initial algebras)](static/slides/s1/index.html#/15) gives the categorical formulation of Theorem 4.1. For a comparison with compositional interpretation, see [Reynolds, §§1.1–1.2](https://www.cs.cmu.edu/~jcr/tpl-toc.html).

In Session 14 the result set will consist of functions describing what a compiled instruction sequence does to a stack. Proving that compiled execution and expression evaluation satisfy the same four constructor equations will let us identify them by Theorem 4.1.

# Sources and Formalization
%%%
tag := "ch04-notes"
number := false
%%%

The uniqueness argument is the one of the organizer’s special lecture S1 on initial algebras, given after this session. Here the four constructor equations give the result for the string names and expression trees of Leroy’s IMP. [Source and proof references](imp-card/index.html#imp-sources)

* *Theorem 4.1.* Formulated in this book. Checked in Lean ([`uniqueFold`](lean/Fold.html#uniqueFold) · [IMP card references](imp-card/index.html#imp-sources)).
