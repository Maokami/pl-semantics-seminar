import PLBook.Ch01
import PLBook.Ch02
import PLBook.Ch03
import PLBook.Ch04
import PLBook.Ch05
import PLBook.Ch06
import PLBook.Ch07
import PLBook.Ch08
import PLBook.Ch09
import PLBook.Ch10
import PLBook.Ch11
import PLBook.Ch12
import PLBook.Ch13
import PLBook.Ch14
import PLBook.Ch15
import PLBook.Ch16
import PLBook.Ch17
import PLBook.Ch18
import PLBook.Ch19
import PLBook.Ch20
import PLBook.Ch21
import PLBook.Ch22
import PLBook.Ch23
import PLBook.Ch24
import PLBook.Ch25
import PLBook.Ch26
import PLBook.Ch27
import PLBook.Ch28
import PLBook.Ch29
import PLBook.Ch30
import PLBook.Ch31
import PLBook.Ch32
import PLBook.Ch33
import PLBook.Ch34
import PLBook.Ch35
import PLBook.Ch36
import PLBook.Ch37
import PLBook.Ch38
import PLBook.LanguageCard
import PLBook.MachineCard
import PLBook.LambdaCard
import PLBook.Glossary

open Verso.Genre Manual

#doc (Manual) "Programming Languages" =>
%%%
authors := ["HyperAccel PL Study Group"]
shortTitle := "Programming Languages"
tag := "pl-study"
%%%

Even before we run a program, we can say a great deal about what it will do. We read the code and anticipate how its result will change with the input. Sometimes we rewrite part of the program and expect the result to stay the same. What grounds do we have for these judgments?

In this book we look for those grounds in the rules of a programming language. Starting with small languages and simple examples, we learn to describe precisely how programs behave. We distinguish checking a property on a few examples from proving that it holds for every program satisfying given conditions, and learn how to construct such proofs.

Part 1 explores how programs run and when compilation preserves their results. Part 2 asks what types can tell us before a program runs. Part 3 asks when a program can tell two implementations apart and how the mathematical meanings of recursive programs relate to their execution. The book assumes some programming experience and introduces proofs from the beginning.

*How to read this book.* Each of the thirty-eight chapters is designed for a one-hour seminar, with a proof or calculation to work through together. Part 1 can be read on its own. Readers interested in functions and types can move to Part 2 after Chapters 1–3. The optional Part 3 draws on the fixed points of Chapters 8–9 and the typed languages of Part 2. Three reference cards collect the rules for [IMP](imp-card/index.html), the [stack machine](machine-card/index.html), and the [lambda calculus](lambda-card/index.html). The [glossary](glossary/index.html) gives Korean equivalents for the technical terms.

We begin in [Chapter 1](chapter-01/index.html) with simple arithmetic expressions, comparing how we compute their values with how we justify those values using rules.

{include 1 PLBook.Ch01}

{include 1 PLBook.Ch02}

{include 1 PLBook.Ch03}

{include 1 PLBook.Ch04}

{include 1 PLBook.Ch05}

{include 1 PLBook.Ch06}

{include 1 PLBook.Ch07}

{include 1 PLBook.Ch08}

{include 1 PLBook.Ch09}

{include 1 PLBook.Ch10}

{include 1 PLBook.Ch11}

{include 1 PLBook.Ch12}

{include 1 PLBook.Ch13}

{include 1 PLBook.Ch14}

{include 1 PLBook.Ch15}

{include 1 PLBook.Ch16}

{include 1 PLBook.Ch17}

{include 1 PLBook.Ch18}

{include 1 PLBook.Ch19}

{include 1 PLBook.Ch20}

{include 1 PLBook.Ch21}

{include 1 PLBook.Ch22}

{include 1 PLBook.Ch23}

{include 1 PLBook.Ch24}

{include 1 PLBook.Ch25}

{include 1 PLBook.Ch26}

{include 1 PLBook.Ch27}

{include 1 PLBook.Ch28}

{include 1 PLBook.Ch29}

{include 1 PLBook.Ch30}

{include 1 PLBook.Ch31}

{include 1 PLBook.Ch32}

{include 1 PLBook.Ch33}

{include 1 PLBook.Ch34}

{include 1 PLBook.Ch35}

{include 1 PLBook.Ch36}

{include 1 PLBook.Ch37}

{include 1 PLBook.Ch38}

{include 1 PLBook.LanguageCard}

{include 1 PLBook.MachineCard}

{include 1 PLBook.LambdaCard}

{include 1 PLBook.Glossary}
