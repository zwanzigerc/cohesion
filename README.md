# Cohesion

This repository contains Agda formalizations in cohesive homotopy type theory and
Lean formalizations of (pre)cohesive geometric morphisms. Its original purpose was its answers to some open problems in cohesive HoTT and the Lawvere-Menni precohesion problem. The code is AI-generated and the open problem solutions were interactively elicited from AI models.

- [Lawvere–Menni precohesion problem](#lawveremenni-precohesion-problem)
- [Six nLab open problems and their resolutions](docs/shulman.md#the-nlab-open-problems)
- [Questions raised by Shulman](docs/shulman.md#questions-raised-by-shulman)
- [Lean countermodels and proof code](lean/README.md#countermodels)
- [Weakened and corrected statements](#weakened-and-corrected-statements)
- [Orbifolds, the revised theorem and its axioms](orbifolds/README.md)
- [Source credits and licenses](docs/sources.md)

## Lawvere–Menni precohesion problem

**Is every precohesive geometric morphism locally connected? No.**
Lawvere and Menni raised this question immediately after Corollary 10.4.
Our counterexample is a morphism between presheaf toposes
built from abelianization on finite products of $S_3$, $C_2$ and $C_3$.
The pullback square defining the kernel of the sign map witnesses the
failure of local connectedness. [Lawvere and Menni, §10, p. 930](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/TAC/volumes/30/26/30-26.pdf#page=22) · [Lean counterexample](lean/Counterexample/Main.lean)

**Is every cohesive geometric morphism between elementary toposes locally
connected? Yes.** Cohesion adds Lawvere's Continuity axiom to pre-cohesion.
Under that axiom, the morphism also has an open restriction of quality type and a
complementary closed restriction with Boolean base. [Lean proof](lean/Positive/Main.lean) · [Open–closed decomposition](lean/Positive/Decomposition.lean) · [Lawvere–Menni problem, proofs and related weakenings](docs/lawvere-menni.md)

The Lean development uses [elementary-toposes](https://github.com/zwanzigerc/elementary-toposes).
We gratefully acknowledge **Bhavik Mehta** for his [Lean 3 formalization](https://github.com/b-mehta/topos/tree/c9032b11789e36038bc841a1e2b486972421b983)
and its influence on this work, including the [power-object proofs adapted for Lean 4](lean/THIRD_PARTY_NOTICES.md).

## Results on Shulman’s *Brouwer’s fixed-point theorem in real-cohesive homotopy type theory*

**Approximate intermediate value theorem.** Shulman’s Theorem 11.4 assumes a crisp
function and a crisp target. We remove both assumptions and obtain a rational
witness. Under real cohesion, for any $f\colon\mathbb R\to\mathbb R$, if
$p<q$, $f(a)<q$ and $p<f(b)$, there merely exists a rational $r$ with
$p<f(r)<q$. [Approximate intermediate value theorem](docs/shulman.md#the-approximate-intermediate-value-theorem)

**Brouwer fixed point theorems.** We extend Shulman’s sharp and crisp fixed-point
theorems for the disc (Theorem 12.4 and Corollary 12.5) to the closed unit
ball in every crisp finite dimension, under weaker assumptions.
Under crisp excluded middle, C1 for crisp pointed generators and
non-discreteness of the Dedekind reals in the sense of ♭, every endomap
of the ball sharply has a fixed point. For a crisp endomap
there merely exists a fixed point in the ordinary mode. The proofs
dispense with Axiom T and univalence. Shulman’s approximate fixed-point theorem
for the disc (Theorem 12.6) does not extend from crisp to arbitrary endomaps
(in preparation). [Sharp and crisp fixed points](docs/shulman.md#the-two-classical-brouwer-fixed-point-theorems)

Under real cohesion and crisp excluded middle, the functions on points induced
by crisp maps $\mathbb R^n\to\mathbb R$ are exactly the ε–δ continuous
functions, for every crisp finite dimension $n$ (§11). In Shulman’s intended
model we exhibit a subset of the reals whose shape has fundamental group
surjecting onto $\mathbb Z$. We also construct two ordinary sheaf models of
real cohesion with crisp excluded middle and sharp choice. Analytic Markov’s
principle and Axiom T fail in one (§8.3), and Lawvere’s Continuity axiom
fails in the other (§10). In groupoid-valued stacks, the stronger choice
formula (3.2) fails at $B\mathbb R$ while sharp choice (3.3) holds for
0-truncated index maps.
The [ordinary sheaf countermodels](lean/README.md#countermodels) are available in Lean.
The stack calculation was checked separately and remains unpublished.
Shulman’s questions about the shape of subsets of the reals,
analytic Markov’s principle, and removing crispness from the approximate IVT
are [three of the six nLab open problems we resolve](docs/shulman.md#the-nlab-open-problems).
[Questions and resolutions](docs/shulman.md#questions-raised-by-shulman) · [Weakened and corrected statements](docs/shulman.md#weakened-and-corrected-statements)

## Results on Myers’s *Orbifolds as microlinear types in synthetic differential cohesive homotopy type theory*

**Our revision of Theorem 6.3.7.** Let $G$ be a crisp pregroupoid of ordinary
finite-dimensional manifolds. We prove that its Rezk completion is an orbifold
if its source is an ordinary local homeomorphism, its anchor is cover-proper,
and its arrow manifold has a supplied crisp countable basis. Cover-properness
uses crisp families of opens indexed by discrete sets. The diagonal of the
smooth line satisfies this condition, so our theorem includes the unit
groupoid of the smooth line. [Myers’s paper](https://arxiv.org/abs/2205.15887v1) · [Our revised theorem](orbifolds/README.md#the-revised-main-theorem) · [Foundation](orbifolds/README.md#axioms-of-the-revised-foundation) · [Axioms used in the proof](orbifolds/README.md#axioms-used-by-the-main-theorem)

## Weakened and corrected statements

| Source | Comparison with the original statement |
| --- | --- |
| Lawvere and Menni, §§6, 8, 9 and 10 | [Sufficient cohesion and connected codiscreteness under epi-continuity](docs/lawvere-menni.md#related-weakenings) |
| Shulman, §§8, 11 and 12 | [Corrected quantifiers, weaker assumptions, and the conclusions they give](docs/shulman.md#weakened-and-corrected-statements) |
| Agda results using real cohesion | [Theorem-by-theorem comparison with C1 and a generator carrying a rising real function](docs/weaker-cohesion.md) |
| Myers, *Good fibrations through the modal prism* | [Three comparisons concerning decidability, real order and crispness](docs/shulman.md#consequences-for-myerss-good-fibrations-through-the-modal-prism) |
| Myers, *Orbifolds as microlinear types* | [Definitions, axioms, revised properness and scope of the theorems](orbifolds/corrections.md) |

## Tight apartness in cohesive homotopy type theory

Assume crisp excluded middle and Shulman’s Axiom C1. Is every tight
apartness relation on a discrete type crisply representable? Given a
tight apartness relation on a type A, is the induced relation on ♭A decidable?

We answer both questions in the negative. Under these hypotheses, each
assertion is equivalent to excluded middle in the cohesive mode. In
particular, each fails in real cohesion.

The Agda formalization uses the native sharp modality in Agda 2.9.0.

- [Apartness README](apartness/README.md)
- [Paper (PDF)](paper/tight-apartness-and-excluded-middle.pdf)
- [Results and Agda names](apartness/README.md#results-and-agda-names)
- [Agda source](typetopology/source/gist/CohesiveApartness/index.lagda)

## Checking the code

- [Agda 2.9.0 with TypeTopology](typetopology/README.md#build)
- [Native Agda on pre-cohesion](agda/precohesion/README.md)
- [Lean 4 and mathlib](lean/README.md)
