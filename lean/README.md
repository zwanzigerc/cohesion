# Categorical cohesion in Lean

The [Lawvere–Menni problem](../docs/lawvere-menni.md) asks whether every pre-cohesive geometric morphism is locally connected. The [presheaf counterexample](Counterexample/Main.lean) shows that pre-cohesion alone is insufficient. Adding [Lawvere’s Continuity axiom](Cohesion/Cohesive.lean) gives a positive answer for elementary toposes.

The proofs depend on [elementary-toposes](https://github.com/zwanzigerc/elementary-toposes), pinned in the [manifest](lake-manifest.json). We gratefully acknowledge **Bhavik Mehta** for his [Lean 3 formalization](https://github.com/b-mehta/topos/tree/c9032b11789e36038bc841a1e2b486972421b983), its influence on this project and the power-object proofs adapted in that library. See the [source and license notices](THIRD_PARTY_NOTICES.md) and the [credits for imported code](https://github.com/zwanzigerc/elementary-toposes/blob/eb7607cf78a3146ce8d51f672c309497ea059fe5/credits/README.md).

## Local connectedness

For a [pre-cohesive morphism](Cohesion/Precohesive.lean) with adjoints Π ⊣ Δ ⊣ Γ ⊣ ∇, Continuity says that the canonical comparison Π(X<sup>ΔA</sup>) → (ΠX)<sup>A</sup> is invertible for every X and A.

* [`Positive.CohesiveMorphism.locallyConnected`](Positive/Main.lean) proves local connectedness. The two elementary toposes share a hom universe and may have different object universes.
* [`Positive.CohesiveMorphism.open_closed_decomposition`](Positive/Decomposition.lean) constructs a subterminal P in the base. The open restriction has quality type, so ΓX → ΠX is invertible there. The complementary closed restriction is cohesive with Boolean base. P need not have a complement.
* The [counterexample](Counterexample/Main.lean) and the [comparison with the positive theorem](Cohesion/Results.lean) show where the hypotheses matter.

## Countermodels

Both ordinary sheaf models satisfy real cohesion, crisp excluded middle and sharp choice in every context. They differ on Lawvere’s Continuity axiom.

| Ordinary sheaf model | Checked results |
| --- | --- |
| [Pointless-end site](PointlessEnd/Main.lean) | `PointlessEnd.Chart.main` proves [full Continuity](PointlessEnd/FullContinuity.lean) and refutes [analytic Markov’s principle and Axiom T](PointlessEnd/Principles.lean) and the [full fan theorem](PointlessEnd/FanTheorem.lean). |
| [Long-ray site](RealContinuity/Main.lean) | `RealContinuity.main` constructs a connected wedge A for which two distinct elements have the same image under the countable-power comparison Π(A<sup>Δℕ</sup>) → (ΠA)<sup>ℕ</sup>. The morphism remains locally connected. [`ContinuityChoice.main`](ContinuityChoice/Main.lean) checks sharp choice in this model. |

[`InternalHeight.main`](InternalHeight/Main.lean) proves that points of a sheaf with equal images in its shape become equal after finitely many real-path quotients. The tower in the long-ray model shows that the number of steps has no uniform bound. The modal formulations for the [long-ray](ModalForm/LongRay.lean) and [pointless-end](ModalForm/PointlessEndModel.lean) models use the same adjoints.

The results concern ordinary categories and the stated categorical interpretations of the axioms. They do not establish soundness of a dependent type theory. The higher sheaf results are paper proofs. See the [nLab resolutions](../docs/shulman.md#the-nlab-open-problems) and [Shulman’s questions](../docs/shulman.md#questions-raised-by-shulman).

**The stronger choice formula (3.2).** The ordinary models also satisfy this stronger formula, as checked for the [long ray](ContinuityChoice/SharpChoice.lean) and the [pointless end](verification-continuitychoice/PointlessEndProbe.lean). A separate, unpublished Lean development in the $(2,1)$-category of groupoid-valued stacks checks its failure at the chart $B\mathbb R$ and sharp choice (3.3) for every 0-truncated index map in every parameter context. The formalization of the full stack model, including the universe of small sets, remains unfinished.

## Build and verification

With [elan](https://github.com/leanprover/elan) installed, run the following from this directory.

```sh
scripts/check.sh --cache
```

Lake fetches the pinned dependencies. The script downloads the relevant mathlib cache, builds the libraries, checks the [main statements](IntegrationAudit.lean) and [axiom dependencies](scripts/CheckPackage.lean), and replays proofs with `leanchecker`. For subsequent runs with dependencies built, use `scripts/check.sh`. To build the application libraries alone, use `lake build`.

The package audit checks declarations by module, including private declarations and the elementary topos dependency. It fails if an expected module is missing or any declaration depends on axioms beyond `propext`, `Classical.choice` and `Quot.sound`. [GitHub Actions](../.github/workflows/lean.yml) runs these checks on pushes to main and on pull requests.
