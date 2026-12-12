# Lean dependencies and source credits

## Bhavik Mehta’s formalization

We gratefully acknowledge **Bhavik Mehta** for his [Lean 3 formalization of elementary topos theory](https://github.com/b-mehta/topos/tree/c9032b11789e36038bc841a1e2b486972421b983). Earlier versions of this project used adaptations of his proofs. His work influenced the results and methods of the present formalization.

The [elementary topos library](https://github.com/zwanzigerc/elementary-toposes/tree/eb7607cf78a3146ce8d51f672c309497ea059fe5) is a separate Lake dependency. Its [acknowledgments](https://github.com/zwanzigerc/elementary-toposes/blob/eb7607cf78a3146ce8d51f672c309497ea059fe5/ACKNOWLEDGMENTS.md) describe which proofs were written from mathematical specifications with the earlier implementations withheld. The wider project had prior exposure to Mehta’s work.

* The dependency includes Lean 4 adaptations of [`src/power.lean`](https://github.com/b-mehta/topos/blob/c9032b11789e36038bc841a1e2b486972421b983/src/power.lean#L1-L5), copyright © 2020 Bhavik Mehta. The original file bears an Apache 2.0 notice. Its [nine adaptations and source credits](https://github.com/zwanzigerc/elementary-toposes/blob/eb7607cf78a3146ce8d51f672c309497ea059fe5/THIRD_PARTY_NOTICES.md) and [full license text](https://github.com/zwanzigerc/elementary-toposes/blob/eb7607cf78a3146ce8d51f672c309497ea059fe5/ToposPort/LICENSE) accompany the library. We rely on that notice only for the identified source.
* The closed complement construction credits the argument in Mehta’s [`src/sheaf.lean`](https://github.com/b-mehta/topos/blob/c9032b11789e36038bc841a1e2b486972421b983/src/sheaf.lean) and uses his [exponential-ideal results in mathlib](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/CategoryTheory/Monoidal/Closed/Ideal.lean). It constructs the specific reflector directly. Mehta’s general sheafification implementation is absent.

The library’s [import credits](https://github.com/zwanzigerc/elementary-toposes/blob/eb7607cf78a3146ce8d51f672c309497ea059fe5/credits/README.md) identify the contributors to the Lean and mathlib modules used there. Its [source notices](https://github.com/zwanzigerc/elementary-toposes/blob/eb7607cf78a3146ce8d51f672c309497ea059fe5/THIRD_PARTY_NOTICES.md#code-from-the-cohesion-project) also identify the files transferred from this project.

## Other dependencies and mathematical sources

[Lean 4.34.1](https://github.com/leanprover/lean4/tree/v4.34.1) and [mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) supply the language and library infrastructure. Lake fetches the dependencies listed in [the manifest](lake-manifest.json). Mathlib distributes its code under the [Apache License 2.0](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/LICENSE).

The [Lawvere–Menni results](../docs/lawvere-menni.md) draw on Richard Garner and Thomas Streicher’s [presheaf example](https://web.science.mq.edu.au/~rgarner/Papers/GaSt.pdf) and F. William Lawvere and Matías Menni’s [work on internal choice and stable connected codiscreteness](https://www.tac.mta.ca/tac/volumes/30/26/30-26.pdf). The ordinary sheaf models address questions in Michael Shulman’s [*Brouwer’s fixed-point theorem in real-cohesive homotopy type theory*](https://arxiv.org/abs/1509.07584v3).
