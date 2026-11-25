# Undirected SSSP in Lean 4

Lean 4 developments accompanying *Linear Single-Source Shortest Path, Almost*.

The library studies undirected single-source shortest paths with nonnegative real edge lengths. It formalizes graph and tree structure, owner decompositions, randomized routing certificates, ordered hierarchy evaluation, and shortest-path correctness and expected-work theorems.

## Main results

Import the complete library with:

```lean
import SSSP

#check SSSP.theorem_main
#check SSSP.paper_main
```

`SSSP.theorem_main` establishes correctness of every supported output of the modeled shortest-path computation, an expected recorded-operation bound, and finiteness of that expectation. `SSSP.paper_main` expresses the bound using a single finite constant multiplying

$$
m + n\tau(n), \qquad \tau(n)=1+\log_2\log_2\log_2(n+16).
$$

The statements use the explicit `Comp` and `LVComp` trace semantics in [`SSSP/Model/CostModel.lean`](SSSP/Model/CostModel.lean). Graph, construction, and scheduler theorems state their inputs and invariants in their Lean signatures.

## Build and verify

The toolchain is pinned to **Lean 4.34.0**, with **mathlib v4.34.0** and exact dependency revisions in `lake-manifest.json`.

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
python3 scripts/check_axioms.py
```

The axiom check verifies library import coverage, rejects proof placeholders and unchecked declarations, and checks the transitive axiom dependencies of every project theorem. GitHub Actions runs the build and this check on pushes and pull requests.

## External results

Two named external assumptions state the existence of static rooted-tree query algorithms with linear preprocessing and constant query time:

- Bender and Farach-Colton, *The LCA Problem Revisited* (2000), Lemma 3 and Sections 4–4.1.
- Bender and Farach-Colton, *The Level Ancestor Problem Simplified* (2004), Theorem 13.

Their interfaces, hypotheses, and source links appear in [`SSSP/External/StaticTreeQueries.lean`](SSSP/External/StaticTreeQueries.lean). Each assumption is individually listed in [`scripts/external_axioms.json`](scripts/external_axioms.json). The constants are unspecified positive implementation constants; the assumptions concern the cited tree-query interfaces.

## Library organization

| Directory | Contents |
| --- | --- |
| `SSSP/Model` | Graphs, distances, asymptotics, and operation traces |
| `SSSP/Primitives` | Search, selection, heaps, spanning trees, and tree queries |
| `SSSP/Local` | Owner cells, radial representations, and local hierarchies |
| `SSSP/Routing` | Sampling, distance estimates, and route certificates |
| `SSSP/Auxiliary` | Owner coordinates, calendars, families, and scheduling |
| `SSSP/Evaluation` | Hierarchy normalization, evaluation, and semantic proofs |
| `SSSP/Outer` | Global construction, restoration, and composed theorems |
| `SSSP/External` | Explicitly attributed external interfaces |
