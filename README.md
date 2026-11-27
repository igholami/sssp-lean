# Undirected SSSP in Lean 4

A Lean 4 formalization of [*Linear Single-Source Shortest Path, Almost*](https://arxiv.org/abs/2611.34911) by Iman Gholami and MohammadTaghi Hajiaghayi.

The development faithfully follows the paper's mathematical and algorithmic structure. It proves exact shortest-path distances, a shortest-path tree on reachable vertices, almost-sure termination, and an expected recorded-operation bound of

$$
O(m+n\log\log\log n).
$$

The input is an undirected multigraph with arbitrary finite nonnegative real edge lengths. The formalization includes owner decompositions, sampled routing certificates, local and outer hierarchies, ordered slot evaluation, amortized analysis, and recovery of the original distances and predecessor tree.

## Main theorem

```lean
import SSSP.Main

#check SSSP.main
```

[`SSSP.main`](SSSP/Main.lean) names the specific algorithm `Outer.shortestPaths`. For every graph and source, it establishes total probability one on finite terminating runs, exact distances and a shortest-path tree for every supported output, and an absolute bound on expected trace length:

$$
C\bigl(m+n\tau(n)\bigr),
\qquad
\tau(n)=1+\log_2\log_2\log_2(n+16).
$$

The constant is independent of the input graph and its edge lengths. The statement spells out termination, output correctness, and the triple logarithm. The implementation-level conclusions are exposed in [`FinalCorrectness`](SSSP/Outer/FinalCorrectness.lean).

`SSSP.Main` is the lightweight theorem entry point. `import SSSP` exposes the same entry point; `import SSSP.All` loads the complete library.

## Algorithms and cost model

Deterministic computations carry their returned values and operation traces in `Comp`. Randomized computations use `LVComp`. The cost theorems bound these recorded traces, and [`OperationCounts`](SSSP/Model/OperationCounts.lean) exposes the counts of individual primitive operations, including real additions and comparisons.

The development provides traced implementations and proofs for graph preprocessing, MST selection, routing and sampling, owner-coordinate scheduling, hierarchy construction and normalization, child ordering, slot evaluation, and distance/tree recovery. Its retained implementations expose scalar columns, incidence chains, queues, heaps, and split/find-min structures together with correctness and cost lemmas.

[opertations.md](opertations.md) describes the primitive operations and their costs. [`main_pipeline.json`](scripts/main_pipeline.json) lists the implementation stages and certificates used by the public theorem.

## Build

The repository pins **Lean 4.34.0** and **mathlib v4.34.0**. Exact dependency revisions are recorded in `lake-manifest.json`.

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build SSSP.All SSSP.Main
```

To build only the main theorem:

```sh
lake build SSSP.Main
```

Additional verification commands:

```sh
python3 scripts/check_axioms.py
python3 scripts/check_dependencies.py
```

The axiom checker verifies the library inventory, rejects proof placeholders and unchecked declarations, and checks theorem dependencies against the listed external results. The dependency checker reports the public theorem's declaration dependencies and checks the reviewed pipeline manifest.

## External results

Two explicitly attributed external algorithm contracts provide the indexed Fibonacci heap and initializable array:

- [`FibonacciHeapRouting`](SSSP/External/FibonacciHeapRouting.lean), based on Fredman and Tarjan's Fibonacci-heap result.
- [`InitializableArrayRouting`](SSSP/External/InitializableArrayRouting.lean), based on the initializable-array construction described by Katoh and Goto.

The contracts use uniform positive implementation constants. Normalized analysis costs and raw recorded traces are represented separately. Their precise statements and source references appear in [`external_axioms.json`](scripts/external_axioms.json).

The default tree-query backend uses the concrete Lean LCA and level-ancestor indexes in [`TreeQueries`](SSSP/Primitives/TreeQueries.lean).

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
