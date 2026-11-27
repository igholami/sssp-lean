# Operation costs for SSSP

This is the target accounting contract for the implemented algorithm. It lists
what must be counted; it does not assert that the current implementation meets
every obligation. The recent audit found remaining gaps.

The model follows the paper's operations on lengths and indices in
[`preliminaries.tex`](../sssp-latex/preliminaries.tex). Primitive names are the
`Op` constructors in [`CostModel.lean`](SSSP/Model/CostModel.lean).

## 1. Primitive operations

Each operation below costs **1** on operands already available in registers.
Loading operands, computing addresses, storing results, and controlling the
surrounding algorithm have their own costs. A tag authorizes only its stated
operation: `emit .realAdd arbitraryExpression` does not implement an addition
unless that expression is the sum of the supplied, already computed operands.

| Operation | `Op` tag | Cost |
| --- | --- | ---: |
| Add two real-register values | `realAdd` | 1 |
| Compare two real-register values | `realCompare` | 1 |
| Copy a real-register value | `realCopy` | 1 |
| Produce a real zero | `realZero` | 1 |
| Produce the infinity flag/value | `realInf` | 1 |
| Add two bounded words | `wordAdd` | 1 |
| Subtract two bounded words, with the stated subtraction convention | `wordSub` | 1 |
| Compare two bounded words, including identifiers and counters | `wordCmp` | 1 |
| Shift a bounded word | `wordShift` | 1 |
| Perform one bounded-word bit operation or Boolean operation | `wordBit` | 1 |
| Read one stored cell | `arrayRead` | 1 |
| Write one stored cell | `arrayWrite` | 1 |
| Select control flow using an already computed condition or tag | `branch` | 1 |
| Invoke an algorithm-level subroutine, callback, or recursive call | `call` | 1 |
| Draw one independent uniform random word | `randWord` | 1 |

For one run, total cost is the sum of these operation counts, equivalently
`run.trace.length`. Expected cost is `sum_run probability(run) * cost(run)`.
Charge the path actually taken, including unsuccessful random trials.

A comparison and the branch using it are separate operations: **1 + 1 = 2**.
A read does not pay for calculating its address or constructing the cell value.
A call pays for invocation overhead, not its body or computations producing its
arguments. An explicitly inlined block pays for its operations without an extra
subroutine call. This convention concerns algorithm operations, not every Lean
function application or proof reduction.

There is no `wordMul`, `wordDiv`, `wordLog`, `wordCopy`, or general `allocate`
primitive in the current `Op` list. Such work must be implemented with the
listed primitives or covered by an explicitly permitted external contract.
For example, a materialized word copy can use `wordAdd x 0` at cost 1. A fixed
literal used as an immediate operand needs no separate calculation; producing
or copying a runtime register value must be accounted for.

## 2. Arrays, records, lists, and stored tables

The following are **storage components of costs**, not total routine costs.
Here a cell holds one real register or one bounded word. A record containing
`q` such fields occupies `q` cells, not one arbitrarily large cell.

| Work | Storage/access cost | Additional work to charge |
| --- | ---: | --- |
| Materialize or initialize an ordinary array of `n` cells | `n` writes | Values, addresses, loop control, and header/length setup |
| Initialize an ordinary array of `n` cells to the same real zero | `1` real zero + `n` writes | Loop and metadata work; generate the shared zero once |
| Copy an array of `n` cells | `n` reads + `n` writes | Traversal, address, and metadata work |
| Scan an array of `n` cells | `n` reads | Processing each cell and loop control |
| Build a table with `r` rows and `c` cells per row | `r*c` writes | Every entry's computation and all traversal/metadata work |
| Read or write a materialized `q`-cell record | `q` reads or `q` writes | Any address or field-value computation |
| Copy a `q`-field real-register record into fresh real registers | `q` real copies | Separate memory accesses if used |
| Build an array by applying `f` to `n` inputs | `n` writes | Sum of the costs of the actual `f` calls, inputs, and traversal |
| Copy a slice of `k` cells | `k` reads + `k` writes | Slice-bound and address calculations, control, metadata |
| Grow an array and relocate `k` existing cells | `k` reads + `k` writes | Allocation/header work and the new element's write |
| Allocate a linked record or list node | Writes for its fields and links | Allocation-pointer bookkeeping and computed field values |

Thus **an array of size `n` costs at least `n` writes to materialize** in the
ordinary representation. It does not cost just one `arrayWrite`, and `n` does
not include the work that computes its entries.

Reserving uninitialized capacity is different from initializing its cells.
Charge the actual allocation/header operations; do not claim that reserved
cells contain computed values. An array supplied as input does not need to be
constructed again, but accessing it costs reads. Reading a stored length is one
header read; traversing a list to obtain its length costs its actual traversal.

An amortized push bound needs a capacity invariant and a proof paying for all
relocations. A native `Array.push`, bulk copy, or allocation is not justified
merely by wrapping its result in one charge.

An array may have a function-valued mathematical representation, provided it
represents retained cells with justified reads/writes. In contrast,
`fun i => rangeMin keys ...` recomputes a minimum when called: it is not a stored
table. Composed `Function.update` closures also need a justified storage
interpretation; otherwise their actual lookup work must be counted.

## 3. Derived arithmetic and comparisons

Costs below assume inputs already available; add memory and control costs as
specified. Exact costs depend on the chosen implementation.

| Computation | Required accounting |
| --- | --- |
| Real minimum/maximum of two values, using a conditional copy | 1 real comparison + 1 branch + 1 real copy = **3** |
| Compare compound keys or records | Count the field comparisons actually evaluated and their dispatch; comparing an entire record is not automatically one operation |
| Arithmetic/comparison on values carrying an infinity flag | Count flag access/tests and branches, then the finite-case real operations or the produced infinity value |
| Scale a real by `2^j`, for `j >= 0` | **`j` real additions** by doubling, plus loop/call/counter work and any required copies |
| Add signed pairs representing `a-b` and `c-d` | **2 real additions**, plus accesses/materialization |
| Compare `a-b` with `c-d` | **2 real additions + 1 real comparison**, by comparing `a+d` with `c+b`; a subsequent branch costs 1 more |
| Materialize a signed pair with its components exchanged | **2 real copies**, plus any memory operations |
| Multiply bounded words `a*b` | Count an implemented shift/add algorithm; multiplication is not a one-step primitive |
| Multiply a word by a power of two | 1 shift only when its result fits the permitted word width |
| General integer division or remainder | Count an implemented algorithm; neither is a primitive |
| Divide by a power of two, or take its remainder | Appropriate shifts/masks, with their construction charged and width conditions proved |
| Compute integer floor/ceiling logarithms | Count a search/doubling loop, or build a lookup table and charge its construction and reads |
| Compute an integer power | Count the actual multiplications/shifts/additions and loop work; a fixed exponent does not make the arithmetic free |
| Convert global indices to fixed-block indices/offsets | Build and retain a charged routing table, or count an allowed arithmetic implementation; native `/` and `%` are not free |

General real multiplication, division, powers, square roots, floor, ceiling,
logarithms, extraction of real bits, and real-to-address conversions are **not
primitive operations**. There is no permissible cost of 1 to assign to them.
An allowed replacement must compute the needed result using comparisons,
additions, copies, or a proved common-scale representation. In particular,
`anchor * K^i` may specify a stored grid entry in a proof; the runtime grid must
be produced by the charged construction, such as repeated doubling.

The checked `Comp.realMin` and `Comp.realMax` implementations now include
comparison, branch, and selected copy, with exact cost 3.

## 4. Decisions, iteration, and function bodies

| Work | Cost rule |
| --- | --- |
| `if` on a newly computed word comparison | Comparison 1 + branch 1, then the chosen body's cost |
| `if` on an already computed Boolean | Branch 1, then the chosen body's cost |
| Runtime `match` on a stored option/tag | Read the tag if needed, branch 1, then the selected body's cost |
| Conjunction/disjunction/negation of computed Booleans | 1 `wordBit` per Boolean operation; count branches for short-circuit evaluation if used |
| A test containing several comparisons, e.g. `lo < pos && pos < hi` | Count each comparison actually evaluated, Boolean combination or short-circuit branches, and final dispatch |
| Loop or recursion | Count tests, dispatch, counter changes, algorithm-level calls, and body operations, including the final failed test |
| Callback or closure application | Invocation cost plus the operations in its body; a closure does not hide free computation |
| Traverse a list or adjacency list | Reads of entries/links and the traversal's tests, advances, calls, and body work |
| Output `n` distance/parent records | Writes for all materialized output cells, plus packing/traversal work |

For example, a counted `for i = 0; i < n; i++` with a preloaded bound, one
charged word initialization, and an inlined body has control cost

`1 + (n+1) wordCmp + (n+1) branch + n wordAdd = 3*n + 3`.

Add the body's cost for every iteration. A recursive implementation also pays
for the calls it makes. This formula applies to that particular loop, not to
every traversal. Reusing an already computed comparison result avoids another
comparison; recomputing the predicate in Lean is not such reuse.

## 5. Searches and mathematical constructions

| Expression/task | Accounting requirement on an executed path |
| --- | --- |
| Minimum over `n` values, including `Finset.min'` or `rangeMin` | Implement and count the reads, comparisons, selected-value copies, and control of a minimum scan |
| `Finset.sum` or another fold | Count every read, addition/body operation, and traversal step |
| `Nat.find` | Supply a terminating counted search and prove that its returned value is the required least witness |
| `Classical.choose` | No general executable primitive or automatic finite cost; replace runtime use with a counted construction or permitted external algorithm |
| `Fintype.card` or collection cardinality | Read a retained size header, use an already supplied input-size word, or count an enumeration; a cardinality theorem alone supplies no runtime procedure |
| Sorting | Count the implemented sort's comparisons, data movement, calls, and control; a sorting theorem is not an implementation |
| Graph search, connectivity, representative selection, topological order | Count the actual graph/array traversal and bookkeeping |
| `graph.dist source`, a selected geodesic, or a specification-defined parent tree | Not a primitive; produce the answer through the implemented algorithm and prove equality afterward |

Mathematical expressions may remain in specifications and erased proofs.
They must not produce runtime values outside an accounted construction.

## 6. Randomness

One independent uniform word draw costs **1 `randWord`**. Drawing `r` words
costs `r`, before combining, masking, testing, branching, or storing them.

For uniform sampling from `[0,h)`, charge preparation of the bit width and
range, each fresh word, each rejection comparison, every branch/retry, and any
bit assembly. With a fixed-width random-word primitive and a prepared mask,
the core is `randWord + wordBit (mask) + wordCmp + branch = 4`.
The checked rejection driver adds call, tag comparison, and dispatch (3) per
attempt. Success probability at least one half gives expected cost at most 14
after range preparation. Computing the mask and other setup is charged separately.
Returning the deterministic result for `h=1` needs no random draw.

The acceptance-probability proof justifies the expected number of trials; it
does not remove failed trials from the trace. A PMF can define the semantics of
the charged uniform-word primitive, or compose those draws. Arbitrary PMF
sampling is not another free randomness primitive. Deterministic processing of
random samples must also be charged.

## 7. Word-size conditions

Let `W = ceil(c * log2(n+m+2))` for a fixed implementation constant `c`.
Each runtime word must fit this width. Equivalently, establish a uniform
polynomial bound on all identifiers, indices, counters, sizes, addresses,
integer parameters, shifts' results, and arithmetic intermediates.

Unrestricted Lean `Nat` arithmetic is not automatically unit cost. Values that
span multiple words require a representation and counted multiword operations.
Input-size tests may use proved saturation at their comparison limit, as the
paper permits. A bound only on the final result does not bound intermediate
products or shifts. Opaque real registers do not have this bit-width bound;
their permitted operations are restricted instead.

## 8. Permitted external data-structure contracts

These are named exceptions with explicit Lean axioms, not permission to inject
budgets for other routines. See [`external_axioms.json`](scripts/external_axioms.json).

The two known algorithms supply positive constants `C_array` and `C_heap`,
chosen once for all input sizes. Their counted methods return the complete
primitive-operation trace, including the entry call. These constants are
external results, rather than hypotheses supplied to the SSSP theorem.

| Counted contract | Bound on the raw returned computation |
| --- | --- |
| Initializable array: create, read, write | At most `C_array` each |
| Fibonacci-heap creation | At most `C_heap` |
| Fibonacci-heap insertion | `cost + C_heap*Phi_after <= C_heap*(Phi_before+12)` |
| Fibonacci-heap decrease-key | `cost + C_heap*Phi_after <= C_heap*(Phi_before+40)` |
| Fibonacci-heap extract-min on nonempty size `k` | `cost + C_heap*Phi_after <= C_heap*(Phi_before+51*(1+clog2(k+1)))` |

Here `Phi = 8*(roots + 2*marked)` is used only in proofs. Validity and
operation preconditions still apply. The known initializable-array algorithm
is the folklore chain construction described in Section 2 of Katoh--Goto;
its operations use words, array accesses and control operations.

The old one-operation array interface and 12/40/51 heap interface are retained
as **normalized mathematical analysis views** so their established proofs can
be reused. Those observations are not raw primitive traces. Actual algorithm
wiring must use the counted backends and preserve their full returned traces.
Charge caller work outside the contracts and avoid charging internal work twice.

Constant-time lazy initialization applies only through the stated initializable
word-array contract. It does not justify constructing an ordinary arbitrary
array, real-valued table, or computed function in one write.

## 9. Zero-cost bookkeeping and bulk-charge requirements

Erased proofs, invariant statements, correctness equalities, potential-function
calculations used only in proofs, and cost-bound formulas used only as
specifications cost **0**. Merely naming an already computed value, returning
it, or attaching an erased certificate introduces no new computation. Trace
construction and cost analysis are accounting bookkeeping; we do not count the
Lean evaluator or proof checker as the algorithm being analyzed.

An alias is not a materialized copy. A fresh stored record or copied register
still incurs the corresponding writes or copies above.

A recursive call that retains runtime values until its return needs counted
stack storage for those values and return/control information. Writing and
reading each scalar stack cell have the ordinary costs above, together with
pointer arithmetic and control. A tail loop may reuse its fixed register bundle.
An erased proof continuation needs no runtime stack; a continuation that later
performs an addition, swap, or table write does.

After mutating a stored column, pass its current view onward. Earlier logical
snapshots are proof intermediates, not alternative readable versions of the
same physical span. Popped stack cells and unread reserved cells are inaccessible
until the algorithm writes and exposes them again.

The distinction is use, not syntax: a formula used to choose an allocation
size, address, loop bound, branch, or output is a runtime computation and must
be accounted for. `Comp.pure`, `Comp.map`, record fields, function closures,
`emit`, and `emitN` do not exempt computations hidden inside their arguments.

An `emitN op k` is admissible only as a proved abbreviation of an implemented
block/loop performing those `k` operations, or through a permitted external
contract. Establish the block's actual step count, charge its other operation
types, and consume its computed outputs. Proving merely that the emitted list
has length `k` does not justify the computation it accompanies. Fixed-size bulk
charges, such as two record-field writes, need the same concrete justification.

The final obligation is one instrumented execution producing the returned
output and its trace, with all runtime work accounted for and all word bounds
established. A correct output paired with an independently declared budget is
insufficient.
