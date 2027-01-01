# sml-pqueue

[![CI](https://github.com/sjqtentacles/sml-pqueue/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqtentacles/sml-pqueue/actions/workflows/ci.yml)

A purely functional priority queue for Standard ML, implemented as a pairing
heap and parameterised over an element ordering.

The queue is a min-queue (`findMin`/`deleteMin` return the smallest element
under your `compare`). It is persistent -- every operation returns a new queue
and leaves its argument unchanged -- and keeps duplicates (it is a multiset).

What is in the box:

| Name | Kind | What it is |
| --- | --- | --- |
| `PairingHeap (O : ORDERED)` | functor, `PQUEUE` | Persistent pairing heap; O(1) `insert`/`merge`, amortised O(log n) `deleteMin`. |
| `IntPQueue` | structure | `PairingHeap` over `Int.compare`. |
| `LeftistHeap (O : ORDERED)` | functor, `PQUEUE` | Persistent leftist heap; worst-case O(log n) on every version. |
| `PQueueFromCore (C : PQUEUE_CORE)` | functor, `PQUEUE` | Derives the whole `PQUEUE` interface from ten primitives of your own heap. |
| `KeyedPQueue (P : ORDERED)` | functor, `KEYED_PQUEUE` | Persistent queue of (priority, payload) pairs, first-in first-out among equal priorities. |
| `IndexedHeap (P : ORDERED)` | functor, `INDEXED_PQUEUE` | Mutable binary heap over int keys `[0, n)` with `decreaseKey` and `remove`. |
| `IndexedPQueue` | structure | `IndexedHeap` with `real` priorities. |

## Portability

Pure Standard ML using only the Basis library -- no FFI, no threads. Verified
on **MLton** and **Poly/ML**.

## Building and testing

```sh
make test        # build + run the suite under MLton (default)
make test-poly   # run the suite under Poly/ML
make all-tests   # run under both
make clean
```

## Installing with smlpkg

```sh
smlpkg add github.com/sjqtentacles/sml-pqueue
smlpkg sync
```

Then reference the library basis from your own `.mlb`:

```
lib/github.com/sjqtentacles/sml-pqueue/pqueue.mlb
```

For Poly/ML, `use` the `pqueue.sig` and `pqueue.sml` sources in order.

The library is those two files and has no dependencies (`sml-check`,
`sml-test` and `sml-prng` under `lib/` are used by the test suite only).

## Usage

A ready-made `IntPQueue` instance ships for the common integer case:

```sml
val q  = IntPQueue.fromList [5, 3, 8, 1, 9]
val m  = IntPQueue.findMin q                 (* SOME 1               *)
val xs = IntPQueue.toSortedList q            (* [1, 3, 5, 8, 9]      *)

val SOME (lo, q') = IntPQueue.deleteMin q    (* lo = 1               *)

(* the n smallest, plus the queue with them removed *)
val (top3, rest) = IntPQueue.takeMin 3 q     (* ([1,3,5], <8,9>)     *)

(* fold / filter / map over the multiset *)
val total  = IntPQueue.foldl (op +) 0 q              (* 26            *)
val evens  = IntPQueue.filter (fn x => x mod 2 = 0) q
val negs   = IntPQueue.map (fn x => ~x) q            (* reordered     *)
val melded = IntPQueue.meldAll [q, IntPQueue.fromList [0, 100]]
```

For code paths that would rather not unwrap an `option`, `findMin'` and
`deleteMin'` raise `Empty` on an empty queue instead of returning `NONE`.

Draining by a condition, unordered O(n) traversal and comparison:

```sml
(* everything due by time 3, and what is left *)
val (due, later) = IntPQueue.takeWhileMin (fn t => t <= 3) q   (* ([1,3], <5,8,9>) *)
val rest         = IntPQueue.dropMin 2 q                       (* <5,8,9>          *)

(* O(n), no draining: the visiting order is unspecified *)
val sum          = IntPQueue.foldUnordered (op +) 0 q          (* 26    *)
val anyBig       = IntPQueue.exists (fn x => x > 8) q          (* true  *)
val (ev, od)     = IntPQueue.partition (fn x => x mod 2 = 0) q (* <8>, <1,3,5,9> *)

val same = IntPQueue.equal (q, IntPQueue.fromList [9, 8, 5, 3, 1])   (* true *)
```

Instantiate `PairingHeap` with any `ORDERED` for other element types or
priorities. A reversed ordering gives a max-heap:

```sml
structure MaxOrder : ORDERED =
struct
  type t = int
  fun compare (a, b) = Int.compare (b, a)    (* reversed *)
end
structure MaxQ = PairingHeap (MaxOrder)

val top = MaxQ.findMin (MaxQ.fromList [3, 1, 4, 1, 5, 9, 2])  (* SOME 9 *)
```

## API summary

| Function | Description |
| --- | --- |
| `empty : queue` | The empty queue. |
| `isEmpty : queue -> bool` | Whether the queue is empty. |
| `size : queue -> int` | Number of elements (O(1)). |
| `insert : Elem.t * queue -> queue` | Insert an element. |
| `findMin : queue -> Elem.t option` | Smallest element, or `NONE`. |
| `findMin' : queue -> Elem.t` | Smallest element, raises `Empty` if none. |
| `deleteMin : queue -> (Elem.t * queue) option` | Pop the smallest element. |
| `deleteMin' : queue -> Elem.t * queue` | Pop the smallest, raises `Empty` if none. |
| `merge : queue * queue -> queue` | Meld two queues. |
| `meldAll : queue list -> queue` | Meld a list of queues. |
| `fromList : Elem.t list -> queue` | Build from a list. |
| `toSortedList : queue -> Elem.t list` | Drain into ascending order. |
| `takeMin : int -> queue -> Elem.t list * queue` | The `n` smallest, plus the rest. |
| `foldl : (Elem.t * 'a -> 'a) -> 'a -> queue -> 'a` | Fold in priority order. |
| `filter : (Elem.t -> bool) -> queue -> queue` | Keep matching elements. |
| `map : (Elem.t -> Elem.t) -> queue -> queue` | Map elements (heap rebuilt). |
| `singleton : Elem.t -> queue` | A one-element queue. |
| `insertList : Elem.t list * queue -> queue` | Insert every element of a list. |
| `toList : queue -> Elem.t list` | All elements in O(n), unspecified order. |
| `foldUnordered : (Elem.t * 'a -> 'a) -> 'a -> queue -> 'a` | Fold in O(n), unspecified order. |
| `exists`, `all : (Elem.t -> bool) -> queue -> bool` | Short-circuiting O(n) tests. |
| `partition : (Elem.t -> bool) -> queue -> queue * queue` | Matching and non-matching elements, O(n). |
| `filterUnordered : (Elem.t -> bool) -> queue -> queue` | `filter` in O(n) (see the note on equal elements). |
| `mapUnordered : (Elem.t -> Elem.t) -> queue -> queue` | `map` in O(n) (same note). |
| `takeWhileMin : (Elem.t -> bool) -> queue -> Elem.t list * queue` | Pop while the minimum satisfies the predicate. |
| `dropMin : int -> queue -> queue` | Discard the `n` smallest (`n <= 0`: unchanged; `n >= size`: `empty`). |
| `compare : queue * queue -> order` | Lexicographic comparison of the two ascending drains. |
| `equal : queue * queue -> bool` | Same multiset up to `Elem.compare`. |
| `invariant : queue -> bool` | Representation self-check, for tests. |

`PairingHeap`, `LeftistHeap` and `PQueueFromCore` all implement this
signature (`PQUEUE`).

### Complexity

n is the queue size, k the number of queues or elements in the argument.
Pairing-heap bounds marked "am." are amortised; leftist-heap bounds are
worst-case.

| Operation | `PairingHeap` | `LeftistHeap` |
| --- | --- | --- |
| `empty`, `isEmpty`, `size`, `findMin`, `singleton` | O(1) | O(1) |
| `insert` | O(1) | O(log n) |
| `merge` | O(1) | O(log n) |
| `deleteMin` | O(log n) am., O(n) worst case | O(log n) |
| `meldAll` (k queues) | O(k) | O(k log n) |
| `fromList`, `insertList` (k elements) | O(k) | O(k) for `fromList`, O(k log n) for `insertList` |
| `toList`, `foldUnordered`, `exists`, `all`, `invariant` | O(n) | O(n) |
| `partition`, `filterUnordered`, `mapUnordered` | O(n) | O(n) |
| `takeMin k`, `dropMin k` | O(k log n) am. | O(k log n) |
| `toSortedList`, `foldl`, `filter`, `map`, `compare`, `equal` | O(n log n) am. | O(n log n) |

Things to know:

- **Persistence and the pairing heap.** The amortised bound on `deleteMin`
  assumes each version is used once. After n ascending inserts the root has
  n - 1 children, and *every* `deleteMin` on that one saved version redoes
  about n/2 pairings (Okasaki, *Purely Functional Data Structures*, section
  5.5). If you keep old versions and pop from them repeatedly, use
  `LeftistHeap`, whose bounds hold on every version.
- **Equal elements.** The order in which elements that compare `EQUAL` leave a
  `PQUEUE` is unspecified, and it can change across `filter`/`map`. As an
  illustration of what this version happens to do (it is not promised and the
  test suite does not depend on it): with strings ordered by length,
  `PairingHeap`'s `fromList ["a","b","c"]` drains `c`, `b`, `a`, and the same
  queue after `filter (fn _ => true)` drains `a`, `b`, `c`.
  `filterUnordered`/`mapUnordered` may order ties differently again. Use
  `KeyedPQueue` when the order among ties matters.
- **`meldAll` is O(k)** in the number of queues for the pairing heap (each
  meld is O(1)), not O(1).
- **`size` is a default `int`.** Sizes are added on `merge`, so repeatedly
  merging a one-element queue with itself raises `Overflow` at the 31st merge
  under MLton (32-bit `int`) and at the 62nd under Poly/ML (63-bit `int`).
- **Degenerate shapes and the stack.** The unordered traversals and
  `invariant` are loops with an explicit worklist. The pairing heap's
  `deleteMin` is the textbook recursion, whose depth is half the number of
  children of the root (n/2 after n ascending inserts). MLton and Poly/ML grow
  the stack on demand, so this is not a limit there: 1,000,000 ascending or
  descending inserts followed by a full drain run on both. `LeftistHeap`'s
  recursion depth is O(log n) whatever the shape.

## Other persistent queues

### LeftistHeap

```sml
structure LQ = LeftistHeap (IntOrder)
val q  = LQ.insertList ([4, 6], LQ.fromList [5, 3, 8, 1, 9, 2, 7])
val xs = LQ.toSortedList q                   (* [1,2,3,4,5,6,7,8,9] *)
```

Same signature as `PairingHeap`; pick it when old versions are reused or when
a worst-case bound per operation matters more than O(1) `insert`/`merge`.

### KeyedPQueue

A queue of (priority, payload) pairs. The payload is polymorphic and takes no
part in the order, so there is no need to pack tuples into a hand-written
`ORDERED`; entries with equal priorities leave in insertion order.

```sml
structure Jobs = KeyedPQueue (IntOrder)

val q = Jobs.fromList [(2, "write report"), (1, "fix build"), (1, "answer pager")]
val SOME (p, job, q') = Jobs.deleteMin q     (* (1, "fix build", ...)      *)
val next = Jobs.findMin q'                   (* SOME (1, "answer pager")   *)
val lens = Jobs.map String.size q            (* an int Jobs.queue          *)
```

| Function | Description |
| --- | --- |
| `empty`, `isEmpty`, `size` | As for `PQUEUE`. |
| `singleton : Prio.t * 'a -> 'a queue` | A one-entry queue. |
| `insert : Prio.t * 'a * 'a queue -> 'a queue` | Insert behind any entries of equal priority. O(1). |
| `insertList : (Prio.t * 'a) list * 'a queue -> 'a queue` | Insert left to right. |
| `fromList : (Prio.t * 'a) list -> 'a queue` | Build from a list. |
| `findMin : 'a queue -> (Prio.t * 'a) option` | Smallest priority (oldest such entry), or `NONE`. |
| `deleteMin : 'a queue -> (Prio.t * 'a * 'a queue) option` | Pop it. Amortised O(log n). |
| `findMin'`, `deleteMin'` | The same, raising `Empty`. |
| `toSortedList : 'a queue -> (Prio.t * 'a) list` | Ascending priority, FIFO among equals. |
| `foldl : (Prio.t * 'a * 'b -> 'b) -> 'b -> 'a queue -> 'b` | Fold in that order. |
| `takeMin : int -> 'a queue -> (Prio.t * 'a) list * 'a queue` | The first `n` entries, plus the rest. |
| `takeWhileMin : (Prio.t * 'a -> bool) -> 'a queue -> (Prio.t * 'a) list * 'a queue` | Pop while the front entry satisfies the predicate. |
| `toList : 'a queue -> (Prio.t * 'a) list` | All entries in O(n), unspecified order. |
| `exists : (Prio.t * 'a -> bool) -> 'a queue -> bool` | Short-circuiting O(n) test. |
| `map : ('a -> 'b) -> 'a queue -> 'b queue` | Transform payloads in O(n); the queue's order is kept. The function is called once per entry, in an unspecified order (not priority order). |
| `filter : (Prio.t * 'a -> bool) -> 'a queue -> 'a queue` | Keep matching entries in O(n); the queue's order is kept. The predicate is called once per entry, in an unspecified order. |
| `invariant : 'a queue -> bool` | Representation self-check, for tests. |

It is a pairing heap underneath, so the persistence caveat above applies.
Insertion stamps are `LargeInt.int`, so they cannot overflow. There is no
`merge`: the stamps of two independent queues are not comparable.

### PQueueFromCore

If you have a heap of your own, supply the ten `PQUEUE_CORE` primitives
(`empty`, `isEmpty`, `size`, `insert`, `findMin`, `deleteMin`, `merge`,
`fromList`, `foldUnordered`, `invariant`) and `PQueueFromCore` derives the
rest of `PQUEUE`. `PairingHeap` and `LeftistHeap` are built this way.

## Indexed priority queue (decrease-key)

A pairing heap cannot lower an existing element's priority without node
handles, which is exactly the operation Dijkstra's and Prim's algorithms need.
`IndexedPQueue` covers that case: an integer-keyed binary heap over `[0, n)`
with `O(log n)` `insert`, `decreaseKey`, and `deleteMin`. Unlike the persistent
pairing heap it is **ephemeral** (backed by mutable arrays), and priorities are
`real`. `IndexedHeap (P : ORDERED)` is the same structure for any ordered
priority type (`IndexedPQueue` is its `real` instance).

```sml
val pq = IndexedPQueue.make 100        (* keys 0..99 *)
val () = IndexedPQueue.insert pq 7 4.0
val () = IndexedPQueue.insert pq 3 9.0
val () = IndexedPQueue.decreaseKey pq 3 1.0      (* now key 3 is the min *)
val SOME (k, p) = IndexedPQueue.deleteMin pq     (* (3, 1.0) *)
```

`insert` overwrites an existing key's priority; `decreaseKey` is a no-op if the
key is absent or the new priority is not smaller; `peekMin` inspects the
minimum without removing it. `insert` raises `Domain` for a NaN priority.

```sml
structure IH = IndexedHeap (IntOrder)            (* int priorities *)
val h = IH.fromList 6 [(0, 40), (1, 10), (2, 30), (3, 20)]   (* O(n) heapify *)
val SOME 30 = IH.remove h 2                      (* take key 2 out of the middle *)
val SOME (1, 10) = IH.deleteMin h
```

`INDEXED_PQUEUE`, with `prio = real` for `IndexedPQueue` and `prio = P.t` for
`IndexedHeap (P)`. "Out of range" means a key outside `[0, n)`.

| Function | Description | Key out of range |
| --- | --- | --- |
| `make : int -> t` | Empty queue over keys `[0, n)`. O(n). Raises `Subscript` if `n < 0`. | |
| `fromList : int -> (int * prio) list -> t` | Queue over `[0, n)` holding the pairs (a repeated key keeps its last priority), by O(n) bottom-up heapify. Raises `Subscript` if `n < 0`. | raises `Subscript` |
| `capacity : t -> int` | The `n` it was made with. | |
| `size : t -> int`, `isEmpty : t -> bool` | Number of keys present. | |
| `contains : t -> int -> bool` | Whether the key has a priority. | `false` |
| `priority : t -> int -> prio option` | The key's priority, or `NONE`. | `NONE` |
| `insert : t -> int -> prio -> unit` | Set the key's priority, adding the key if absent. O(log n). | raises `Subscript` |
| `decreaseKey : t -> int -> prio -> unit` | Lower the key's priority; no-op if absent or not smaller. O(log n). | no-op |
| `peekMin : t -> (int * prio) option` | Smallest (key, priority), or `NONE`. O(1). | |
| `deleteMin : t -> (int * prio) option` | Remove and return it. O(log n). | |
| `remove : t -> int -> prio option` | Remove the key, returning its priority, or `NONE`. O(log n). | `NONE` |
| `clear : t -> unit` | Remove every key. O(size); the arrays are kept, so refilling costs the usual O(log n) per `insert`. | |
| `toList : t -> (int * prio) list` | The pairs present, unspecified order. | |
| `invariant : t -> bool` | Representation self-check, for tests. | |

For `IndexedPQueue`, `insert` and `fromList` raise `Domain` on a NaN priority,
and `decreaseKey` ignores a NaN. When one `insert` has both an out-of-range key
and a NaN, it raises `Subscript`. `fromList` checks the pairs in list order and
the first bad pair decides: `fromList 2 [(5, 1.0), (0, nan)]` raises
`Subscript`, `fromList 2 [(0, nan), (5, 1.0)]` raises `Domain` (a negative `n`
is `Subscript` before either). Which of several keys with equal priorities
`deleteMin` returns first is unspecified. With a reversed `ORDERED`,
`IndexedHeap` is a max-queue and `decreaseKey` raises a priority.

If the `compare` given to `IndexedHeap` raises (`Real.compare` does on a NaN),
the exception propagates and the queue is exactly as it was before the call;
inside `fromList`, no queue is returned. A queue keeps its arrays (`n` slots each)
for its whole life, but not the priorities of keys that have left it
(except one value: the first priority it was ever given).

## Example

`make example` builds and runs [`examples/demo.sml`](examples/demo.sml), which
drives the `IntPQueue` min-heap, a max-heap instantiated from the same
`PairingHeap` functor with a reversed ordering, an `IndexedPQueue` through
`insert`/`decreaseKey`/`deleteMin`, and then the rest of the library
(`takeWhileMin`, `partition`, `LeftistHeap`, `KeyedPQueue`, `IndexedHeap`);
followed by [`examples/dijkstra.sml`](examples/dijkstra.sml), which runs
Dijkstra's algorithm on one graph four ways -- lazy deletion on `PairingHeap`,
`LeftistHeap` and `KeyedPQueue`, and `decreaseKey` on `IndexedPQueue` -- and
prints identical distances (output is byte-identical under MLton and Poly/ML):

```
Min-heap (IntPQueue) over [5,3,8,1,9,2,7]:
  size                = 7
  findMin             = 1
  takeMin 3           = [1,2,3]
  toSortedList (rest) = [5,7,8,9]
  merge with [0,100]  = [0,5,7,8,9,100]

Max-heap (PairingHeap functor, reversed ordering) over [5,3,8,1,9,2,7]:
  findMin' (i.e. max) = 9
  toSortedList (desc) = [9,8,7,5,3,2,1]

IndexedPQueue (decrease-key, 5 keys):
  peekMin             = (2, 2.25)
  decreaseKey 3 -> 1.0, peekMin = (3, 1.00)
  deleteMin           = (3, 1.00)
  deleteMin           = (2, 2.25)
  deleteMin           = (1, 4.50)
  deleteMin           = (0, 5.00)
  deleteMin           = (4, 7.00)

More PQUEUE operations over [5,3,8,1,9,2,7]:
  takeWhileMin (<= 3) = [1,2,3], rest [5,7,8,9]
  dropMin 5           = [8,9]
  partition even      = [2,8] / [1,3,5,7,9]
  exists (> 8)        = true
  all (> 1)           = false
  foldUnordered (+)   = 35
  equal to a reversed build = true

LeftistHeap (same signature, worst-case O(log n)):
  toSortedList        = [1,2,3,4,5,6,7,8,9]
  invariant           = true

KeyedPQueue (priority, payload), FIFO among equal priorities:
  1  fix build
  1  answer pager
  2  write report
  2  review patch
  3  tidy desk
  urgent              = fix build, answer pager

IndexedHeap (int priorities, fromList / remove):
  size / capacity     = 5 / 6
  remove 2            = 30
  deleteMin           = (1, 10)
  deleteMin           = (3, 20)
  deleteMin           = (0, 40)
  deleteMin           = (5, 50)

Dijkstra from vertex 0 (vertex:distance):
  PairingHeap, lazy deletion   0:0.0  1:7.0  2:9.0  3:20.0  4:20.0  5:11.0  6:unreachable
  LeftistHeap, lazy deletion   0:0.0  1:7.0  2:9.0  3:20.0  4:20.0  5:11.0  6:unreachable
  KeyedPQueue, lazy deletion   0:0.0  1:7.0  2:9.0  3:20.0  4:20.0  5:11.0  6:unreachable
  IndexedPQueue, decreaseKey   0:0.0  1:7.0  2:9.0  3:20.0  4:20.0  5:11.0  6:unreachable
```

## License

MIT. See [LICENSE](LICENSE).
