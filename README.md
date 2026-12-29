# sml-pqueue

[![CI](https://github.com/sjqtentacles/sml-pqueue/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqtentacles/sml-pqueue/actions/workflows/ci.yml)

A purely functional priority queue for Standard ML, implemented as a pairing
heap and parameterised over an element ordering.

The queue is a min-queue (`findMin`/`deleteMin` return the smallest element
under your `compare`). It is persistent -- every operation returns a new queue
and leaves its argument unchanged -- and keeps duplicates (it is a multiset).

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

## Indexed priority queue (decrease-key)

A pairing heap cannot lower an existing element's priority without node
handles, which is exactly the operation Dijkstra's and Prim's algorithms need.
`IndexedPQueue` covers that case: an integer-keyed binary heap over `[0, n)`
with `O(log n)` `insert`, `decreaseKey`, and `deleteMin`. Unlike the persistent
pairing heap it is **ephemeral** (backed by mutable arrays), and priorities are
`real`.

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

## Example

`make example` builds and runs [`examples/demo.sml`](examples/demo.sml), which
drives the `IntPQueue` min-heap, a max-heap instantiated from the same
`PairingHeap` functor with a reversed ordering, and an `IndexedPQueue` through
`insert`/`decreaseKey`/`deleteMin` (output is byte-identical under MLton and
Poly/ML):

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
```

## License

MIT. See [LICENSE](LICENSE).
