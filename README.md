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
| `deleteMin : queue -> (Elem.t * queue) option` | Pop the smallest element. |
| `merge : queue * queue -> queue` | Meld two queues. |
| `fromList : Elem.t list -> queue` | Build from a list. |
| `toSortedList : queue -> Elem.t list` | Drain into ascending order. |

## License

MIT. See [LICENSE](LICENSE).
