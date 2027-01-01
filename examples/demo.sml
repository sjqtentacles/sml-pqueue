(* demo.sml - the persistent pairing-heap priority queue (the ready-made
   IntPQueue min-heap, and the same PairingHeap functor instantiated with a
   reversed ordering for a max-heap), plus the ephemeral IndexedPQueue used
   for Dijkstra/Prim-style decrease-key algorithms. Deterministic: identical
   output on every run and both compilers. *)

structure Q = IntPQueue

structure MaxOrder : ORDERED =
struct
  type t = int
  fun compare (a, b) = Int.compare (b, a)   (* reversed => max-heap *)
end
structure MaxQ = PairingHeap (MaxOrder)

fun fmtR n r =
  let val r = if Real.== (r, 0.0) then 0.0 else r
  in Real.fmt (StringCvt.FIX (SOME n)) r end

fun showKP NONE = "NONE"
  | showKP (SOME (k, p)) = "(" ^ Int.toString k ^ ", " ^ fmtR 2 p ^ ")"

val () = print "Min-heap (IntPQueue) over [5,3,8,1,9,2,7]:\n"
val q = Q.fromList [5, 3, 8, 1, 9, 2, 7]
val () = print ("  size                = " ^ Int.toString (Q.size q) ^ "\n")
val () = print ("  findMin             = " ^ Int.toString (Q.findMin' q) ^ "\n")
val (top3, q') = Q.takeMin 3 q
val () = print ("  takeMin 3           = [" ^ String.concatWith "," (List.map Int.toString top3) ^ "]\n")
val () = print ("  toSortedList (rest) = [" ^ String.concatWith "," (List.map Int.toString (Q.toSortedList q')) ^ "]\n")
val merged = Q.merge (q', Q.fromList [0, 100])
val () = print ("  merge with [0,100]  = [" ^ String.concatWith "," (List.map Int.toString (Q.toSortedList merged)) ^ "]\n")

val () = print "\nMax-heap (PairingHeap functor, reversed ordering) over [5,3,8,1,9,2,7]:\n"
val mq = MaxQ.fromList [5, 3, 8, 1, 9, 2, 7]
val () = print ("  findMin' (i.e. max) = " ^ Int.toString (MaxQ.findMin' mq) ^ "\n")
val () = print ("  toSortedList (desc) = [" ^ String.concatWith "," (List.map Int.toString (MaxQ.toSortedList mq)) ^ "]\n")

val () = print "\nIndexedPQueue (decrease-key, 5 keys):\n"
val iq = IndexedPQueue.make 5
val () = IndexedPQueue.insert iq 0 5.0
val () = IndexedPQueue.insert iq 1 4.5
val () = IndexedPQueue.insert iq 2 2.25
val () = IndexedPQueue.insert iq 3 9.0
val () = IndexedPQueue.insert iq 4 7.0
val () = print ("  peekMin             = " ^ showKP (IndexedPQueue.peekMin iq) ^ "\n")
val () = IndexedPQueue.decreaseKey iq 3 1.0
val () = print ("  decreaseKey 3 -> 1.0, peekMin = " ^ showKP (IndexedPQueue.peekMin iq) ^ "\n")
fun drain () =
  case IndexedPQueue.deleteMin iq of
      NONE => ()
    | some => (print ("  deleteMin           = " ^ showKP some ^ "\n"); drain ())
val () = drain ()

(* ---- the rest of the PQUEUE interface ---- *)

fun showInts xs = "[" ^ String.concatWith "," (List.map Int.toString xs) ^ "]"

val () = print "\nMore PQUEUE operations over [5,3,8,1,9,2,7]:\n"
val (due, later) = Q.takeWhileMin (fn x => x <= 3) q
val () = print ("  takeWhileMin (<= 3) = " ^ showInts due ^ ", rest "
                ^ showInts (Q.toSortedList later) ^ "\n")
val () = print ("  dropMin 5           = " ^ showInts (Q.toSortedList (Q.dropMin 5 q)) ^ "\n")
val (evens, odds) = Q.partition (fn x => x mod 2 = 0) q
val () = print ("  partition even      = " ^ showInts (Q.toSortedList evens) ^ " / "
                ^ showInts (Q.toSortedList odds) ^ "\n")
val () = print ("  exists (> 8)        = " ^ Bool.toString (Q.exists (fn x => x > 8) q) ^ "\n")
val () = print ("  all (> 1)           = " ^ Bool.toString (Q.all (fn x => x > 1) q) ^ "\n")
val () = print ("  foldUnordered (+)   = " ^ Int.toString (Q.foldUnordered (op +) 0 q) ^ "\n")
val () = print ("  equal to a reversed build = "
                ^ Bool.toString (Q.equal (q, Q.fromList [7, 2, 9, 1, 8, 3, 5])) ^ "\n")

(* LeftistHeap implements the same signature with worst-case bounds. *)
structure LQ = LeftistHeap (IntOrder)
val () = print "\nLeftistHeap (same signature, worst-case O(log n)):\n"
val lq = LQ.insertList ([4, 6], LQ.fromList [5, 3, 8, 1, 9, 2, 7])
val () = print ("  toSortedList        = " ^ showInts (LQ.toSortedList lq) ^ "\n")
val () = print ("  invariant           = " ^ Bool.toString (LQ.invariant lq) ^ "\n")

(* KeyedPQueue: priorities with a payload of any type, FIFO among ties. *)
structure Jobs = KeyedPQueue (IntOrder)
val () = print "\nKeyedPQueue (priority, payload), FIFO among equal priorities:\n"
val jobs = Jobs.fromList [(2, "write report"), (1, "fix build"), (2, "review patch"),
                          (1, "answer pager"), (3, "tidy desk")]
val () = List.app (fn (p, job) => print ("  " ^ Int.toString p ^ "  " ^ job ^ "\n"))
                  (Jobs.toSortedList jobs)
val (urgent, _) = Jobs.takeWhileMin (fn (p, _) => p = 1) jobs
val () = print ("  urgent              = " ^ String.concatWith ", " (List.map #2 urgent) ^ "\n")

(* IndexedHeap: the indexed queue over any ordered priority type. *)
structure IH = IndexedHeap (IntOrder)
val () = print "\nIndexedHeap (int priorities, fromList / remove):\n"
val ih = IH.fromList 6 [(0, 40), (1, 10), (2, 30), (3, 20), (5, 50)]
val () = print ("  size / capacity     = " ^ Int.toString (IH.size ih) ^ " / "
                ^ Int.toString (IH.capacity ih) ^ "\n")
val () = print ("  remove 2            = "
                ^ (case IH.remove ih 2 of SOME p => Int.toString p | NONE => "NONE") ^ "\n")
fun drainInt () =
  case IH.deleteMin ih of
      NONE => ()
    | SOME (k, p) => (print ("  deleteMin           = (" ^ Int.toString k ^ ", "
                             ^ Int.toString p ^ ")\n"); drainInt ())
val () = drainInt ()
