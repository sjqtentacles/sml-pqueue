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
