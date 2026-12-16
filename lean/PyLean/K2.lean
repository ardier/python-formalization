import PyLean.Registry
import PyLean.K2.Props

/-! Separate registry for the v3.14.4 release-GIL prefix. These are not
coverage claims about the upstream 3.15.2 inventory or whole C functions. -/
namespace PyLean.K2
open Registry

def entries : List Entry := [
  { id := "k2-fast-to-native-read-3144", pyFile := "Python/generated_cases.c.h"
    pyFns := ["STORE_FAST", "PyStackRef_XCLOSE", "long_dealloc", "INSTRUMENTED_INSTRUCTION",
      "_Py_call_instrumentation_instruction", "most_significant_bit", "call_one_instrument",
      "cfunction_vectorcall_FASTCALL"]
    statement := "For a local that is empty, an exact int or not released for the last time, direct monitored fall-through to a native reader that leads the j tool mask, with successful boxing and stack space, moves the reference and reaches its load without Python."
    source := "v3.14.4 generated_cases.c.h:11230-11252,7099-7123, instrumentation.c:1404-1454,972-992, methodobject.c:425-452"
    status := .proven, prop := ``L1, thm := some ``l1_proven },
  { id := "k2-fast-gil-3144", pyFile := "Python/ceval_gil.c"
    pyFns := ["STORE_FAST", "INSTRUMENTED_INSTRUCTION", "_Py_call_instrumentation_instruction"]
    statement := "Every GIL schedule for that prefix contains only the owner, for arbitrary pending work and waiters."
    source := "v3.14.4 ceval_macros.h:160-167, ceval_gil.c:327-361,1357-1424"
    status := .proven, prop := ``L2, thm := some ``l2_proven },
  { id := "k2-fast-saved-mask-3144", pyFile := "Python/instrumentation.c"
    pyFns := ["_Py_call_instrumentation_instruction", "call_one_instrument"]
    statement := "After a native i checker returns None, no registered instruction callback below its ID suffices for delivery even with a stale saved mask."
    source := "v3.14.4 instrumentation.c:972-992,1416-1453, generated_cases.c.h:7117-7123"
    status := .proven, prop := ``FromReader, thm := some ``fromReader_proven },
  { id := "k2-fast-last-release-3144", pyFile := "Python/generated_cases.c.h"
    pyFns := ["STORE_FAST", "PyStackRef_XCLOSE", "_Py_Dealloc", "subtype_dealloc",
      "PyObject_ClearWeakRefs", "list_dealloc"]
    statement := "On a synchronous last release down any number of first-released list elements the new value is visible at i on transfer to the finalizer or weakref callback."
    source := "v3.14.4 generated_cases.c.h:11230-11252, object.c:3177-3232, typeobject.c:2694-2715, weakrefobject.c:1075-1083, listobject.c:549-564"
    status := .proven, prop := ``LastRelease, thm := some ``lastRelease_proven }]

end PyLean.K2
