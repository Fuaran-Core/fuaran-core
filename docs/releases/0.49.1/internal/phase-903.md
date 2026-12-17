- **Deep values are read, written and checked without exhausting the stack** (Phase 903, DECISIONS.md D319;
  `Fuaran.Core.Idl`, `Fuaran.Core.Idl.Codegen`) — class **internal**: no `api/` row, wire byte, refusal or printed
  text moves. The encoder, `Decode`'s ordinary and strict readers, the check's walk over a declared value and the
  generator's value and literal printers each ran a frame of the machine stack per level of a value: a value about
  140 levels deep ended the process on a one-megabyte stack in Debug, and a document within the reader's 512-level
  cap did so at 119. They now run on a stack in the heap, so a value 10,000 levels deep is written, checked as a
  declared default and printed by both backends on a one-megabyte thread, and a 512-level document is read, both
  ways, on a 256-kilobyte one, Debug and Release. The omit-at-default test compares a value with its default without
  recursion, as F#'s equality compares it. A printed value's text is composed once rather than copied at each
  level, so printing a 10,000-deep value takes a fifth of a second, not several. At an ordinary depth each walk
  allocates more (a quarter to a half) and takes longer (see D319).
