/-!
# Ruby: the constants a generated root module must not be named

In a module of its own, so that `leanto init` refuses such a name without
building the whole Ruby backend.
-/

namespace Leanto.Backend.Ruby

/-- Top-level constants of Ruby (3.4, with `json` and `set` loaded) and of
the standard libraries a host commonly loads. A generated module of one of
these names would reopen it: `module Comparable` adds the library's
functions to every Integer and String, `module Data` fails to load. -/
def rubyCoreConsts : List String := [
  "ARGF", "ARGV", "ArgumentError", "Array", "BasicObject", "Binding", "Class", "ClosedQueueError",
  "Comparable", "Complex", "ConditionVariable", "Data", "DidYouMean", "Dir", "ENV", "EOFError",
  "Encoding", "EncodingError", "Enumerable", "Enumerator", "Errno", "ErrorHighlight", "Exception",
  "FalseClass", "Fiber", "FiberError", "File", "FileTest", "Float", "FloatDomainError",
  "FrozenError", "GC", "Gem", "Hash", "IO", "IOError", "IndexError", "Integer", "Interrupt", "JSON",
  "Kernel", "KeyError", "LoadError", "LocalJumpError", "Marshal", "MatchData", "Math", "Method",
  "Module", "Monitor", "MonitorMixin", "Mutex", "NameError", "NilClass", "NoMatchingPatternError",
  "NoMatchingPatternKeyError", "NoMemoryError", "NoMethodError", "NotImplementedError", "Numeric",
  "Object", "ObjectSpace", "Proc", "Process", "Queue", "Ractor", "Random", "Range", "RangeError",
  "Rational", "RbConfig", "Refinement", "Regexp", "RegexpError", "RubyVM", "RuntimeError",
  "ScriptError", "SecurityError", "Set", "Signal", "SignalException", "SizedQueue", "SortedSet",
  "StandardError", "StopIteration", "String", "Struct", "Symbol", "SyntaxError", "SyntaxSuggest",
  "SystemCallError", "SystemExit", "SystemStackError", "Thread", "ThreadError", "ThreadGroup", "Time",
  "TracePoint", "TrueClass", "TypeError", "UnboundMethod", "UncaughtThrowError", "UnicodeNormalize",
  "Warning", "ZeroDivisionError",
  -- standard libraries
  "BigDecimal", "Benchmark", "CGI", "CSV", "Coverage", "Date", "DateTime", "Digest", "ERB", "Etc",
  "FileUtils", "Find", "Forwardable", "IPAddr", "Logger", "Net", "Observable", "Open3", "OpenSSL",
  "OpenStruct", "OptionParser", "PP", "Pathname", "Prism", "PStore", "Psych", "Ractor", "Readline",
  "Ripper", "SecureRandom", "Shellwords", "Singleton", "Socket", "StringIO", "StringScanner",
  "Tempfile", "Timeout", "TSort", "URI", "WeakRef", "YAML", "Zlib",
  -- the runtime's own
  "Leanto"]

end Leanto.Backend.Ruby
