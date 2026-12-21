import java.math.BigInteger;
import java.util.function.Supplier;
import tests.fixtures.small.fixtures.CallbacksRepr;

public class Main {
  // A host that returns a value outside the callback's type. Generated code must stop with an error; returning is the bug.
  static void bad(String name, Supplier<Object> run) {
    try {
      Object r = run.get();
      System.out.println("WRONG " + name + ": returned " + r);
    } catch (RuntimeException e) {
      System.out.println("ok " + name + ": error");
    }
  }

  public static void main(String[] args) {
    bad("u8 256", () -> CallbacksRepr.viaU8(x -> 256L, 0L));
    bad("u8 negative", () -> CallbacksRepr.viaU8(x -> -1L, 0L));
    bad("u8 null", () -> CallbacksRepr.viaU8(x -> null, 0L));
    bad("u16 65536", () -> CallbacksRepr.viaU16(x -> 65536L, 0L));
    bad("u16 negative", () -> CallbacksRepr.viaU16(x -> -1L, 0L));
    bad("u32 2^32", () -> CallbacksRepr.viaU32(x -> 4294967296L, 0L));
    bad("u32 negative", () -> CallbacksRepr.viaU32(x -> -1L, 0L));
    bad("u64 null", () -> CallbacksRepr.viaU64(x -> null, 0L));
    bad("int null", () -> CallbacksRepr.viaInt(x -> null, BigInteger.ZERO));
    bad("char a lone surrogate", () -> CallbacksRepr.viaChar(x -> 0xD800, 97));
    bad("char beyond Unicode", () -> CallbacksRepr.viaChar(x -> 0x110000, 97));
    bad("char negative", () -> CallbacksRepr.viaChar(x -> -1, 97));
    bad("char null", () -> CallbacksRepr.viaChar(x -> null, 97));
    bad("string a lone low surrogate", () -> CallbacksRepr.viaStr(x -> "\udc00", ""));
    bad("string a reversed pair", () -> CallbacksRepr.viaStr(x -> "\ude00\ud83d", ""));
    bad("string a trailing high surrogate", () -> CallbacksRepr.viaStr(x -> "a\ud83d", ""));
  }
}
