import java.math.BigInteger;
import java.util.stream.Collectors;
import tests.fixtures.small.fixtures.CallbacksRepr;

public class Main {
  // the same lines as Answers.lean: a character is its code point, a string its length and code points
  static String showStr(String s) {
    return s.codePointCount(0, s.length()) + ":" + s.codePoints().mapToObj(Integer::toString).collect(Collectors.joining(","));
  }
  static String show(Object x) {
    if (x instanceof String s) return showStr(s);
    if (x instanceof Long l && l < 0) return Long.toUnsignedString(l);
    return x.toString();
  }

  public static void main(String[] args) {
    System.out.println("viaNat id " + show(new BigInteger("0")) + " -> " + show(CallbacksRepr.viaNat(x -> x, new BigInteger("0"))));
    System.out.println("viaNat id " + show(new BigInteger("18446744073709551615")) + " -> " + show(CallbacksRepr.viaNat(x -> x, new BigInteger("18446744073709551615"))));
    System.out.println("viaNat id " + show(new BigInteger("9007199254740993")) + " -> " + show(CallbacksRepr.viaNat(x -> x, new BigInteger("9007199254740993"))));
    System.out.println("viaNat k " + show(new BigInteger("1")) + " -> " + show(CallbacksRepr.viaNat(x -> new BigInteger("18446744073709551615"), new BigInteger("1"))));
    System.out.println("viaInt id " + show(new BigInteger("0")) + " -> " + show(CallbacksRepr.viaInt(x -> x, new BigInteger("0"))));
    System.out.println("viaInt id " + show(new BigInteger("-1")) + " -> " + show(CallbacksRepr.viaInt(x -> x, new BigInteger("-1"))));
    System.out.println("viaInt id " + show(new BigInteger("-9223372036854775808")) + " -> " + show(CallbacksRepr.viaInt(x -> x, new BigInteger("-9223372036854775808"))));
    System.out.println("viaInt id " + show(new BigInteger("9223372036854775807")) + " -> " + show(CallbacksRepr.viaInt(x -> x, new BigInteger("9223372036854775807"))));
    System.out.println("viaInt k " + show(new BigInteger("0")) + " -> " + show(CallbacksRepr.viaInt(x -> new BigInteger("-5"), new BigInteger("0"))));
    System.out.println("viaInt k " + show(new BigInteger("-3")) + " -> " + show(CallbacksRepr.viaInt(x -> new BigInteger("-9223372036854775808"), new BigInteger("-3"))));
    System.out.println("viaU8 id " + show(0L) + " -> " + show(CallbacksRepr.viaU8(x -> x, 0L)));
    System.out.println("viaU8 id " + show(255L) + " -> " + show(CallbacksRepr.viaU8(x -> x, 255L)));
    System.out.println("viaU8 k " + show(1L) + " -> " + show(CallbacksRepr.viaU8(x -> 255L, 1L)));
    System.out.println("viaU16 id " + show(0L) + " -> " + show(CallbacksRepr.viaU16(x -> x, 0L)));
    System.out.println("viaU16 id " + show(65535L) + " -> " + show(CallbacksRepr.viaU16(x -> x, 65535L)));
    System.out.println("viaU16 k " + show(1L) + " -> " + show(CallbacksRepr.viaU16(x -> 65535L, 1L)));
    System.out.println("viaU32 id " + show(0L) + " -> " + show(CallbacksRepr.viaU32(x -> x, 0L)));
    System.out.println("viaU32 id " + show(4294967295L) + " -> " + show(CallbacksRepr.viaU32(x -> x, 4294967295L)));
    System.out.println("viaU32 k " + show(1L) + " -> " + show(CallbacksRepr.viaU32(x -> 4294967295L, 1L)));
    System.out.println("viaU64 id " + show(Long.parseUnsignedLong("0")) + " -> " + show(CallbacksRepr.viaU64(x -> x, Long.parseUnsignedLong("0"))));
    System.out.println("viaU64 id " + show(Long.parseUnsignedLong("9223372036854775808")) + " -> " + show(CallbacksRepr.viaU64(x -> x, Long.parseUnsignedLong("9223372036854775808"))));
    System.out.println("viaU64 id " + show(Long.parseUnsignedLong("18446744073709551615")) + " -> " + show(CallbacksRepr.viaU64(x -> x, Long.parseUnsignedLong("18446744073709551615"))));
    System.out.println("viaU64 k " + show(Long.parseUnsignedLong("0")) + " -> " + show(CallbacksRepr.viaU64(x -> Long.parseUnsignedLong("18446744073709551615"), Long.parseUnsignedLong("0"))));
    System.out.println("viaU64 k " + show(Long.parseUnsignedLong("18446744073709551615")) + " -> " + show(CallbacksRepr.viaU64(x -> Long.parseUnsignedLong("0"), Long.parseUnsignedLong("18446744073709551615"))));
    System.out.println("viaChar id " + show(97) + " -> " + show(CallbacksRepr.viaChar(x -> x, 97)));
    System.out.println("viaChar id " + show(55295) + " -> " + show(CallbacksRepr.viaChar(x -> x, 55295)));
    System.out.println("viaChar id " + show(57344) + " -> " + show(CallbacksRepr.viaChar(x -> x, 57344)));
    System.out.println("viaChar id " + show(65535) + " -> " + show(CallbacksRepr.viaChar(x -> x, 65535)));
    System.out.println("viaChar id " + show(65536) + " -> " + show(CallbacksRepr.viaChar(x -> x, 65536)));
    System.out.println("viaChar id " + show(128512) + " -> " + show(CallbacksRepr.viaChar(x -> x, 128512)));
    System.out.println("viaChar id " + show(1114111) + " -> " + show(CallbacksRepr.viaChar(x -> x, 1114111)));
    System.out.println("viaChar k " + show(97) + " -> " + show(CallbacksRepr.viaChar(x -> 128512, 97)));
    System.out.println("viaChar k " + show(128512) + " -> " + show(CallbacksRepr.viaChar(x -> 97, 128512)));
    System.out.println("viaChar k " + show(128512) + " -> " + show(CallbacksRepr.viaChar(x -> 1114111, 128512)));
    System.out.println("viaStr id " + show("") + " -> " + show(CallbacksRepr.viaStr(x -> x, "")));
    System.out.println("viaStr id " + show("\u00e9") + " -> " + show(CallbacksRepr.viaStr(x -> x, "\u00e9")));
    System.out.println("viaStr id " + show("\ud83d\ude00\u0078") + " -> " + show(CallbacksRepr.viaStr(x -> x, "\ud83d\ude00\u0078")));
    System.out.println("viaStr id " + show("\u0061\u0000\u0062") + " -> " + show(CallbacksRepr.viaStr(x -> x, "\u0061\u0000\u0062")));
    System.out.println("viaStr id " + show("\u00ff\ud83d\ude00\uffff") + " -> " + show(CallbacksRepr.viaStr(x -> x, "\u00ff\ud83d\ude00\uffff")));
    System.out.println("viaStr k " + show("\u0061\u0062\u0063") + " -> " + show(CallbacksRepr.viaStr(x -> "", "\u0061\u0062\u0063")));
    System.out.println("viaStr k " + show("") + " -> " + show(CallbacksRepr.viaStr(x -> "\ud83d\ude00", "")));
    System.out.println("viaStr k " + show("\ud83d\ude00") + " -> " + show(CallbacksRepr.viaStr(x -> "\u0061\u0062\u0063", "\ud83d\ude00")));
    System.out.println("viaBool id " + show(true) + " -> " + show(CallbacksRepr.viaBool(x -> x, true)));
    System.out.println("viaBool id " + show(false) + " -> " + show(CallbacksRepr.viaBool(x -> x, false)));
    System.out.println("viaBool k " + show(true) + " -> " + show(CallbacksRepr.viaBool(x -> false, true)));
    System.out.println("viaBool k " + show(false) + " -> " + show(CallbacksRepr.viaBool(x -> true, false)));
  }
}
