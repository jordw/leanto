package main

import (
	"fmt"
	"math"
	"strconv"
	"strings"

	"leanto.gen/rt"
	cb "leanto.gen/tests/fixtures/small/fixtures/callbacksrepr"
)

var _ = math.MaxInt64

// the same lines as Answers.lean: a character is its code point, a string its length and code points
func cpsStr(s string) string {
	var ps []string
	n := 0
	for _, r := range s {
		ps = append(ps, strconv.Itoa(int(r)))
		n++
	}
	return strconv.Itoa(n) + ":" + strings.Join(ps, ",")
}

func showNat(x rt.Nat) string { return x.String() }
func showInt(x rt.Int) string { return x.String() }
func showU8(x uint8) string { return fmt.Sprint(x) }
func showU16(x uint16) string { return fmt.Sprint(x) }
func showU32(x uint32) string { return fmt.Sprint(x) }
func showU64(x uint64) string { return fmt.Sprint(x) }
func showChar(x rune) string { return strconv.Itoa(int(x)) }
func showStr(x string) string { return cpsStr(x) }
func showBool(x bool) string { return strconv.FormatBool(x) }

func main() {
	fmt.Println("viaNat id " + showNat(rt.NatOf(0)) + " -> " + showNat(cb.ViaNat(func(x rt.Nat) rt.Nat { return x }, rt.NatOf(0))))
	fmt.Println("viaNat id " + showNat(rt.NatOf(18446744073709551615)) + " -> " + showNat(cb.ViaNat(func(x rt.Nat) rt.Nat { return x }, rt.NatOf(18446744073709551615))))
	fmt.Println("viaNat id " + showNat(rt.NatOf(9007199254740993)) + " -> " + showNat(cb.ViaNat(func(x rt.Nat) rt.Nat { return x }, rt.NatOf(9007199254740993))))
	fmt.Println("viaNat k " + showNat(rt.NatOf(1)) + " -> " + showNat(cb.ViaNat(func(rt.Nat) rt.Nat { return rt.NatOf(18446744073709551615) }, rt.NatOf(1))))
	fmt.Println("viaInt id " + showInt(rt.IntOf(0)) + " -> " + showInt(cb.ViaInt(func(x rt.Int) rt.Int { return x }, rt.IntOf(0))))
	fmt.Println("viaInt id " + showInt(rt.IntOf(-1)) + " -> " + showInt(cb.ViaInt(func(x rt.Int) rt.Int { return x }, rt.IntOf(-1))))
	fmt.Println("viaInt id " + showInt(rt.IntOf(math.MinInt64)) + " -> " + showInt(cb.ViaInt(func(x rt.Int) rt.Int { return x }, rt.IntOf(math.MinInt64))))
	fmt.Println("viaInt id " + showInt(rt.IntOf(9223372036854775807)) + " -> " + showInt(cb.ViaInt(func(x rt.Int) rt.Int { return x }, rt.IntOf(9223372036854775807))))
	fmt.Println("viaInt k " + showInt(rt.IntOf(0)) + " -> " + showInt(cb.ViaInt(func(rt.Int) rt.Int { return rt.IntOf(-5) }, rt.IntOf(0))))
	fmt.Println("viaInt k " + showInt(rt.IntOf(-3)) + " -> " + showInt(cb.ViaInt(func(rt.Int) rt.Int { return rt.IntOf(math.MinInt64) }, rt.IntOf(-3))))
	fmt.Println("viaU8 id " + showU8(uint8(0)) + " -> " + showU8(cb.ViaU8(func(x uint8) uint8 { return x }, uint8(0))))
	fmt.Println("viaU8 id " + showU8(uint8(255)) + " -> " + showU8(cb.ViaU8(func(x uint8) uint8 { return x }, uint8(255))))
	fmt.Println("viaU8 k " + showU8(uint8(1)) + " -> " + showU8(cb.ViaU8(func(uint8) uint8 { return uint8(255) }, uint8(1))))
	fmt.Println("viaU16 id " + showU16(uint16(0)) + " -> " + showU16(cb.ViaU16(func(x uint16) uint16 { return x }, uint16(0))))
	fmt.Println("viaU16 id " + showU16(uint16(65535)) + " -> " + showU16(cb.ViaU16(func(x uint16) uint16 { return x }, uint16(65535))))
	fmt.Println("viaU16 k " + showU16(uint16(1)) + " -> " + showU16(cb.ViaU16(func(uint16) uint16 { return uint16(65535) }, uint16(1))))
	fmt.Println("viaU32 id " + showU32(uint32(0)) + " -> " + showU32(cb.ViaU32(func(x uint32) uint32 { return x }, uint32(0))))
	fmt.Println("viaU32 id " + showU32(uint32(4294967295)) + " -> " + showU32(cb.ViaU32(func(x uint32) uint32 { return x }, uint32(4294967295))))
	fmt.Println("viaU32 k " + showU32(uint32(1)) + " -> " + showU32(cb.ViaU32(func(uint32) uint32 { return uint32(4294967295) }, uint32(1))))
	fmt.Println("viaU64 id " + showU64(uint64(0)) + " -> " + showU64(cb.ViaU64(func(x uint64) uint64 { return x }, uint64(0))))
	fmt.Println("viaU64 id " + showU64(uint64(9223372036854775808)) + " -> " + showU64(cb.ViaU64(func(x uint64) uint64 { return x }, uint64(9223372036854775808))))
	fmt.Println("viaU64 id " + showU64(uint64(18446744073709551615)) + " -> " + showU64(cb.ViaU64(func(x uint64) uint64 { return x }, uint64(18446744073709551615))))
	fmt.Println("viaU64 k " + showU64(uint64(0)) + " -> " + showU64(cb.ViaU64(func(uint64) uint64 { return uint64(18446744073709551615) }, uint64(0))))
	fmt.Println("viaU64 k " + showU64(uint64(18446744073709551615)) + " -> " + showU64(cb.ViaU64(func(uint64) uint64 { return uint64(0) }, uint64(18446744073709551615))))
	fmt.Println("viaChar id " + showChar(rune(97)) + " -> " + showChar(cb.ViaChar(func(x rune) rune { return x }, rune(97))))
	fmt.Println("viaChar id " + showChar(rune(55295)) + " -> " + showChar(cb.ViaChar(func(x rune) rune { return x }, rune(55295))))
	fmt.Println("viaChar id " + showChar(rune(57344)) + " -> " + showChar(cb.ViaChar(func(x rune) rune { return x }, rune(57344))))
	fmt.Println("viaChar id " + showChar(rune(65535)) + " -> " + showChar(cb.ViaChar(func(x rune) rune { return x }, rune(65535))))
	fmt.Println("viaChar id " + showChar(rune(65536)) + " -> " + showChar(cb.ViaChar(func(x rune) rune { return x }, rune(65536))))
	fmt.Println("viaChar id " + showChar(rune(128512)) + " -> " + showChar(cb.ViaChar(func(x rune) rune { return x }, rune(128512))))
	fmt.Println("viaChar id " + showChar(rune(1114111)) + " -> " + showChar(cb.ViaChar(func(x rune) rune { return x }, rune(1114111))))
	fmt.Println("viaChar k " + showChar(rune(97)) + " -> " + showChar(cb.ViaChar(func(rune) rune { return rune(128512) }, rune(97))))
	fmt.Println("viaChar k " + showChar(rune(128512)) + " -> " + showChar(cb.ViaChar(func(rune) rune { return rune(97) }, rune(128512))))
	fmt.Println("viaChar k " + showChar(rune(128512)) + " -> " + showChar(cb.ViaChar(func(rune) rune { return rune(1114111) }, rune(128512))))
	fmt.Println("viaStr id " + showStr("") + " -> " + showStr(cb.ViaStr(func(x string) string { return x }, "")))
	fmt.Println("viaStr id " + showStr("\U000000e9") + " -> " + showStr(cb.ViaStr(func(x string) string { return x }, "\U000000e9")))
	fmt.Println("viaStr id " + showStr("\U0001f600\U00000078") + " -> " + showStr(cb.ViaStr(func(x string) string { return x }, "\U0001f600\U00000078")))
	fmt.Println("viaStr id " + showStr("\U00000061\U00000000\U00000062") + " -> " + showStr(cb.ViaStr(func(x string) string { return x }, "\U00000061\U00000000\U00000062")))
	fmt.Println("viaStr id " + showStr("\U000000ff\U0001f600\U0000ffff") + " -> " + showStr(cb.ViaStr(func(x string) string { return x }, "\U000000ff\U0001f600\U0000ffff")))
	fmt.Println("viaStr k " + showStr("\U00000061\U00000062\U00000063") + " -> " + showStr(cb.ViaStr(func(string) string { return "" }, "\U00000061\U00000062\U00000063")))
	fmt.Println("viaStr k " + showStr("") + " -> " + showStr(cb.ViaStr(func(string) string { return "\U0001f600" }, "")))
	fmt.Println("viaStr k " + showStr("\U0001f600") + " -> " + showStr(cb.ViaStr(func(string) string { return "\U00000061\U00000062\U00000063" }, "\U0001f600")))
	fmt.Println("viaBool id " + showBool(true) + " -> " + showBool(cb.ViaBool(func(x bool) bool { return x }, true)))
	fmt.Println("viaBool id " + showBool(false) + " -> " + showBool(cb.ViaBool(func(x bool) bool { return x }, false)))
	fmt.Println("viaBool k " + showBool(true) + " -> " + showBool(cb.ViaBool(func(bool) bool { return false }, true)))
	fmt.Println("viaBool k " + showBool(false) + " -> " + showBool(cb.ViaBool(func(bool) bool { return true }, false)))
}
