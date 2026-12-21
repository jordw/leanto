"""Properties of `leanto review --format json` output (tests/review/run.sh).

The expected English itself is in tests/review/golden (what the renderer
wrote, read by a person). Here: what must hold of any rendering.

  python tests/review/check.py <review.json> [--against <leanto check output>]
"""
import json
import re
import sys

path = sys.argv[1]
data = json.load(open(path))
specs = {s["name"]: s for s in data["specs"]}
fails = []


def check(cond, msg):
    if not cond:
        fails.append(msg)


def eng(name):
    return "\n".join(specs[name]["english"])


# every rendering has English, a Lean statement and a location
for n, s in specs.items():
    check(s["english"], f"{n}: no English")
    check(s["lean"], f"{n}: no Lean")
    check(s["spec_location"].get("line", 0) > 0, f"{n}: no spec location")
    text = eng(n)
    unread = "⟦Lean:" in text
    # the rendering status says what the English contains
    if s["rendering"] == "complete":
        check(not unread, f"{n}: complete, but the English keeps Lean")
        check(not s["fallbacks"], f"{n}: complete, but has fallbacks")
    else:
        check(unread, f"{n}: {s['rendering']}, but the English keeps no Lean")
        check(s["fallbacks"], f"{n}: {s['rendering']}, but lists no fallbacks")
    # no condition is silently dropped: every fallback's text is in the English
    for f in s["fallbacks"]:
        check(f"⟦Lean: {f}⟧" in text, f"{n}: fallback {f!r} is not in the English")
    # the vocabulary flag says whether terminology is in the English
    check(s["with_vocabulary"] == bool(s["vocabulary"]), f"{n}: with_vocabulary disagrees with the vocabulary list")
    check(s["with_vocabulary"] == ("«" in text), f"{n}: with_vocabulary disagrees with the marks in the English")
    # grouping words are balanced: parentheses open and close
    check(text.count("(") == text.count(")"), f"{n}: unbalanced parentheses")

t = data["totals"]
check(t["total"] == len(specs), "totals.total")
for k in ("complete", "partial", "unsupported"):
    check(t[k] == sum(1 for s in specs.values() if s["rendering"] == k), f"totals.{k}")

if "--vocab" in sys.argv:
    # terminology: every «…» in the English is a string an annotation supplied
    # (and nothing the renderer wrote for logic is inside one); an
    # unannotated function shows none; every use of an annotated one shows some
    src = open(sys.argv[sys.argv.index("--vocab") + 1]).read()
    supplied = set(re.findall(r'"([^"]+)"', src))
    for n, s in specs.items():
        text = eng(n)
        marked = re.findall(r"«([^»]*)»", text)
        for m in marked:
            check(m in supplied, f"{n}: «{m}» is not supplied by an annotation")
        check(bool(s["vocabulary"]) == bool(marked), f"{n}: vocabulary list and marks disagree")
    check(not specs["ReviewVocab.Spec.discountPlain"]["vocabulary"], "discountPlain has no terminology")
    # the status tells mechanically complete from complete with terminology
    check(specs["ReviewVocab.Spec.discountPlain"]["rendering"] == "complete" and not specs["ReviewVocab.Spec.discountPlain"]["with_vocabulary"], "discountPlain: complete, no vocabulary")
    check(specs["ReviewVocab.Spec.discountAtMost"]["rendering"] == "complete" and specs["ReviewVocab.Spec.discountAtMost"]["with_vocabulary"], "discountAtMost: complete, with vocabulary")
    check(specs["ReviewVocab.Spec.discountAtMost"]["vocabulary"] == ["discounted price"], "discountAtMost vocabulary")
    # an argument is shown once per use, labelled in order
    t = eng("ReviewVocab.Spec.discountAtMost")
    check("(«original price»: cents «cents»; «discount percentage»: percent «percent»)" in t, "labelled arguments, in order")
    # a half-labelled function labels only what it names, and still shows every argument
    t = eng("ReviewVocab.Spec.halfLabelled")
    check("(«amount»: a «cents»; b)" in t, "half-labelled arguments")
elif "--grammar" in sys.argv:
    # the simplifications (curried implications, grouped binders, one sentence)
    # must not make two different statements read the same
    P = "ReviewGrammar.Spec."
    same = [{"curry2", "curry2Right"}]  # A → B → C and A → (B → C) are one Lean term
    byText = {}
    for n, s in specs.items():
        byText.setdefault(eng(n), set()).add(n[len(P):])
    for text, names in byText.items():
        check(len(names) == 1 or any(names <= g for g in same), f"read the same, but differ in Lean: {sorted(names)}")
    for g in same:
        check(len({eng(P + x) for x in g}) == 1, f"{sorted(g)} are one statement and must read the same")
    # a hypothesis list is joined with 'and'; a compound hypothesis stays in parentheses
    def has(name, *needles):
        for w in needles:
            check(w in eng(P + name), f"{name}: expected {w!r} in\n{eng(P + name)}")
    def lacks(name, *needles):
        for w in needles:
            check(w not in eng(P + name), f"{name}: {w!r} must not appear in\n{eng(P + name)}")
    has("curry2", "if a is less than b and b is less than c, then a is less than c")
    has("curry3", "if a is less than b, b is less than c and c is less than d, then a is less than d")
    has("leftNested", "if (if a is less than b, then b is less than c), then")
    has("leftNestedChain", "if (if a is less than b, then b is less than c) and c is less than d, then")
    has("rightNestedChain", "if a is less than b and (if b is less than c, then c is less than d), then")
    has("hypAnd", "if (both a is less than b and b is less than c), then")
    has("hypOr", "if (a is less than b or b is less than c, or both), then")
    has("hypAndThenMore", "if (both a is less than b and b is less than c) and c is less than d, then")
    has("hypNot", "if (it is not the case that a is less than b), then")
    has("notHypChain", "it is not the case that (if a is less than b, then b is at most a)")
    has("andOfImps", "both (if a is less than b, then b is less than c) and a is less than 9")
    has("conclAnd", "if a is less than b and b is less than c, then both a is less than c and a is less than 9")
    has("conclIff", "then (b is less than c if and only if a is less than c)")
    has("conclOr", "then (a is less than c or a is less than 9, or both)")
    has("conclForall", "if a is less than 5, then for every b")
    has("namedFirst", "(call this h)"); has("namedLast", "(call this h)")
    # binders: one run per type, never across another type
    has("bindersNat2", "p and q (non-negative integers)")
    has("bindersNat3", "p, q and r (non-negative integers)")
    has("bindersMixed", "a (a non-negative integer), s (a string) and b (a non-negative integer)")
    has("bindersMixedRuns", "a and b (non-negative integers), s and t (strings), and c (a non-negative integer)")
    has("bindersNatInt", "a (a non-negative integer) and b (an integer)")
    has("bindersNamed", "u and v (each a Pt)")
    has("bindersListsOfNamed", "l (a list of Pt values)")
    has("bindersLists", "l and m (lists of non-negative integers)")
    has("bindersShadow", "x and x₂ (non-negative integers)")
    has("bindersStrings", "flag and userId (strings), and p and q (non-negative integers)")
    # existentials: grouped only when consecutive and of one type; a witness still says what it depends on
    has("exPair", "here exist a and b", "not necessarily different")
    has("exTriple", "here exist a, b and c")
    has("exAfterForall", "may depend on x"); has("forallThenExPair", "may depend on c")
    has("exPairThenForall", "cannot depend")
    lacks("exPairSeparate", "here exist ")
    lacks("exAroundForall", "here exist ")
    has("exAroundForall", "cannot depend", "may depend on a, c")
    # layout: one sentence when it fits, never a lone "If" or "then" line
    check(len(specs[P + "fitsOneSentence"]["english"]) == 1, "fitsOneSentence is one line")
    for n in ("tooLongConclusion", "tooLongHypotheses", "tooLongOneHypothesis", "tooLongBoth"):
        check(len(specs[P + n]["english"]) > 1, f"{n}: expected a layout")
    for n, s in specs.items():
        for l in s["english"]:
            check(l.strip() not in ("If", "then", "if"), f"{n}: a lone {l.strip()!r} line")
        if len(s["english"]) == 1:
            check(len(s["english"][0]) <= 181, f"{n}: one line, but longer than a sentence may be")
elif "--against" in sys.argv:
    # rendering covers exactly the specs the checker lists, with its status
    out = open(sys.argv[sys.argv.index("--against") + 1]).read()
    listed = {}
    for m in re.finditer(r"^(?:ok  |FAIL) (\S+): (.*?)(?: \(\S+\))?$", out, re.M):
        listed[m.group(1)] = m.group(2)
    check(listed, "leanto check listed no specs")
    check(set(listed) == set(specs), f"specs differ: {sorted(set(listed) ^ set(specs))}")
    for n, s in specs.items():
        if n in listed:
            check(listed[n] == s["proof_status_text"], f"{n}: proof status {s['proof_status_text']!r} vs check {listed[n]!r}")
else:
    # fixtures: the proof status is the existing machinery's
    check(specs["Review.Spec.provedExample"]["proof_status"] == "proved", "provedExample is proved")
    for n, s in specs.items():
        if n != "Review.Spec.provedExample":
            check(s["proof_status"] == "unproved", f"{n}: unproved expected")

    # statements that differ in Lean must read differently
    pairs = [
        ("leDir", "leReversed"), ("leDir", "geDir"), ("leDir", "ltDir"), ("ltDir", "gtDir"),
        ("geDir", "gtDir"), ("leDir", "neDir"), ("leDir", "notLe"),
        ("impLeft", "impRight"),
        ("notAnd", "andNots"), ("notOr", "orNots"), ("notAnd", "notOr"), ("andNots", "orNots"),
        ("andOrMix", "andOrMix2"), ("andThree", "orThree"),
        ("forallExists", "existsForall"), ("existsForallExists", "altThree"),
        ("boolTrue", "boolFalse"), ("boolTrue", "propNotBool"),
        ("shadowForall", "shadowExists"), ("natSub", "intSub"), ("natDiv", "intDiv"),
        ("memExists", "memForall"), ("andOrMix", "orThree"),
    ]
    for a, b in pairs:
        check(eng("Review.Spec." + a) != eng("Review.Spec." + b), f"{a} and {b} read the same")
    # statements the same in Lean read the same
    check(eng("Review.Spec.impRight") == eng("Review.Spec.impChain"), "impRight and impChain are one statement")

    def has(name, *needles):
        for w in needles:
            check(w in eng("Review.Spec." + name), f"{name}: expected {w!r} in\n{eng('Review.Spec.' + name)}")

    def lacks(name, *needles):
        for w in needles:
            check(w not in eng("Review.Spec." + name), f"{name}: {w!r} must not appear")

    # structure, not wording: what each distinction is made of
    has("leReversed", "b is at most a")
    has("geDir", "is at least"); lacks("geDir", "at most")
    has("ltDir", "less than"); has("gtDir", "greater than")
    has("natSub", "minus", "or 0 if"); lacks("natSub", " - ")
    has("natDiv", "rounded down", "0 if b is 0"); lacks("natDiv", " / ")
    has("natMod", "remainder")
    has("intSub", " - ")
    has("intDiv", "⟦Lean:")
    has("existsForall", "cannot depend"); has("forallExists", "may depend on x")
    has("shadowForall", "x₂"); check(specs["Review.Spec.shadowForall"]["notes"], "shadowForall: no note")
    has("boolTrue", "is true"); has("boolFalse", "is false")
    has("notAnd", "it is not the case that (both"); has("andNots", "both (it is not the case")
    has("impLeft", "if (if")
    has("rankOrder", "⟦Lean:"); check(specs["Review.Spec.rankOrder"]["rendering"] == "unsupported", "rankOrder unsupported")
    check(specs["Review.Spec.wholeUnread"]["rendering"] == "unsupported", "wholeUnread unsupported")
    check(specs["Review.Spec.iteInside"]["rendering"] == "partial", "iteInside partial")
    check(specs["Review.Spec.leDir"]["rendering"] == "complete", "leDir complete")

if fails:
    print("\n".join(fails), file=sys.stderr)
    sys.exit(1)
print(f"ok: {len(specs)} specs checked")
