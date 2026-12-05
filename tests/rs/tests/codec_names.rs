//! Fields named as the generated codecs' own variables (`out`, `v`, `j`, `o`,
//! `path`, `e_a`, `f0`, `f1`: Fixtures/CodecNames.lean): Lean's encoding of
//! `samples k` (tests/vectors/codecnames.json) decodes to the value the
//! generated `samples` builds, and that value encodes to Lean's text.

use fixtures::fixtures::codec_names::{frame_codec, samples, sink_codec, wrap_codec};
use leanto_rs_tests::{nat, s, vectors};

#[test]
fn fields_named_as_codec_variables() {
    let v = vectors("codecnames.json");
    let cases = v.as_array().expect("an array");
    assert_eq!(cases.len(), 4);
    for c in cases {
        let k = s(c, "k");
        let (frame, wrap) = samples(nat(k));
        assert_eq!(frame_codec().decode(s(c, "frame")), Ok(frame.clone()), "k = {k}: decode Frame");
        assert_eq!(frame_codec().encode(&frame), s(c, "frame"), "k = {k}: encode Frame");
        let wc = wrap_codec(sink_codec());
        assert_eq!(wc.decode(s(c, "wrap")), Ok(wrap.clone()), "k = {k}: decode Wrap");
        assert_eq!(wc.encode(&wrap), s(c, "wrap"), "k = {k}: encode Wrap");
    }
}
