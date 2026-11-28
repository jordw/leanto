// Feature-flag rollouts (Examples/FeatureFlags.lean; port of
// tests/ts/featureflags.test.ts): every user must land in the same bucket as
// in Lean (tests/vectors/featureflags.json), whatever the ids contain.
package tests

import (
	"fmt"
	"reflect"
	"testing"

	"leanto.gen/examples/featureflags"
)

func TestGeneratedRolloutsReproduceEveryLeanBucket(t *testing.T) {
	var v struct {
		Percents []string `json:"percents"`
		Cases    []struct {
			Flag      string `json:"flag"`
			UserID    string `json:"userId"`
			Hash      string `json:"hash"`
			Bucket    string `json:"bucket"`
			InRollout []bool `json:"inRollout"`
		} `json:"cases"`
	}
	readVectors(t, "featureflags.json", &v)
	if len(v.Cases) != 1326 {
		t.Fatalf("%d cases", len(v.Cases))
	}
	for _, c := range v.Cases {
		hash := fmt.Sprint(featureflags.Fnv1a([]uint8(c.Flag + ":" + c.UserID)))
		b := featureflags.Bucket(c.Flag, c.UserID).String()
		var in []bool
		for _, p := range v.Percents {
			in = append(in, featureflags.InRollout(c.Flag, c.UserID, natOf(p)))
		}
		if hash != c.Hash || b != c.Bucket || !reflect.DeepEqual(in, c.InRollout) {
			t.Errorf("%q %q: got %s %s %v, want %s %s %v", c.Flag, c.UserID, hash, b, in, c.Hash, c.Bucket, c.InRollout)
		}
	}
}
