// Feature-flag rollouts (Examples/FeatureFlags.lean; port of
// tests/ts/featureflags.test.ts): every user must land in the same bucket as
// in Lean (tests/vectors/featureflags.json), whatever the ids contain.
import static org.junit.jupiter.api.Assertions.assertEquals;

import examples.FeatureFlags;
import java.io.IOException;
import java.math.BigInteger;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import org.junit.jupiter.api.Test;

class FeatureFlagsTest {
  @Test
  @SuppressWarnings("unchecked")
  void generatedRolloutsReproduceEveryLeanBucket() throws IOException {
    Map<String, Object> v = (Map<String, Object>) Json.parse(Files.readString(Path.of("tests/vectors/featureflags.json")));
    List<String> percents = (List<String>) v.get("percents");
    List<Map<String, Object>> cases = (List<Map<String, Object>>) v.get("cases");
    assertEquals(1326, cases.size());
    for (Map<String, Object> c : cases) {
      String flag = (String) c.get("flag"), user = (String) c.get("userId");
      List<Long> bytes = new ArrayList<>();
      for (byte b : (flag + ":" + user).getBytes(StandardCharsets.UTF_8)) bytes.add((long) (b & 0xff));
      Map<String, Object> actual = new LinkedHashMap<>();
      actual.put("hash", Long.toString(FeatureFlags.fnv1a(bytes)));
      actual.put("bucket", FeatureFlags.bucket(flag, user).toString());
      actual.put("inRollout", percents.stream().map(p -> FeatureFlags.inRollout(flag, user, new BigInteger(p))).toList());
      Map<String, Object> expected = new LinkedHashMap<>();
      for (String k : actual.keySet()) expected.put(k, c.get(k));
      assertEquals(expected, actual, flag + " " + user);
    }
  }
}
