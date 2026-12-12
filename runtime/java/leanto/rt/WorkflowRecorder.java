// leanto runtime for Java. Copied next to generated code by `leanto gen`.
package leanto.rt;

import java.util.ArrayList;
import java.util.List;
import java.util.function.BiFunction;
import java.util.function.Function;

/**
 * A workflow's start and resume, recording the run's trace in the format {@code leanto replay}
 * reads (docs/workflows.md, proposals/recorders.md). The generated {@code workflowRecorder()} of a
 * workflow makes one. {@link #text} is the trace so far, byte for byte as Lean writes it.
 */
public final class WorkflowRecorder<I, S, P, T> {
  private final String name;
  private final Function<I, T> startFn;
  private final BiFunction<S, P, T> resumeFn;
  private final Codec<I> input;
  private final Codec<T> step;
  private final Codec<P> response;
  private final List<Entry> steps = new ArrayList<>();
  private String inputJson = "null";

  /** One step of the trace: its JSON, and the JSON of the response given to it (null until there is one). */
  private static final class Entry {
    final String step;
    String response;

    Entry(String step) {
      this.step = step;
    }
  }

  /**
   * A recorder of the workflow {@code name}, with its start and resume, and the codecs of its input,
   * of each step and of each response.
   */
  public WorkflowRecorder(String name, Function<I, T> start, BiFunction<S, P, T> resume,
      Codec<I> input, Codec<T> step, Codec<P> response) {
    this.name = name;
    this.startFn = start;
    this.resumeFn = resume;
    this.input = input;
    this.step = step;
    this.response = response;
  }

  /** The workflow's Lean name (what {@code leanto replay} runs). */
  public String name() {
    return name;
  }

  /** The workflow's start, beginning a new trace. */
  public T start(I value) {
    inputJson = input.encode(value);
    steps.clear();
    return recordStep(startFn.apply(value));
  }

  /**
   * The workflow's resume, recording {@code r} for the last step.
   *
   * @throws IllegalStateException when there is no step yet (start was not called)
   */
  public T resume(S state, P r) {
    if (steps.isEmpty()) throw new IllegalStateException(name + ": resume before start");
    String text = response.encode(r);
    // written with the step resume returns for it: a resume that throws leaves
    // the request unanswered (a response with no step after it diverges in replay)
    T next = resumeFn.apply(state, r);
    // Lean's Option of the response: boxed when the response can be null
    steps.get(steps.size() - 1).response = response.nullable() ? "{\"some\":" + text + "}" : text;
    return recordStep(next);
  }

  private T recordStep(T value) {
    steps.add(new Entry(step.encode(value)));
    return value;
  }

  /** The trace so far as JSON text, the file {@code leanto replay} reads. */
  public String text() {
    var b = new StringBuilder("{\"workflow\":");
    Codecs.STRING.encodeInto(name, b);
    b.append(",\"input\":").append(inputJson).append(",\"steps\":[");
    for (int i = 0; i < steps.size(); i++) {
      Entry e = steps.get(i);
      if (i > 0) b.append(',');
      b.append("{\"step\":").append(e.step).append(",\"response\":")
          .append(e.response == null ? "null" : e.response).append('}');
    }
    return b.append("]}").toString();
  }
}
