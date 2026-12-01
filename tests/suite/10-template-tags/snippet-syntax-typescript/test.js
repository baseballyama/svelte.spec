import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.syntax.type-parameters"],
	description: "With lang=\"ts\" a snippet may have type parameters and annotated parameters",
	kind: "runtime",
	html: "<p>A,B</p>"
});
