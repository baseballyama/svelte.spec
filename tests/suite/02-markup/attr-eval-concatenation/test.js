import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.eval.concatenation"],
	description: "Chunks are concatenated; null and undefined contribute the empty String",
	kind: "runtime",
	html: "<div a=\"xyz0false\"></div>"
});
