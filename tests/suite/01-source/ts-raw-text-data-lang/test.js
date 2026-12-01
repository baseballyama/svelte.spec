import { defineTest } from '#harness';

export default defineTest({
spec: ["source.ts.raw-text"],
	description: "An attribute whose name ends in lang (data-lang=\"ts\") matches the detection expression",
	kind: 'compile-warning',
	warnings: ["script_unknown_attribute"]
});
