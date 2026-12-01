import { defineTest } from '#harness';

export default defineTest({
spec: ["source.static-attribute.duplicate"],
	description: "Duplicate attribute on a top-level script element",
	kind: 'compile-error',
	error: { code: "attribute_duplicate" }
});
