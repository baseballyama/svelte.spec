import { defineTest } from '#harness';

export default defineTest({
spec: ["source.script.unclosed"],
	description: "A top-level script element without an end tag",
	kind: 'compile-error',
	error: { code: "element_unclosed" }
});
