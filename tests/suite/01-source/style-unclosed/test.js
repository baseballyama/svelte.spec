import { defineTest } from '#harness';

export default defineTest({
spec: ["source.style.unclosed"],
	description: "A top-level style element without an end tag",
	kind: 'compile-error',
	error: { code: "expected_token" }
});
