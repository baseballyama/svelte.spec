import { defineTest } from '#harness';

export default defineTest({
spec: ["source.style.self-closing"],
	description: "A top-level style element cannot be self-closing",
	kind: 'compile-error',
	error: { code: "expected_token" }
});
