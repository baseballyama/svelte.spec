import { defineTest } from '#harness';

export default defineTest({
spec: ["source.script.self-closing"],
	description: "A top-level script element cannot be self-closing",
	kind: 'compile-error',
	error: { code: "expected_token" }
});
