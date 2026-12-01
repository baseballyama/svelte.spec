import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.ws.not-other","notation.syntax-error.expected-whitespace"],
	description: "U+0085 NEXT LINE is not white space: it does not satisfy the required white space after #if",
	kind: 'compile-error',
	error: { code: "expected_whitespace" }
});
