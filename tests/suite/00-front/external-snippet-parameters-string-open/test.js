import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.snippet-parameters.no-strings","notation.syntax-error.expected-token"],
	description: "A ( inside a string literal in snippet parameters is counted, so the list never ends",
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: "expected_token" }
});
