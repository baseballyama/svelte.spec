import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.snippet-parameters.no-ts-type-parameters","notation.syntax-error.expected-token"],
	description: "Without lang=\"ts\", type parameters are not accepted after a snippet name",
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: "expected_token" }
});
