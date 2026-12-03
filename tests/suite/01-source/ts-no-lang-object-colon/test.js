import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.ts.other-values"],
	description: "Without lang=\"ts\", x: number in an expression tag is a syntax error (it is not TypeScript either)",
	kind: 'compile-error',
	error: { code: "expected_token" }
});
