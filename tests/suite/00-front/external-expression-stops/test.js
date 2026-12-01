import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.expression.stops","notation.syntax-error.expected-token"],
	description: "A semicolon after a template expression is not part of it; the tag then requires }",
	kind: 'compile-error',
	error: { code: "expected_token" }
});
