import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.expected-token"],
	description: "An attribute selector must be closed with ]",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
