import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.expected-token-eof"],
	description: "The end of the source after the name of an attribute selector is rejected with expected_token (the ] is missing)",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
