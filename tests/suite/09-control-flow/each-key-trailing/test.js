import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.syntax"],
	description: "Nothing may follow the key other than white space and }",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
