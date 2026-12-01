import { defineTest } from '#harness';

export default defineTest({
	spec: ["if.syntax"],
	description: "{#ifa} is not an if block followed by an identifier",
	kind: 'compile-error',
	error: { code: 'expected_whitespace' }
});
