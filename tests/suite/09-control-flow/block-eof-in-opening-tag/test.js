import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.eof-in-tag"],
	description: "The source ending inside an opening tag after the expression is expected_token",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
