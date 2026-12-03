import { defineTest } from '#harness';

export default defineTest({
	spec: ['debug.invalid-arguments'],
	description: 'A member expression inside a parenthesized sequence is an argument of the debug tag and is rejected',
	kind: 'compile-error',
	error: { code: 'debug_tag_invalid_arguments' }
});
