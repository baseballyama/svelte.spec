import { defineTest } from '#harness';

export default defineTest({
	spec: ['block.close-mismatch'],
	description: 'Closing tag names are case-sensitive: {/IF} does not close an if block and is rejected with expected_token',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
