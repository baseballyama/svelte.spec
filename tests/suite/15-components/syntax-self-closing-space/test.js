import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.syntax'],
	description: 'The / of a self-closing component element must be immediately followed by >',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
