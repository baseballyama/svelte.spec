import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.duplicate'],
	description: 'Two in: directives are transition_duplicate',
	kind: 'compile-error',
	error: { code: 'transition_duplicate' }
});
