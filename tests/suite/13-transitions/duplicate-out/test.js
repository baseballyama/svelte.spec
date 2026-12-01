import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.duplicate'],
	description: 'Two out: directives are transition_duplicate, whatever their modifiers',
	kind: 'compile-error',
	error: { code: 'transition_duplicate' }
});
