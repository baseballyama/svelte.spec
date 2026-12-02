import { defineTest } from '#harness';

// ported from svelte/tests/validator/samples/transition-duplicate-in (in legacy mode)
export default defineTest({
	spec: ['transition.duplicate'],
	description: 'In legacy mode, two in: directives on an element are rejected with transition_duplicate',
	kind: 'compile-error',
	error: { code: 'transition_duplicate' }
});
