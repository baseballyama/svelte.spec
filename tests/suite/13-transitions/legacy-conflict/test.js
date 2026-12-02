import { defineTest } from '#harness';

// ported from svelte/tests/validator/samples/transition-duplicate-out-transition (in legacy mode)
export default defineTest({
	spec: ['transition.conflict'],
	description: 'In legacy mode, an out: and a transition: directive on an element are rejected with transition_conflict',
	kind: 'compile-error',
	error: { code: 'transition_conflict' }
});
