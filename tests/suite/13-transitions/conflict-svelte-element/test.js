import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.conflict'],
	description: 'An in: and a transition: directive on a svelte:element are rejected with transition_conflict',
	kind: 'compile-error',
	error: { code: 'transition_conflict' }
});
