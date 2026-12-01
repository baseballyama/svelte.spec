import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.conflict'],
	description: 'in: after transition: is transition_conflict',
	kind: 'compile-error',
	error: { code: 'transition_conflict' }
});
