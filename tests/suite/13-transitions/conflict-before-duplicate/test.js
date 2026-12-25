import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.conflict', 'transition.duplicate'],
	description: 'With an in: directive before two transition: directives, the conflict comes first in source order',
	kind: 'compile-error',
	error: { code: 'transition_conflict' }
});
