import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.duplicate'],
	description: 'A second in: directive after in: and out: is transition_duplicate',
	kind: 'compile-error',
	error: { code: 'transition_duplicate' }
});
