import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.conflict', 'transition.duplicate'],
	description: 'With two transition: directives before an in: directive, the duplicate comes first in source order',
	kind: 'compile-error',
	error: { code: 'transition_duplicate' }
});
