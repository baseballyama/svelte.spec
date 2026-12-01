import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.early.location'],
	description: '$bindable() in a .svelte.js module is rejected',
	kind: 'compile-error',
	error: { code: 'bindable_invalid_location' }
});
