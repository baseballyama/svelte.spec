import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.early.location'],
	description: '$bindable() in a .svelte.js module pattern initialized by $state is rejected (ported from compiler-errors/runes-wrong-bindable-placement, module variant)',
	kind: 'compile-error',
	error: { code: 'bindable_invalid_location' }
});
