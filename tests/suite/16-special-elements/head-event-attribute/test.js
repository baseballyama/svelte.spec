import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.attributes'],
	description: 'An event attribute on svelte:head',
	kind: 'compile-error',
	error: { code: 'svelte_head_illegal_attribute' }
});
