import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-body.attributes'],
	description: 'An attribute value with several chunks on svelte:body',
	kind: 'compile-error',
	error: { code: 'svelte_body_illegal_attribute' }
});
