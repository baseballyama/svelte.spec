import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-body.attributes'],
	description: 'A non-event attribute with an expression value on svelte:body',
	kind: 'compile-error',
	error: { code: 'svelte_body_illegal_attribute' }
});
