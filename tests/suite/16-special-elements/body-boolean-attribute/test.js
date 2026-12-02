import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-body.attributes'],
	description: 'An event-named attribute without a value on svelte:body is not an event attribute',
	kind: 'compile-error',
	error: { code: 'svelte_body_illegal_attribute' }
});
