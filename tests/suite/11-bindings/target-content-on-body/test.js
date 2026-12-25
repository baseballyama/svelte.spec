import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.general', 'svelte-body.attributes'],
	description: 'svelte:body accepts no contenteditable attribute, so a content binding is never accepted on it',
	kind: 'compile-error',
	error: { code: 'svelte_body_illegal_attribute' }
});
