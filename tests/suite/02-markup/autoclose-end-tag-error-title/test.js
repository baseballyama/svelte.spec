import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.autoclose.end-tag-error'],
	description: 'A title element in svelte:head is not a regular element: the end tag of svelte:head does not close it',
	kind: 'compile-error',
	error: { code: 'element_invalid_closing_tag' }
});
