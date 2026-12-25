import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.general', 'bind.target.contenteditable'],
	description: 'A content binding on svelte:body without a contenteditable attribute is rejected for the missing attribute',
	kind: 'compile-error',
	error: { code: 'attribute_contenteditable_missing' }
});
