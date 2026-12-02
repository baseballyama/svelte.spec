import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.contenteditable'],
	description: 'A quoted contenteditable attribute containing an expression tag is not static text',
	kind: 'compile-error',
	error: { code: 'attribute_contenteditable_dynamic' }
});
