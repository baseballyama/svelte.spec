import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.title.content'],
	description: 'A render tag in a title element',
	kind: 'compile-error',
	error: { code: 'title_invalid_content' }
});
