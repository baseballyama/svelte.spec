import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.title.attributes'],
	description: 'An attachment on a title element',
	kind: 'compile-error',
	error: { code: 'title_illegal_attribute' }
});
