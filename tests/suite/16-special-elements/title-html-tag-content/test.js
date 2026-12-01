import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-head.title.content"],
	description: "An html tag in a title element is rejected",
	kind: 'compile-error',
	error: { code: 'title_invalid_content' }
});
