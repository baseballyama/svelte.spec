import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-head.title.content"],
	description: "A block in a title element is rejected",
	kind: 'compile-error',
	error: { code: 'title_invalid_content' }
});
