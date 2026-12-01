import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-head.title.attributes"],
	description: "An attribute on a title element is rejected",
	kind: 'compile-error',
	error: { code: 'title_illegal_attribute' }
});
