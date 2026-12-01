import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-head.syntax"],
	description: "The end tag of a special element must match its name case-sensitively",
	kind: 'compile-error',
	error: { code: 'element_invalid_closing_tag' }
});
