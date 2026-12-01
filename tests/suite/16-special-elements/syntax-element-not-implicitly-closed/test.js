import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-element.syntax"],
	description: "A special element is not closed implicitly by the end tag of an ancestor",
	kind: 'compile-error',
	error: { code: 'element_invalid_closing_tag' }
});
