import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.unclosed"],
	description: "When the innermost open construct at the end of the source is an element, the code is element_unclosed",
	kind: 'compile-error',
	error: { code: 'element_unclosed' }
});
