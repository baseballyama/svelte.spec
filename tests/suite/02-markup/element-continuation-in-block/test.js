import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.error.block-close-in-element"],
	description: "A block continuation does not implicitly close an element",
	kind: 'compile-error',
	error: { code: 'block_invalid_continuation_placement' }
});
