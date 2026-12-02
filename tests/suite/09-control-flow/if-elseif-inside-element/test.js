import { defineTest } from '#harness';

export default defineTest({
	spec: ['block.continuation-placement'],
	description: "An else-if continuation tag inside an unclosed element in an if block is rejected with block_invalid_continuation_placement (svelte compiler-errors test else-if-before-closing-2)",
	kind: 'compile-error',
	error: { code: 'block_invalid_continuation_placement' }
});
