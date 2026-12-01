import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.continuation-placement"],
	description: "A snippet block has no continuation clauses",
	kind: 'compile-error',
	error: { code: 'block_invalid_continuation_placement' }
});
