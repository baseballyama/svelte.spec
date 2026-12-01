import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.continuation-placement","key.no-continuation"],
	description: "A key block has no continuation clauses",
	kind: 'compile-error',
	error: { code: 'block_invalid_continuation_placement' }
});
