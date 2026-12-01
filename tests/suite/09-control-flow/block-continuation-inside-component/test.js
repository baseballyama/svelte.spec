import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.continuation-placement"],
	description: "A continuation tag whose innermost open construct is a component is rejected",
	kind: 'compile-error',
	error: { code: 'block_invalid_continuation_placement' }
});
