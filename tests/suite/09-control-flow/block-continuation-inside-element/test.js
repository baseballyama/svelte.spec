import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.continuation-placement"],
	description: "A continuation tag whose innermost open construct is an element is rejected, even inside an if block",
	kind: 'compile-error',
	error: { code: 'block_invalid_continuation_placement' }
});
