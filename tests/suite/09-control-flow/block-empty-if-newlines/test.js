import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.empty"],
	description: "White space including line breaks counts as empty",
	kind: 'compile-warning',
	warnings: ["block_empty"]
});
