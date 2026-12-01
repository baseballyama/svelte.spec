import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.empty"],
	description: "Each white-space-only clause emits its own block_empty",
	kind: 'compile-warning',
	warnings: ["block_empty","block_empty"]
});
