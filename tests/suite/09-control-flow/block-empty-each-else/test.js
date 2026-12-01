import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.empty"],
	description: "An each else clause consisting only of white space emits block_empty",
	kind: 'compile-warning',
	warnings: ["block_empty"]
});
