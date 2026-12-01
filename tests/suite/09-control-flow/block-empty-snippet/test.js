import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.empty"],
	description: "A snippet body consisting only of white space emits block_empty",
	kind: 'compile-warning',
	warnings: ["block_empty"]
});
