import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.empty"],
	description: "An await pending clause consisting only of white space emits block_empty",
	kind: 'compile-warning',
	warnings: ["block_empty"]
});
