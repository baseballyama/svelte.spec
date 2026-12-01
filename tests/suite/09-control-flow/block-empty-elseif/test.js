import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.empty"],
	description: "An else if consequent consisting only of white space emits block_empty",
	kind: 'compile-warning',
	warnings: ["block_empty"]
});
