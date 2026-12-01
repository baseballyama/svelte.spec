import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.empty"],
	description: "A clause with no content at all, or with a comment, does not emit block_empty",
	kind: 'compile',
	warnings: []
});
