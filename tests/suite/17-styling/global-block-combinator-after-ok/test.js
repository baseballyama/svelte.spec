import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.combinator"],
	description: "A combinator after a bare :global is allowed",
	kind: 'compile',
	warnings: []
});
