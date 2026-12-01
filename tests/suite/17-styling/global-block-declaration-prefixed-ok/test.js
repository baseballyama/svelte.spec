import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.declaration"],
	description: "A :global block with a selector before it may contain declarations",
	kind: 'compile',
	warnings: []
});
