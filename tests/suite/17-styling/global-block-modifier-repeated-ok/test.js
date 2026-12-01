import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.modifier"],
	description: "A later bare :global in a relative selector that starts with a bare :global is not an error",
	kind: 'compile',
	warnings: []
});
