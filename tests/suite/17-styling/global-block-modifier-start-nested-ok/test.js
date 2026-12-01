import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.modifier-start"],
	description: "A nested selector may start with a modified bare :global",
	kind: 'compile',
	warnings: []
});
