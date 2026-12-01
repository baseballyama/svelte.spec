import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.modifier","css.global-block.modifier-start"],
	description: "A bare :global with simple selectors after it is allowed after a descendant combinator",
	kind: 'compile',
	warnings: []
});
