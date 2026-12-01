import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.selector-list"],
	description: ":global(type) at the start of a compound selector, and :global(.class) after another simple selector, are allowed",
	kind: 'compile',
	warnings: []
});
