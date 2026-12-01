import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.selector"],
	description: "A complex selector that is only :global(...) may have several selectors",
	kind: 'compile',
	warnings: []
});
