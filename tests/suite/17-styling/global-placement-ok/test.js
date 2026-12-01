import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.placement"],
	description: ":global(...) may end a complex selector, several in sequence, or begin it",
	kind: 'compile',
	warnings: []
});
