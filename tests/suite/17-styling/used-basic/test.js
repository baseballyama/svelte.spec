import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.unused.warning"],
	description: "A selector that matches an element is not reported",
	kind: 'compile',
	warnings: []
});
