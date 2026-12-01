import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.unused.global"],
	description: "A global complex selector is never reported",
	kind: 'compile',
	warnings: []
});
