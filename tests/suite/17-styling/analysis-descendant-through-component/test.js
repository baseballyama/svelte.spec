import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.descendant"],
	description: "Components and blocks are transparent for ancestors",
	kind: 'compile',
	warnings: []
});
