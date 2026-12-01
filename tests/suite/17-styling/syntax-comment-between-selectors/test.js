import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.accept"],
	description: "Comments may occur around the commas of a selector list and before the block",
	kind: 'compile',
	warnings: []
});
