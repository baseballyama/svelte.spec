import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.list-mixed"],
	description: "A selector list in which every complex selector contains :global is allowed",
	kind: 'compile',
	warnings: []
});
