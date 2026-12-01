import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.type-after"],
	description: "A class selector after :global(...) is allowed",
	kind: 'compile',
	warnings: []
});
