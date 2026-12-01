import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.type"],
	description: "Type selectors are compared case-insensitively",
	kind: 'compile',
	warnings: []
});
