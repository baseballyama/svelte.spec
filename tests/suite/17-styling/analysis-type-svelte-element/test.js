import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.type"],
	description: "Every type selector might match a svelte:element",
	kind: 'compile',
	warnings: []
});
