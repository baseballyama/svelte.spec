import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.has"],
	description: "In :root:has(...) the argument is matched against the component",
	kind: 'compile',
	warnings: []
});
