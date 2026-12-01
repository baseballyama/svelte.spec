import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.spread"],
	description: "A spread attribute might provide any class, id or attribute",
	kind: 'compile',
	warnings: []
});
