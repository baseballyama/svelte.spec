import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.is-where"],
	description: "A complex selector argument of :is(...) is assumed to match",
	kind: 'compile',
	warnings: []
});
