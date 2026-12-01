import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-dynamic"],
	description: "A class attribute with an unknown value might match any class",
	kind: 'compile',
	warnings: []
});
