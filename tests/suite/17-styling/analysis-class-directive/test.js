import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-directive"],
	description: "A class: directive makes the class possible",
	kind: 'compile',
	warnings: []
});
