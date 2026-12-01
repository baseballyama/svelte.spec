import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.descendant"],
	description: "The elements inside an option are also descendants of the selectedcontent element of the same select",
	kind: 'compile',
	warnings: []
});
