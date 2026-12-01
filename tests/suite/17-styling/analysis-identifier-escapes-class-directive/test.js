import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-directive", "css.analysis.escapes"],
	description: "An escaped class selector matches a class: directive whose name contains the escaped character",
	kind: 'compile',
	warnings: []
});
