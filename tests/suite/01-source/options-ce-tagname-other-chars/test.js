import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.ce.tagname"],
	description: "Digits, \".\", \"_\" and further hyphens are valid after the first character",
	kind: 'compile',
	compileOptions: { customElement: true },
	warnings: []
});
