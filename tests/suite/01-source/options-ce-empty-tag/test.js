import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.ce.empty-tag"],
	description: "An empty custom element tag name is accepted",
	kind: "compile",
	compileOptions: {"customElement":true},
	warnings: [],
});
