import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.ce.empty-tag"],
	description: "An empty tag property is accepted",
	kind: "compile",
	compileOptions: {"customElement":true},
	warnings: [],
});
