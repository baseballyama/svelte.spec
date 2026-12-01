import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.invalid-value"],
	description: "compatibility.componentApi: 4 is accepted (near miss)",
	kind: 'compile',
	compileOptions: {"compatibility":{"componentApi":4}},
	warnings: []
});
