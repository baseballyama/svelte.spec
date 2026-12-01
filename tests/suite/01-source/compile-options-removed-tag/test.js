import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.removed"],
	description: "The removed option tag",
	kind: 'compile-error',
	compileOptions: {"tag":"x"},
	error: { code: "options_removed" }
});
