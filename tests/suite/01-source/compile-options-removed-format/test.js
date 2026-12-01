import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.removed"],
	description: "The removed option format",
	kind: 'compile-error',
	compileOptions: {"format":"x"},
	error: { code: "options_removed" }
});
