import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.removed"],
	description: "The removed option errorMode",
	kind: 'compile-error',
	compileOptions: {"errorMode":"x"},
	error: { code: "options_removed" }
});
