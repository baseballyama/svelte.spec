import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.removed"],
	description: "The removed option sveltePath",
	kind: 'compile-error',
	compileOptions: {"sveltePath":"x"},
	error: { code: "options_removed" }
});
