import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.removed"],
	description: "The removed option varsReport",
	kind: 'compile-error',
	compileOptions: {"varsReport":"x"},
	error: { code: "options_removed" }
});
