import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.removed"],
	description: "The removed option legacy",
	kind: 'compile-error',
	compileOptions: {"legacy":{"componentApi":true}},
	error: { code: "options_removed" }
});
