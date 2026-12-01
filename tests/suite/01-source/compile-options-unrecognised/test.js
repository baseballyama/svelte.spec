import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.unrecognised"],
	description: "An unknown top-level compile option",
	kind: 'compile-error',
	compileOptions: {"foo":1},
	error: { code: "options_unrecognised" }
});
