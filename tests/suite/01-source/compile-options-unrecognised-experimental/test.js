import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.unrecognised"],
	description: "An unknown option inside experimental",
	kind: 'compile-error',
	compileOptions: {"experimental":{"foo":true}},
	error: { code: "options_unrecognised" }
});
