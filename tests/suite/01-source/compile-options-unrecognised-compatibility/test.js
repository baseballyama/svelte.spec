import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.unrecognised"],
	description: "An unknown option inside compatibility",
	kind: 'compile-error',
	compileOptions: {"compatibility":{"foo":true}},
	error: { code: "options_unrecognised" }
});
