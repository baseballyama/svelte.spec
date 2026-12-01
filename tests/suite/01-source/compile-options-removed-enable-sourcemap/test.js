import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.removed-warning"],
	description: "enableSourcemap is ignored with a warning",
	kind: 'compile-warning',
	compileOptions: {"enableSourcemap":true},
	warnings: ["options_removed_enable_sourcemap"]
});
