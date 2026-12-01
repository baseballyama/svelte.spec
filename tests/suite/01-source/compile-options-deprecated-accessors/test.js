import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.deprecated-warning"],
	description: "The accessors compile option is deprecated (in either mode)",
	kind: 'compile-warning',
	compileOptions: {"accessors":true},
	warnings: ["options_deprecated_accessors"]
});
