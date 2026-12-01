import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.deprecated-warning"],
	description: "The immutable compile option is deprecated (in either mode)",
	kind: 'compile-warning',
	compileOptions: {"immutable":true},
	warnings: ["options_deprecated_immutable"]
});
