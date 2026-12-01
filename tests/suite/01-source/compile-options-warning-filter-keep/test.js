import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.warning-filter"],
	description: "Warnings accepted by warningFilter are reported (near miss)",
	kind: 'compile-warning',
	compileOptions: { warningFilter: (warning) => warning.code === 'script_unknown_attribute' },
	warnings: ["script_unknown_attribute", "script_unknown_attribute"]
});
