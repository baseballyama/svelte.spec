import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.warning-filter"],
	description: "Warnings rejected by warningFilter are not reported",
	kind: 'compile',
	compileOptions: { warningFilter: (warning) => warning.code !== 'script_unknown_attribute' },
	warnings: []
});
