import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.invalid-value"],
	description: "An option whose value is undefined takes its default (near miss)",
	kind: 'compile',
	compileOptions: { css: undefined, namespace: undefined, experimental: undefined },
	warnings: []
});
