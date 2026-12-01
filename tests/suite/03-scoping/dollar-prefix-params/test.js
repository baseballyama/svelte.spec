import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.params-exempt"],
	description: "Parameters may start with $",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
