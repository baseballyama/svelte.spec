import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.const"],
	description: "Assigning an each index is rejected in legacy mode too",
	kind: 'compile-error',
	compileOptions: {runes: false},
	error: {code: "constant_assignment"}
});
