import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.top-level-snippet-dollar"],
	description: "A root snippet named $count is not visible in the instance script: $count there is a dollar reference, and count is not declared",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "global_reference_invalid"}
});
