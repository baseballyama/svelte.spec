import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.top-level-snippet-dollar"],
	description: "A root snippet named $count conflicts with the store subscription $count of the instance script",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "declaration_duplicate"}
});
