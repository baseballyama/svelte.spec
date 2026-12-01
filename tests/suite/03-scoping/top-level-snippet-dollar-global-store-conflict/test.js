import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.top-level-snippet-dollar"],
	description: "A root snippet named $Foo conflicts with the global store subscription $Foo of the instance script",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "declaration_duplicate"}
});
