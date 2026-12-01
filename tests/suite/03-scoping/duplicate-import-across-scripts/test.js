import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.duplicate","scope.import-hoisting"],
	description: "An instance import is declared in the module scope and conflicts with a module-script declaration",
	kind: 'compile-error',
	error: {code: "declaration_duplicate"}
});
