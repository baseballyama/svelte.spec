import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.import"],
	description: "In a module, updating an import binding is rejected",
	kind: 'compile-error',
	error: {code: "constant_assignment"}
});
