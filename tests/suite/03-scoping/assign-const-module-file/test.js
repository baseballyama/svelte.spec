import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.const"],
	description: "In a module, assigning a const binding is rejected",
	kind: 'compile-error',
	error: {code: "constant_assignment"}
});
