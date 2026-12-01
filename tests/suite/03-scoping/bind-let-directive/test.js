import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.binding-const"],
	description: "bind: to a let: directive binding is rejected",
	kind: 'compile-error',
	compileOptions: {runes: false},
	error: {code: "constant_binding"}
});
