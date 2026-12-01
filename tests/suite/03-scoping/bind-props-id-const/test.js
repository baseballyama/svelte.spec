import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.props-id","scope.assign.binding-const"],
	description: "Binding to a $props.id() binding declared with const is rejected with constant_binding",
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: "constant_binding" }
});
