import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.const-binding"],
	description: "Binding with bind: to a const declaration tag binding initialized with $derived is rejected",
	kind: "compile-error",
	compileOptions: {"runes":true},
	error: {"code":"constant_binding"}
});
