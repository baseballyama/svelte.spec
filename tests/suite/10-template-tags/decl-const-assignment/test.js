import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.const-assignment"],
	description: "Assigning to a const declaration tag binding is rejected",
	kind: "compile-error",
	error: {"code":"constant_assignment"}
});
