import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.assignment"],
	description: "Assigning to a const tag binding is rejected",
	kind: "compile-error",
	error: {"code":"constant_assignment"}
});
