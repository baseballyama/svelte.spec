import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.assignment"],
	description: "Binding to a const tag binding is rejected",
	kind: "compile-error",
	error: {"code":"constant_binding"}
});
