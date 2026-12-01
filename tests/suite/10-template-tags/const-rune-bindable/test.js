import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.runes-in-initializer"],
	description: "$bindable() as the initializer of a const tag is rejected",
	kind: "compile-error",
	compileOptions: {"runes":true},
	error: {"code":"bindable_invalid_location"}
});
