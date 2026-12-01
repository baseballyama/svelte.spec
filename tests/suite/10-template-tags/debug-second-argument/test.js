import { defineTest } from '#harness';

export default defineTest({
	spec: ["debug.invalid-arguments"],
	description: "A non-identifier second argument is rejected",
	kind: "compile-error",
	error: {"code":"debug_tag_invalid_arguments"}
});
