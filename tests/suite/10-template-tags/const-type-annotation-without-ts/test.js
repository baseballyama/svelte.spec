import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.syntax"],
	description: "A type annotation is rejected without lang=\"ts\"",
	kind: "compile-error",
	error: {"code":"js_parse_error"}
});
