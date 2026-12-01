import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.sequence"],
	description: "An unparenthesized sequence initializer is rejected even if a comment containing ( precedes it",
	kind: "compile-error",
	error: {"code":"const_tag_invalid_expression"}
});
