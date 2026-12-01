import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.sequence"],
	description: "An unparenthesized sequence (two declarators) is rejected",
	kind: "compile-error",
	error: {"code":"const_tag_invalid_expression"}
});
