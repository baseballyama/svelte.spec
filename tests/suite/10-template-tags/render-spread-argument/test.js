import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.spread-argument"],
	description: "A spread argument is rejected",
	kind: "compile-error",
	error: {"code":"render_tag_invalid_spread_argument"}
});
