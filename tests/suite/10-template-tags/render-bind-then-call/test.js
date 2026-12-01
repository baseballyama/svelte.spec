import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.call-apply-bind", "render.syntax"],
	description: "Calling the result of .bind and a computed call member are not rejected",
	kind: "compile",
	warnings: []
});
