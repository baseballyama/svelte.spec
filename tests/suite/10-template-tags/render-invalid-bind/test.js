import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.call-apply-bind"],
	description: "Calling .bind on a snippet (without calling the result) is rejected",
	kind: 'compile-error',
	error: { code: 'render_tag_invalid_call_expression' }
});
