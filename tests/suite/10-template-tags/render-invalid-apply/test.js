import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.call-apply-bind"],
	description: "Calling a snippet with .apply is rejected (ported from compiler-errors/render-tag-invalid-call)",
	kind: 'compile-error',
	error: { code: 'render_tag_invalid_call_expression' }
});
