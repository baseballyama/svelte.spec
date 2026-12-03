import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.invalid-expression"],
	description: "A tagged template is not a call expression",
	kind: 'compile-error',
	error: { code: 'render_tag_invalid_expression' }
});
