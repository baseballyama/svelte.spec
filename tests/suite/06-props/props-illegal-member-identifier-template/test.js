import { defineTest } from '#harness';

export default defineTest({
	spec: ["props.early.illegal-member"],
	description: "A non-computed member access starting with $$ on the identifier-form binding in the template is rejected",
	kind: 'compile-error',
	error: { code: 'props_illegal_name' }
});
