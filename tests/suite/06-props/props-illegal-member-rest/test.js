import { defineTest } from '#harness';

export default defineTest({
	spec: ["props.early.illegal-member"],
	description: "A non-computed member access starting with $$ on the rest binding is rejected",
	kind: 'compile-error',
	error: { code: 'props_illegal_name' }
});
