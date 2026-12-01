import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.duplicate"],
	description: "The duplicate check also applies to component attributes",
	kind: 'compile-error',
	error: { code: 'attribute_duplicate' }
});
