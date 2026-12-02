import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.default-duplicate'],
	description: 'With preserveComments, a comment next to an element with slot="default" is rejected',
	kind: 'compile-error',
	compileOptions: { preserveComments: true },
	error: { code: 'slot_default_duplicate' }
});
