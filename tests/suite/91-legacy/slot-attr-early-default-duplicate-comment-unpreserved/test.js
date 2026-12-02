import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.default-duplicate'],
	description: 'A comment next to an element with slot="default" is rejected also when comments are not preserved',
	kind: 'compile-error',
	error: { code: 'slot_default_duplicate' }
});
