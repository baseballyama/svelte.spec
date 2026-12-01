import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.duplicate'],
	description: 'Two direct children of a component may not fill the same named slot',
	kind: 'compile-error',
	error: { code: 'slot_attribute_duplicate' }
});
