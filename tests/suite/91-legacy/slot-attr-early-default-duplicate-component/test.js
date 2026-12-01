import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.default-duplicate'],
	description: 'A component with a slot attribute next to slot="default" content is not exempt from slot_default_duplicate',
	kind: 'compile-error',
	error: { code: 'slot_default_duplicate' }
});
