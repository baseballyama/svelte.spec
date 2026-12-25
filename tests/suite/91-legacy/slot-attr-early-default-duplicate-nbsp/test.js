import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.default-duplicate'],
	description: 'A no-break space is not white space text: it may not be combined with an element with slot="default"',
	kind: 'compile-error',
	error: { code: 'slot_default_duplicate' }
});
