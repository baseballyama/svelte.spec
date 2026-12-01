import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.default-duplicate'],
	description: 'Explicit slot="default" content may not be combined with implicit default content',
	kind: 'compile-error',
	error: { code: 'slot_default_duplicate' }
});
