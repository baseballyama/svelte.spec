import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.default-duplicate'],
	description: 'A svelte:fragment with slot="default" next to other default content is rejected (ported from compiler-errors/component-slot-duplicate-error-4)',
	kind: 'compile-error',
	error: { code: 'slot_default_duplicate' }
});
