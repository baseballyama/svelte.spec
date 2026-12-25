import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.warn.non-reactive-update'],
	description: 'A variable initialized with a rune that creates no state is a plain variable',
	kind: 'compile-warning',
	warnings: ['non_reactive_update', 'non_reactive_update']
});
