import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.update', 'effect.timing.update', 'use.update.after-blocks'],
	description: 'When an effect reorders the collection of an each block, the update function of an action whose argument is the collection sees the reordered DOM (from the Svelte test action-update-each-reorder)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ assert, logs }) {
		assert.deepEqual(logs, ['abc abc']);
	}
});
