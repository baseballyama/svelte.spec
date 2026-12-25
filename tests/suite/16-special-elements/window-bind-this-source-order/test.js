import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.action'],
	description: 'On svelte:window, bind:this is applied in source order with the actions and attachments',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ assert, logs }) {
		assert.deepEqual(logs, ['use before false', 'attach before false', 'use after true', 'attach after true']);
	}
});
