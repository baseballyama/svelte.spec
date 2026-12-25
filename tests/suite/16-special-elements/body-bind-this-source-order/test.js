import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-body.bind-this', 'svelte-body.action'],
	description: 'On svelte:body, bind:this is applied in source order with the actions and attachments',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ assert, logs }) {
		assert.deepEqual(logs, ['use before false', 'attach before false', 'use after true', 'attach after true']);
	}
});
