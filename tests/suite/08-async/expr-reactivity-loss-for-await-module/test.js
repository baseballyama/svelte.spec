import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.warn.reactivity-loss-for-await'],
	description: 'A for await statement in a function of a .svelte.js module is covered too: iterating a state array emits await_reactivity_loss when the array iterator reads values[1] (client only: development warnings of the client runtime)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true }, dev: true },
	runtimeWarnings: ['await_reactivity_loss'],

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.querySelector('p').innerHTML, '3');
	}
});
