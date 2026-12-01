import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.warn.reactivity-loss-for-await'],
	description: 'for await over a state array in an async function called by an async expression: the array iterator reads values[1] in the second call of next, after the first await of the loop, so await_reactivity_loss is emitted (client only: development warnings of the client runtime)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true }, dev: true },
	runtimeWarnings: ['await_reactivity_loss'],

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.querySelector('p').innerHTML, '3');
	}
});
